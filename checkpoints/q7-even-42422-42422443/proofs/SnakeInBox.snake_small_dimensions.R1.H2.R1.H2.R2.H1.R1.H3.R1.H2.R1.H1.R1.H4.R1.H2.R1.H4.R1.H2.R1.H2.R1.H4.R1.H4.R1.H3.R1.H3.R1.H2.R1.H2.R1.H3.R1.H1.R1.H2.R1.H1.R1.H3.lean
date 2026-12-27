import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26071 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 7600896322462261133356) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 1022425978875985968) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958063) (lf 1153049062854688862) (lf 1958063) (lf 1958063))) (node (node (lf 1646761) (lf 927828393717252126) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 9298276004821570879540) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 999881586956746766) (lf 48934106488855) (lf 48934106488855)) (lf 2072821)) (node (node (lf 711652314142883974) (lf 1035926879402246196) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1024053) (lf 138553095848026) (lf 1024053) (lf 1024053)) (node (lf 1826911) (lf 1153012774138593302) (lf 1826911) (lf 1826911)) (lf 1153060609606975724)) (node (node (lf 999903581619609750) (lf 14362386518) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 98531217785703672605851654) (lf 17181925396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 7674674288259443916838) (lf 136904835916005) (lf 136904835916005)) (lf 3408159))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 126455380754476) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945543) (lf 140754334187576) (lf 122609573945543) (lf 122609573945543)) (lf 17248919761)) (node (node (lf 13758505101) (lf 837764097616855084) (lf 13758505101) (lf 13758505101)) (node (lf 101716973740197) (lf 17046683702) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 999895880608120846) (lf 122609976533143) (lf 122609976533143)) (lf 17114800375)) (node (node (lf 10805780631) (lf 126452897726518) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 124803965157388) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 8191345243114743496726) (lf 140202699612319) (lf 140202699612319)) (lf 9445881521099734106334)) (node (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 124805575901210) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 1153025970023153712) (lf 892971) (lf 892971)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3473779) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 7896134300734210031662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 140750776721478) (lf 114912858316945) (lf 114912858316945)) (lf 958515)) (node (node (lf 2214731789) (lf 810743599498428462) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 140751984590862) (lf 14564384921) (lf 14564384921)) (lf 141303956299961)) (node (node (lf 14765260940) (lf 12483354682) (lf 14765260940) (lf 14765260940)) (node (lf 516153) (lf 140754333827084) (lf 516153) (lf 516153)) (node (lf 1876069) (lf 990900775847247898) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 30239724216359) (lf 1144039658738401380) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 1022431475360464928) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 8191237175415384080440) (lf 1958059) (lf 1958059)) (lf 3522875))) (node (node (node (lf 598057) (lf 3506557) (lf 598057) (lf 598057)) (node (lf 105015105904807) (lf 9297996781644673400884) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698569923) (lf 6789140486433576091660) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 5570207763) (lf 1135002772535476270) (lf 5570207763) (lf 5570207763)) (node (lf 4228341787) (lf 9298140911126400680014) (lf 4228341787) (lf 4228341787)) (node (lf 1126021967399051474) (lf 140752387293204) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 9187586568371679461560)) (node (node (lf 52228882915351) (lf 1026932874287022156) (lf 52228882915351) (lf 52228882915351)) (node (lf 8338874188302428700867) (lf 17181728782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 6789194542823244169252) (lf 135805189808295) (lf 135805189808295)) (lf 3326223)) (node (node (lf 2751782949) (lf 10603642910) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 140752723410980) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 8191345265104976052286) (lf 16980484325) (lf 16980484325)) (lf 3490127)))) (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 9297996777246626889772) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 140752723509296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718415)) (node (node (lf 1812062219) (lf 10604306462) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 963872580610506806) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 104457765601294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007221)) (node (node (lf 963857191810515078) (lf 1135006071204577332) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341815) (lf 138553766936676) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451407) (lf 7674674279463350894614) (lf 69825364451407) (lf 69825364451407)) (lf 2089087)) (node (node (lf 10805829785) (lf 1117010364392734806) (lf 10805829785) (lf 10805829785)) (node (lf 118211393151171) (lf 1022408384944848918) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915977) (lf 7674701309857208188966) (lf 136904835915977) (lf 136904835915977)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9298185928430976794668) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656582) (lf 140754334236734) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17248886961)) (node (node (lf 43433863553039) (lf 927836090298646572) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098979476296319140) (lf 1144052852273938486) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 936849882931986446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783959)) (node (node (lf 14563942553) (lf 138547525812278) (lf 14563942553) (lf 14563942553)) (node (lf 34638307647519) (lf 1022407284762116108) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699514015) (lf 1153049058022850582) (lf 140202699514015) (lf 140202699514015)) (lf 9408965512754617893054)) (node (node (lf 99517145063587) (lf 16644087928) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352521) (lf 124807723647002) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 8191291214212866113584) (lf 811083) (lf 811083)) (lf 3424565))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1022439175163199568) (lf 14027432081) (lf 14027432081)) (lf 2023669)) (node (node (lf 5436088337) (lf 837765197262700590) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136281) (lf 9371972912422530613306) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 140752387293198) (lf 16711884953) (lf 16711884953)) (lf 141303956283625)) (node (node (lf 18144022454295) (lf 1035930177937129530) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228259873) (lf 124805307432974) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280612) (lf 1153018272367902752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293449)) (node (node (lf 88859811084653856798556166) (lf 1135033558995271782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1044959918857977888) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 1153030368606601272) (lf 2056363) (lf 2056363)) (lf 3195205))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 1071961176731410602) (lf 8486430114392524308532) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14832836805) (lf 8191147079233580695564) (lf 14832836805) (lf 14832836805)) (lf 2007157)) (node (node (lf 115460667523219) (lf 98964972421172) (lf 115460667523219) (lf 115460667523219)) (node (lf 1126004372998078634) (lf 9150611994532729618510) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 990874387567820822) (lf 1810525) (lf 1810525)) (lf 1024123)) (node (node (lf 34636696838159) (lf 1144026464598868044) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953940559313576148996) (lf 124805307432980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 1153030367264423972) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277077)) (node (node (lf 3825541157) (lf 117658348077086) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162573) (lf 828753599156125734) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 1153035866970128452) (lf 16980484269) (lf 16980484269)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3244381) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 8412643133699505373228) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 1022424879901212728) (lf 44535523106831) (lf 44535523106831)) (lf 16040927441)) (node (node (lf 111062084059275) (lf 1134993976576671774) (lf 111062084059275) (lf 111062084059275)) (node (lf 12550824083) (lf 13690830902) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 828750296124751886) (lf 119311441748167) (lf 119311441748167)) (lf 8121147479)) (node (node (lf 3825410071) (lf 112159246352438) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 138555109113976) (lf 4228309039) (lf 4228309039)) (node (lf 52232641437727) (lf 8191210135125922136086) (lf 52232641437727) (lf 52232641437727)) (lf 14093884496544365527102)) (node (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1022425977131155478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 1153030367398641702) (lf 15638241449) (lf 15638241449)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 9372080991117006307372) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1022439174357893188) (lf 1712209) (lf 1712209)) (lf 1153052362330144944)) (node (node (lf 81605370723237347941498886) (lf 1026915281966759980) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638441930775) (lf 8412643141396086767674) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 990896377800671246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66527500640313)) (node (node (lf 10404224882845061103626) (lf 918836587625283642) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911243935) (lf 1022421578413490188) (lf 105015911243935) (lf 105015911243935)) (node (lf 1144036915530023070) (lf 999887084514967578) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 141304291885304)) (node (node (lf 99517413531813) (lf 16912539772) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 127558583386138) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153042462697816112) (lf 1958125) (lf 1958125)) (lf 3473719))) (node (node (node (lf 204807) (lf 3506553) (lf 204807) (lf 204807)) (node (lf 25841409253391) (lf 9298194936729743179822) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107586579) (lf 1044959922616074328) (lf 6107586579) (lf 6107586579)) (lf 2007219)) (node (node (lf 14026940557) (lf 927837189810274350) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280857) (lf 117661435084876) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825608357357961290) (lf 999895880608120852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 136905641107641)) (node (node (lf 18144022421519) (lf 1135009369739460666) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825606689) (lf 124806918242318) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229092) (lf 8191246169420499304480) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244301)) (node (node (lf 127005338443943) (lf 1135043454599921784) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1022413883442593828) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8191345261806441168952) (lf 7315693645) (lf 7315693645)) (lf 3211591))) (node (node (node (lf 1253509) (lf 9060139013) (lf 1253509) (lf 1253509)) (node (lf 3288719405) (lf 119858847760436) (lf 3288719405) (lf 3288719405)) (node (lf 120960776290500) (lf 1153035863212032012) (lf 120960776290500) (lf 120960776290500)) (lf 8389566565)) (node (node (lf 1243022086067363844) (lf 918833288956182580) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1126004372998078634) (lf 9372081009808703979598) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853197) (lf 7010483406417541988374) (lf 14832853197) (lf 14832853197)) (lf 2072827)) (node (node (lf 86441664369572614550798350) (lf 13825531982) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369576645) (lf 124806918242324) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498665) (lf 1153043561404153892) (lf 57731273498665) (lf 57731273498665)) (lf 3211543)) (node (node (lf 7046897705) (lf 9371729710346070769708) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 1022425978204897318) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 1153042464174211142) (lf 7449927759) (lf 7449927759)) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 9298122878036193493036) (lf 11745452195) (lf 11745452195)) (node (lf 100948774286038799349235726) (lf 999900278990553144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040730801)) (node (node (lf 11610988683) (lf 783720902222528556) (lf 11610988683) (lf 11610988683)) (node (lf 3825639445) (lf 14630469686) (lf 3825639445) (lf 3825639445)) (node (lf 135804250415303) (lf 140748226035726) (lf 135804250415303) (lf 135804250415303)) (lf 8523800631)) (node (node (lf 5972893717) (lf 1089590) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 9372081023002843512934) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 8191246163922941165590) (lf 140202699612375) (lf 140202699612375)) (lf 141304358953151)) (node (node (lf 11476983971) (lf 1117012563415990362) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1044959918186889238) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 1153043561538371622) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227943))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 11677384750) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 1022431477910601798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1153051262549885104)) (node (node (lf 1140973581) (lf 1135001673023848492) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 9298122885732774887482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 990900775847247886) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543862660726840)) (node (node (lf 14832377997) (lf 981886982408585274) (lf 14832377997) (lf 14832377997)) (node (lf 105015844126878) (lf 1022438071088152588) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 140749299908634) (lf 1876195) (lf 1876195)) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 1117018060974129252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1022418281220735008) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 7305766438277950718008) (lf 1941675) (lf 1941675)) (lf 3391803))) (node (node (node (lf 335889) (lf 3391869) (lf 335889) (lf 335889)) (node (lf 97318524510375) (lf 1135006070465806388) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728659) (lf 140753059471464) (lf 1728659) (lf 1728659)) (lf 2023603)) (node (node (lf 1204243) (lf 11678048302) (lf 1204243) (lf 1204243)) (node (lf 1116994424494424216) (lf 139651667968076) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610379350227) (lf 140750642249748) (lf 122610379350227) (lf 122610379350227)) (lf 136904835801273)) (node (node (lf 52229017165839) (lf 981896878013235276) (lf 52229017165839) (lf 52229017165839)) (node (lf 13624713411) (lf 124808529051662) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1153042461624074272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211535)) (node (node (lf 1035920284480454790) (lf 94568603549726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 1022431475628900388) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 8117459209618201296958) (lf 1941733) (lf 1941733)) (lf 3375437))) (node (node (node (lf 1384593) (lf 86870478733342) (lf 1384593) (lf 1384593)) (node (lf 11879702673) (lf 138550545711156) (lf 11879702673) (lf 11879702673)) (node (lf 134155184308420) (lf 747680004065902606) (lf 134155184308420) (lf 134155184308420)) (lf 16712114405)) (node (node (lf 84023517438318590189256710) (lf 1026919680013271092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857197) (lf 138552827412566) (lf 3959857197) (lf 3959857197)) (node (lf 16980353229) (lf 8191093041535610290198) (lf 16980353229) (lf 16980353229)) (lf 2072701)) (node (node (lf 122608365609119) (lf 1117005966346223694) (lf 122608365609119) (lf 122608365609119)) (node (lf 47834058006599) (lf 124809065988116) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 1153018272770555942) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162395)) (node (node (lf 15637749927) (lf 9297969755648862617644) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 140752723427366) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 1153049061915164752) (lf 7449731119) (lf 7449731119)) (lf 3211609))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 15637815465) (lf 102266124582956) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 1022431476434206768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718439)) (node (node (lf 7379454317793767374980) (lf 963857190736281630) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 9372080995515052818484) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 140747554865166) (lf 47834326425623) (lf 47834326425623)) (lf 16980549813)) (node (node (lf 7895918115861830975622) (lf 1116991672560844852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1024045) (lf 139652607492186) (lf 1024045) (lf 1024045)) (node (lf 52232909938767) (lf 8191147084731138834454) (lf 52232909938767) (lf 52232909938767)) (lf 1153060609606975708)) (node (node (lf 122058542669974) (lf 14362402902) (lf 122058542669974) (lf 122058542669974)) (node (lf 98531217821732469624815622) (lf 124804636295190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 8191183122324250886182) (lf 16712016103) (lf 16712016103)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 122609439695047) (lf 1022424880303865918) (lf 122609439695047) (lf 122609439695047)) (lf 17248919729)) (node (node (lf 13758734477) (lf 837764097751072812) (lf 13758734477) (lf 13758734477)) (node (lf 101167217918116) (lf 1117018059967332406) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804653068439) (lf 140749299908622) (lf 135804653068439) (lf 135804653068439)) (lf 16712130791)) (node (node (lf 12416393367) (lf 136347495350279) (lf 12416393367) (lf 12416393367)) (node (lf 34638576082975) (lf 1022399588180606988) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699579599) (lf 1153042460952985622) (lf 140202699579599) (lf 140202699579599)) (lf 9445881521099734106302)) (node (node (lf 88253503491431971867082756) (lf 15435874309) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 124805710135322) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 1153029268558086192) (lf 909411) (lf 909411)) (lf 3522863))) (node (node (node (lf 122887) (lf 3506547) (lf 122887) (lf 122887)) (node (lf 1062946280693907596) (lf 113261375242286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448521) (lf 140752723689542) (lf 14027448521) (lf 14027448521)) (lf 974931)) (node (node (lf 3288473613) (lf 95666437537838) (lf 3288473613) (lf 3288473613)) (node (lf 3825655861) (lf 138550948364346) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043081) (lf 999920069864292366) (lf 136903762043081) (lf 136903762043081)) (lf 136905775456473)) (node (node (lf 1802380) (lf 1026922978548154426) (lf 1802380) (lf 1802380)) (node (lf 516145) (lf 15233875982) (lf 516145) (lf 516145)) (node (lf 59930430971973) (lf 999920069864292378) (lf 59930430971973) (lf 59930430971973)) (lf 3211529)) (node (node (lf 30239724199971) (lf 1117019159478976519) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 1022435873407041568) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 7674737348549831868472) (lf 1859787) (lf 1859787)) (lf 3350935))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 855780697969082534) (lf 9371783757939645825076) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14698569875) (lf 8191093036038052151308) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 1812127763) (lf 1135002772669693998) (lf 1812127763) (lf 1812127763)) (node (lf 3959840811) (lf 138552290541646) (lf 3959840811) (lf 3959840811)) (node (lf 1126021967399051466) (lf 720658405899059222) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 9445854497302006923448)) (node (node (lf 34636696870927) (lf 1035940073541779532) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 17181925390) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 8191147092427720228900) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178773)) (node (node (lf 3288670247) (lf 102265185058846) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 140754334023716) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 1153042463637340222) (lf 15906676941) (lf 15906676941)) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 9371783753541599313964) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 140754334122032) (lf 1695823) (lf 1695823)) (lf 17114718383)) (node (node (lf 2885804043) (lf 1026907585519583262) (lf 2885804043) (lf 2885804043)) (node (lf 12148170915) (lf 12482723894) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 120952453283854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023543)) (node (node (lf 1253401) (lf 1144013270325116980) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 139653278580836) (lf 4228341807) (lf 4228341807)) (node (lf 52232909873183) (lf 8191183113528157863958) (lf 52232909873183) (lf 52232909873183)) (lf 14093884496544902529118)) (node (node (lf 10805829777) (lf 1135024762902249558) (lf 10805829777) (lf 10805829777)) (node (lf 127007486173379) (lf 828744801452490774) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 1153025969352065062) (lf 136904835915945) (lf 136904835915945)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 9298194935630231552044) (lf 3288702989) (lf 3288702989)) (node (lf 1071978771065200842) (lf 1022425980218163268) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 15638077617)) (node (node (lf 43433863667727) (lf 981879285827190828) (lf 43433863667727) (lf 43433863667727)) (node (lf 134152566751396) (lf 112162668904506) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571222) (lf 990893079265738766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975)) (node (node (lf 14564139161) (lf 139646903238710) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 1022408384273760268) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144036915530088654) (lf 828750296124751898) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 17249067261)) (node (node (lf 99517413499043) (lf 16643981319) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094345) (lf 124807857881114) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1153035865627951152) (lf 811051) (lf 811051)) (lf 3359031))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 119858445107246) (lf 34637904994343) (lf 34637904994343)) (node (lf 941365585509941392) (lf 1044959922079203408) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056437)) (node (node (lf 5436219409) (lf 918829990421299246) (lf 5436219409) (lf 5436219409)) (node (lf 8120639541) (lf 9298194943326812946490) (lf 8120639541) (lf 8120639541)) (node (lf 1117012018962432152) (lf 140753058463758) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 141303956283609)) (node (node (lf 18144022454287) (lf 1116994970222804999) (lf 18144022454287) (lf 18144022454287)) (node (lf 466993) (lf 124805575901198) (lf 466993) (lf 466993)) (node (lf 107598678076771388835266596) (lf 7010591498306157215776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326217)) (node (node (lf 88859811120682653817520134) (lf 1144040758115811430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 140752723378208) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 8191291218610912624696) (lf 1663147) (lf 1663147)) (lf 3260741))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 1071961176731410598) (lf 9298086853637220974644) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443449541) (lf 1153018271025725452) (lf 16443449541) (lf 16443449541)) (lf 8389599349)) (node (node (lf 1243006692703223812) (lf 98965106638900) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 137451705688242) (lf 9298185947122674466894) (lf 137451705688242) (lf 137451705688242)) (node (lf 68725718605901) (lf 999881586956779542) (lf 68725718605901) (lf 68725718605901)) (lf 1040507)) (node (node (lf 52228882882575) (lf 963883579015348302) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758931139) (lf 124805575901204) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 8191291207615796346916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293461)) (node (node (lf 7046766629) (lf 119857371365406) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 1022421580158320678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 8117504250012521594950) (lf 15906480301) (lf 15906480301)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 8486430109994477797420) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 1022425979412856888) (lf 52232238784527) (lf 52232238784527)) (lf 16040927409)) (node (node (lf 9887652990688889487364) (lf 1144001175697211422) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837768498751226002) (lf 13825065014) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 855771894291628046) (lf 122610110881991) (lf 122610110881991)) (lf 8121147447)) (node (node (lf 5972893719) (lf 113258757996598) (lf 5972893719) (lf 5972893719)) (node (lf 4228309023) (lf 139654620758136) (lf 4228309023) (lf 4228309023)) (node (lf 69825364418591) (lf 1153025968278323222) (lf 69825364418591) (lf 69825364418591)) (lf 115457101795695841518534718)) (node (node (lf 11208532131) (lf 1026940570734198874) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1022431474689376278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 1153035864956862502) (lf 136904835899593) (lf 136904835899593)) (lf 3309861))) (node (node (node (lf 106501) (lf 3441003) (lf 106501) (lf 106501)) (node (lf 95119232770189) (lf 810743594062610478) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1044959921273897028) (lf 44535523156041) (lf 44535523156041)) (lf 1071986469257216176)) (node (node (lf 81605370723245044590043142) (lf 1035922481221517356) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 31339772698647) (lf 9298086856935755857978) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 999903577189629966) (lf 1777753) (lf 1777753)) (lf 13872496543863466164312)) (node (node (lf 10404368998033136959498) (lf 927843786880041018) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551866543) (lf 1022424876948422668) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915261587614) (lf 140748226035738) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3260675)) (node (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 1022407286104293408) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 8560289146082511536176) (lf 1941731) (lf 1941731)) (lf 3522871))) (node (node (node (lf 335879) (lf 3187075) (lf 335879) (lf 335879)) (node (lf 34637770711055) (lf 9372080992216517935150) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761491) (lf 140754334449752) (lf 1761491) (lf 1761491)) (lf 2056439)) (node (node (lf 11879587985) (lf 963865986829303854) (lf 11879587985) (lf 11879587985)) (node (lf 101716906541208) (lf 119860458373196) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584825608357357961242) (lf 140749299908628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956185305)) (node (node (lf 34636831121431) (lf 1144016568860000314) (lf 34636831121431) (lf 34636831121431)) (node (lf 1597507) (lf 124807320944654) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1153030366995988512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260685)) (node (node (lf 127005338427555) (lf 1144050653250650119) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 1022418281489170468) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 1153042463234687032) (lf 8389501005) (lf 8389501005)) (lf 3227975))) (node (node (node (lf 1384581) (lf 125353386082309) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 125356405981236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134155184308434) (lf 17180033038) (lf 134155184308434) (lf 134155184308434)) (lf 8389566517)) (node (node (lf 1237015) (lf 981883683873701940) (lf 1237015) (lf 1237015)) (node (lf 483381) (lf 119861129461846) (lf 483381) (lf 483381)) (node (lf 16980353243) (lf 8117288050842128351254) (lf 16980353243) (lf 16980353243)) (lf 2089211)) (node (node (lf 86441664369572064459407374) (lf 1026933973798649934) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369609413) (lf 124807723646996) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755017) (lf 1153049058962374692) (lf 66527500755017) (lf 66527500755017)) (lf 3227927)) (node (node (lf 11342766245) (lf 6862999537914772619308) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 1022431475763118118) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 1153043563685855302) (lf 7449927727) (lf 7449927727)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 119858310889516) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 1044959920468590648) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17248919785)) (node (node (lf 13758472331) (lf 810742499852582956) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 15301640246) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 140748494503950) (lf 119311441649815) (lf 119311441649815)) (lf 7986798679)) (node (node (lf 3825475609) (lf 1105974) (lf 3825475609) (lf 3825475609)) (node (lf 8523341855) (lf 9372081032898448162936) (lf 8523341855) (lf 8523341855)) (node (lf 122610245099679) (lf 1153030366324899862) (lf 122610245099679) (lf 122610245099679)) (lf 141304358756543)) (node (node (lf 12013854883) (lf 1144034161180262490) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 140752723296278) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1153049059096592422) (lf 909421) (lf 909421)) (lf 3260711))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 102266258800686) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252492816) (lf 1022435875957178438) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 974965)) (node (node (lf 2214731791) (lf 1135001673158066220) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855638) (lf 119859250413626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486395928) (lf 999907975236206606) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 13872496542763149099064)) (node (node (lf 1310860) (lf 12482723845) (lf 1310860) (lf 1310860)) (node (lf 139650796044462) (lf 1022439170599796748) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 140749836845082) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 1135032459349426276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 1022421579755667488) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 7674701319752812838968) (lf 1958115) (lf 1958115)) (lf 3440955))) (node (node (node (lf 598033) (lf 3416479) (lf 598033) (lf 598033)) (node (lf 105015240155307) (lf 7600896326860307644468) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 140754334580840) (lf 14698602707) (lf 14698602707)) (lf 2056419)) (node (node (lf 1543675923) (lf 1026916381612605486) (lf 1543675923) (lf 1543675923)) (node (lf 136351858360472) (lf 117661569302606) (lf 136351858360472) (lf 136351858360472)) (node (lf 122610379350219) (lf 999913472794427412) (lf 122610379350219) (lf 122610379350219)) (lf 9445854497302812360920)) (node (node (lf 52231030448159) (lf 13691297868) (lf 52231030448159) (lf 52231030448159)) (node (lf 13624729795) (lf 124809334456334) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1153043561135718432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 1035923583082487942) (lf 6862999530218191224862) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 1022435873675477028) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 1153030369009254462) (lf 2072813) (lf 2072813)) (lf 3408207))) (node (node (node (lf 1646737) (lf 837756401035460638) (lf 1646737) (lf 1646737)) (node (lf 11879686313) (lf 139650057355316) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 828744798566531086) (lf 1761367) (lf 1761367)) (lf 2040053)) (node (node (lf 84023517546404981246148614) (lf 1026919677798285319) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389091381) (lf 139652339056726) (lf 8389091381) (lf 8389091381)) (node (lf 1810637) (lf 6789149499130388987926) (lf 1810637) (lf 1810637)) (lf 8389566557)) (node (node (lf 122608365592727) (lf 1135020364855738446) (lf 122608365592727) (lf 122608365592727)) (node (lf 56630151028807) (lf 124809334456340) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196222757367775272) (lf 7010591501604692099110) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3195163)) (node (node (lf 11879653541) (lf 9371756731943835041836) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 140754334040102) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 1153042465382170712) (lf 1958119) (lf 1958119)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 15637881001) (lf 8412553061706957799468) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 1022435874480783408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055)) (node (node (lf 1006739467) (lf 981871589245796382) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 918836583665713206) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 87963077918734) (lf 52232641372183) (lf 52232641372183)) (lf 2007269)) (node (node (lf 963853893275631750) (lf 1116991671687872519) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389042221) (lf 9372081016405773746266) (lf 8389042221) (lf 8389042221)) (node (lf 69825364451415) (lf 1153018271696814102) (lf 69825364451415) (lf 69825364451415)) (lf 1153060609606910172)) (node (node (lf 1318945) (lf 1035945570965700694) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 1022405086409916438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 8560118003799113007142) (lf 15638257865) (lf 15638257865)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3506535) (lf 1204363) (lf 1204363)) (node (lf 3020251173) (lf 138550008840236) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 1022431477373730878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15906513073)) (node (node (lf 7527046280383705464964) (lf 918828890909671468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098979476296319140) (lf 1117019159478976566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 855785088431357966) (lf 135804116066455) (lf 135804116066455)) (lf 16712130775)) (node (node (lf 14563877015) (lf 136348502523958) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 124803965206540) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609976598687) (lf 8560289131788860375062) (lf 122609976598687) (lf 122609976598687)) (lf 9445881521099733975230)) (node (node (lf 88255274378863047984037892) (lf 15436128358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 124806381305882) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 8191246178216592326704) (lf 909387) (lf 909387)) (lf 3211569))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 8486430111093989425198) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448465) (lf 140754334302278) (lf 14027448465) (lf 14027448465)) (lf 679987)) (node (node (lf 5435957261) (lf 95666571755566) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 139650460008506) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043033) (lf 140752253059086) (lf 136903762043033) (lf 136903762043033)) (lf 136905775456441)) (node (node (lf 14765260940) (lf 1026922978682372154) (lf 14765260940) (lf 14765260940)) (node (lf 516129) (lf 124804636262414) (lf 516129) (lf 516129)) (node (lf 57731139018789) (lf 140752253059098) (lf 57731139018789) (lf 57731139018789)) (lf 3227913)) (node (node (lf 56628540203047) (lf 1117019160485757030) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 1022438072430329888) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 7969885253729721565240) (lf 1859755) (lf 1859755)) (lf 3547567))) (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352197) (lf 1153011673955860492) (lf 14564352197) (lf 14564352197)) (lf 1728691)) (node (node (lf 12013723795) (lf 1144009971790233646) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 139651802185806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820241098) (lf 828744798566563862) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9445854496202495295672)) (node (node (lf 52228882915343) (lf 1117004866834595916) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953832472922519257092) (lf 124804636262420) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 1153018272636338212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195157)) (node (node (lf 3825541159) (lf 9297996769550045495326) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1022413883576811558) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1153049060707205182) (lf 15906676909) (lf 15906676909)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 112161729380396) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 855785090914435128) (lf 44535523139599) (lf 44535523139599)) (lf 16040714415)) (node (node (lf 11476770955) (lf 1035914784774340638) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 1026922976333217846) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 122052099129358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523817079)) (node (node (lf 1677910037) (lf 102263507337270) (lf 1677910037) (lf 1677910037)) (node (lf 4228341791) (lf 138553901154406) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451359) (lf 1153022669743390742) (lf 69825364451359) (lf 69825364451359)) (lf 14093884496544902529086)) (node (node (lf 88521290481808) (lf 1144031962157006934) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023109831) (lf 1022418280549646358) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 1153029267886997542) (lf 16712016101) (lf 16712016101)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3260777) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 9298276000423524368428) (lf 3020201997) (lf 3020201997)) (node (lf 1071978771065200838) (lf 1022431477776384068) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 17248690353)) (node (node (lf 81604190059559036492267526) (lf 11543814188) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134152768102564) (lf 8043708259921224646714) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076770979996205891734) (lf 999900278654697486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2039929)) (node (node (lf 50031738740763) (lf 139647037456438) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 1022413881831981068) (lf 69823216672799) (lf 69823216672799)) (node (lf 1004422578034032798) (lf 855771894291628058) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 17249067257)) (node (node (lf 125905692565667) (lf 16912449541) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 124808529051674) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1153040263674527792) (lf 614443) (lf 614443)) (lf 3408183))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 138550143057966) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 140754334384208) (lf 1728595) (lf 1728595)) (lf 2007267)) (node (node (lf 10805715085) (lf 918829990555516974) (lf 10805715085) (lf 10805715085)) (node (lf 94300641405253634983526424) (lf 9298276008120105762874) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1794139) (lf 17180082196) (lf 1794139) (lf 1794139)) (lf 141303956283577)) (node (node (lf 34636831121435) (lf 1116994971229945914) (lf 34636831121435) (lf 34636831121435)) (node (lf 466977) (lf 124805710135310) (lf 466977) (lf 466977)) (node (lf 128108474179749) (lf 1153022670414479392) (lf 128108474179749) (lf 128108474179749)) (lf 3178765)) (node (node (lf 88859811120685952419553286) (lf 1144040758250029158) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 140754333990944) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 1153035866164822072) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342661))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 1071961176664260774) (lf 117659824472116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482309) (lf 8191183108030599725068) (lf 16443482309) (lf 16443482309)) (lf 8121131109)) (node (node (lf 10182836929063844724740) (lf 837768495663366196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 137451705688234) (lf 9150621001731984375886) (lf 137451705688234) (lf 137451705688234)) (node (lf 191321265094732) (lf 140747554897942) (lf 191321265094732) (lf 191321265094732)) (lf 1007707)) (node (node (lf 52231030431767) (lf 981897977524863054) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840311491) (lf 124805710135316) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 1153035864822644772) (lf 1908841) (lf 1908841)) (lf 3326229)) (node (node (lf 3825606697) (lf 138549069316126) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 1130507971215212582) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1153035867104346182) (lf 1957999) (lf 1957999)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 9298086849239174463532) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 1022431476971077688) (lf 52232104501263) (lf 52232104501263)) (lf 17248936145)) (node (node (lf 9887797105876965343236) (lf 1144001175831429150) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 14362001462) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 990879885126008846) (lf 135804653084887) (lf 135804653084887)) (lf 8523800679)) (node (node (lf 2214797333) (lf 117656804573238) (lf 2214797333) (lf 2214797333)) (node (lf 8523341879) (lf 139654889193596) (lf 8523341879) (lf 8523341879)) (node (lf 69825364353055) (lf 8191237156723686408214) (lf 69825364353055) (lf 69825364353055)) (lf 141304358953199)) (node (node (lf 11476967587) (lf 1026940570868416602) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 1022435872735952918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016073) (lf 1153040263003439142) (lf 16712016073) (lf 16712016073)) (lf 3162407))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 98967723868206) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 140752723673156) (lf 44535523155985) (lf 44535523155985)) (lf 1153052362329948336)) (node (node (lf 81605370723245044522893318) (lf 1035922481355735084) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 30239992635415) (lf 117660227125306) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854838808) (lf 140750239547406) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 13872496543863466164280)) (node (node (lf 10404369013426501148690) (lf 963872583899070522) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 140200551866527) (lf 1022425976460066828) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 999890383049900058) (lf 827491) (lf 827491)) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 1022408385615937568) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 1153043562209460272) (lf 2056429) (lf 2056429)) (lf 3178809))) (node (node (node (lf 598023) (lf 3219847) (lf 598023) (lf 598023)) (node (lf 91277957943850287122169894) (lf 12080037940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794259) (lf 140754334482524) (lf 1794259) (lf 1794259)) (lf 2023651)) (node (node (lf 14027071633) (lf 981880385338818606) (lf 14027071633) (lf 14027071633)) (node (lf 136351858458792) (lf 125358016593996) (lf 136351858458792) (lf 136351858458792)) (node (lf 104576584825608357357895706) (lf 140749836845076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141303956185273)) (node (node (lf 52229017165847) (lf 1144016568994218042) (lf 52229017165847) (lf 52229017165847)) (node (lf 4765294659) (lf 124807723646990) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8191291205416773091360) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 783718705347707014) (lf 1144050653854679160) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698537163) (lf 1022424878559035428) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 8560289150480558047288) (lf 8389500973) (lf 8389500973)) (lf 3260743))) (node (node (node (lf 1646725) (lf 774706006386376734) (lf 1646725) (lf 1646725)) (node (lf 11879702701) (lf 126455917625396) (lf 11879702701) (lf 11879702701)) (node (lf 134154915823812) (lf 82465117093902) (lf 134154915823812) (lf 134154915823812)) (lf 7852564533)) (node (node (lf 47832447049751) (lf 12080685108) (lf 47832447049751) (lf 47832447049751)) (node (lf 483373) (lf 9298140915524447191126) (lf 483373) (lf 483373)) (node (lf 1810651) (lf 8191075027137100775446) (lf 1810651) (lf 1810651)) (lf 2056411)) (node (node (lf 105014166282391) (lf 1035941172919189582) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412634141899923931268) (lf 124807857881108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 6789194543922755797030) (lf 66527500738633) (lf 66527500738633)) (lf 3277079)) (node (node (lf 11879653543) (lf 7600869300864496861228) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 1022435873809694758) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 1153049061244076102) (lf 8523735119) (lf 8523735119)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 9298140892434703007788) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 140749837197368) (lf 114912858300615) (lf 114912858300615)) (lf 15906709713)) (node (node (lf 112711552835723) (lf 810742499986800684) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557072917) (lf 15435874358) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415255) (lf 999890383049900046) (lf 135804250415255) (lf 135804250415255)) (lf 7986798647)) (node (node (lf 5972959257) (lf 125353386082358) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 124805308178464) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612367) (lf 8191291199919214952470) (lf 140202699612367) (lf 140202699612367)) (lf 140204310388927)) (node (node (lf 8338730055520019054755) (lf 15301640197) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 140754333909014) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 8191183127821809025072) (lf 893027) (lf 893027)) (lf 3309863))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 9297996778346138517550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010118275088) (lf 1022439174492110918) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 958563)) (node (node (lf 3288473615) (lf 1144008872412823596) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407757334) (lf 125356808634426) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 140750776483854) (lf 14564384969) (lf 14564384969)) (lf 141303956300009)) (node (node (lf 14765260940) (lf 12483338298) (lf 14765260940) (lf 14765260940)) (node (lf 139650796044446) (lf 1044959917515800588) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 999903577189629978) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 1135032459483644004) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564335817) (lf 1022424878290599968) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 8191210153817619808312) (lf 2056431) (lf 2056431)) (lf 3473723))) (node (node (node (lf 335897) (lf 3441021) (lf 335897) (lf 335897)) (node (lf 105015240155303) (lf 102266661453876) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 140746883710988) (lf 14430134467) (lf 14430134467)) (lf 2056403)) (node (node (lf 1812111379) (lf 1035923580867362862) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424494424216) (lf 9298122896727891165262) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245066955) (lf 140751447654420) (lf 122610245066955) (lf 122610245066955)) (lf 9445854497302812360888)) (node (node (lf 17044242358287) (lf 13691314252) (lf 17044242358287) (lf 17044242358287)) (node (lf 14161600707) (lf 124809468690446) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 6789149506826970382372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260687)) (node (node (lf 1035923583015338118) (lf 98966650126366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 1022438072698765348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 8117504245614475083838) (lf 1941709) (lf 1941709)) (lf 3440975))) (node (node (node (lf 1384601) (lf 837756401169678366) (lf 1384601) (lf 1384601)) (node (lf 11879686289) (lf 9298185932829023305780) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 855766396733407246) (lf 52232775721031) (lf 52232775721031)) (lf 16712114357)) (node (node (lf 84023517546408279848181766) (lf 1026919680147488820) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8389091373) (lf 9372081014206750490710) (lf 8389091373) (lf 8389091373)) (node (lf 2072797) (lf 7674593214670058078230) (lf 2072797) (lf 2072797)) (lf 14020088513050675347548)) (node (node (lf 104464343359638) (lf 1144027564110495822) (lf 104464343359638) (lf 104464343359638)) (node (lf 56630687948871) (lf 127558583386132) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757233557544) (lf 7231952430489609371686) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3244315)) (node (node (lf 12416524453) (lf 11543167020) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1022418282294476848) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 1153049062452035672) (lf 2089199) (lf 2089199)) (lf 3277145))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1044959919931719728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023)) (node (node (lf 1812045835) (lf 10604290078) (lf 1812045835) (lf 1812045835)) (node (lf 92484965266054652776169490) (lf 927843783054671926) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151174) (lf 101158828064782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443547829)) (node (node (lf 963857191877664902) (lf 1135006071070359604) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 7010591492808599076886) (lf 52232909938719) (lf 52232909938719)) (lf 1139548161054703836)) (node (node (lf 1297054836638023696) (lf 1035945571099918422) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 127008023060679) (lf 1022407285433204758) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 1153022670817132582) (lf 15638257833) (lf 15638257833)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 3288703013) (lf 139649520484396) (lf 3288703013) (lf 3288703013)) (node (lf 999913480378728646) (lf 1044959920871243838) (lf 999913480378728646) (lf 999913480378728646)) (lf 17248886993)) (node (node (lf 25840603766799) (lf 918828891043889196) (lf 25840603766799) (lf 25840603766799)) (node (lf 134152768102578) (lf 1135043453861691446) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798002144061571270) (lf 891813885987192846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783975)) (node (node (lf 12416458905) (lf 138547391594550) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705567) (lf 1022405085738827788) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699579551) (lf 1153043560464629782) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099197104318)) (node (node (lf 88255274414891845003001860) (lf 15436144742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 124806918242330) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 1153030368069730352) (lf 909355) (lf 909355)) (lf 3227955))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 9298086850338686091310) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432137) (lf 1022435876628267088) (lf 14027432137) (lf 14027432137)) (lf 111830139851395718072385586)) (node (node (lf 3288604689) (lf 837765197128482862) (lf 3288604689) (lf 3288604689)) (node (lf 8120639543) (lf 9298185936127558189114) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 1044957166320730126) (lf 16711885001) (lf 16711885001)) (lf 136905775325369)) (node (node (lf 1302559) (lf 1035930177802911802) (lf 1302559) (lf 1302559)) (node (lf 4228325409) (lf 15233925134) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280644) (lf 140752387293210) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260681)) (node (node (lf 88858040197222780681601030) (lf 1135033558861054054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 1022439171941974048) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 8191246182614638837816) (lf 2056395) (lf 2056395)) (lf 3178821))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 1071953480082866342) (lf 113261777895476) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832787653) (lf 6789194529629104635916) (lf 14832787653) (lf 14832787653)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 1144009971924451374) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 8486529207877977800782) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868874) (lf 855766396733440022) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2056315)) (node (node (lf 52231030431771) (lf 1135019265344110668) (lf 52231030431771) (lf 52231030431771)) (node (lf 97926681079912863791333380) (lf 15233925140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 1153025969217847332) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227925)) (node (node (lf 7046766631) (lf 112160789856286) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 1022418281623388198) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484301) (lf 1153030369411907652) (lf 16980484301) (lf 16980484301)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3195229) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 113261241024556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232238784583) (lf 1022421581366280248) (lf 52232238784583) (lf 52232238784583)) (lf 17248936169)) (node (node (lf 13624254603) (lf 1116979578067157022) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 1135009369000722486) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 17180082190) (lf 122610110882003) (lf 122610110882003)) (lf 8121147495)) (node (node (lf 2214797335) (lf 102263641554998) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 139653412798566) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418639) (lf 7674701301061115166742) (lf 69825364418639) (lf 69825364418639)) (lf 14093884496544902398014)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1022424877619511318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241481) (lf 8117459196424061763622) (lf 15638241481) (lf 15638241481)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 1022435875822960708) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153052362330144976)) (node (node (lf 81605370651179753903570950) (lf 11543830572) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638441930791) (lf 113262180548666) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 140749836845070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66528305946681)) (node (node (lf 50031738707987) (lf 918836587491065914) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216607263) (lf 1022418279878557708) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915530088606) (lf 990879885126008858) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 17249050873)) (node (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 124809065988122) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 8191345257408394657840) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424567))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 139649654702126) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 1022439175700070488) (lf 6107619411) (lf 6107619411)) (lf 2007251)) (node (node (lf 11879456909) (lf 927837189676056622) (lf 11879456909) (lf 11879456909)) (node (lf 136901614280873) (lf 9372080998813587701818) (lf 136901614280873) (lf 136901614280873)) (node (lf 52233044189211) (lf 999890383049900052) (lf 52233044189211) (lf 52233044189211)) (lf 136905641238713)) (node (node (lf 52229017165851) (lf 1135009369605242938) (lf 52229017165851) (lf 52229017165851)) (node (lf 401441) (lf 124806381305870) (lf 401441) (lf 401441)) (node (lf 9003074085041039229124) (lf 8191210140623480274976) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195149)) (node (node (lf 96218610196643) (lf 1135043454465704056) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698520779) (lf 1022408385884373028) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 1153040264211398712) (lf 8389501029) (lf 8389501029)) (lf 3162439))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 9298122882434240004148) (lf 1450033) (lf 1450033)) (node (lf 1098999269854691524) (lf 1153030365653811212) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8121131061)) (node (node (lf 1243022085866012676) (lf 837768495797583924) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 137451504287914) (lf 9298194954321929224270) (lf 137451504287914) (lf 137451504287914)) (node (lf 191323345494106) (lf 6789122477532624715798) (lf 191323345494106) (lf 191323345494106)) (lf 1007675)) (node (node (lf 52231030431759) (lf 13825515598) (lf 52231030431759) (lf 52231030431759)) (node (lf 15369543875) (lf 124806381305876) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 8191345250811324891172) (lf 66527500755045) (lf 66527500755045)) (lf 3162391)) (node (node (lf 7046832169) (lf 139648580960286) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 1022424878693253158) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1153040265150922822) (lf 8523735143) (lf 8523735143)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 1022435875017654328) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17248936113)) (node (node (lf 9887797121270329483268) (lf 783720902088310828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825639461) (lf 1035945568885194806) (lf 3825639461) (lf 3825639461)) (node (lf 122610110881943) (lf 999887084514967566) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 3825410069) (lf 119855827861558) (lf 3825410069) (lf 3825410069)) (node (lf 4228243487) (lf 9372081021903331885156) (lf 4228243487) (lf 4228243487)) (node (lf 122610245099727) (lf 8117459187627968741398) (lf 122610245099727) (lf 122610245099727)) (lf 141304358953183)) (node (node (lf 12013838499) (lf 1035947770123173978) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 1022439171270885398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016041) (lf 8560289140584953397286) (lf 16712016041) (lf 16712016041)) (lf 3211559))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 837765192095285294) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 140754334285892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1153052362061512880)) (node (node (lf 1187857) (lf 1116987274648551468) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 9150548933142830039098) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601495359512) (lf 140750642249742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466033208)) (node (node (lf 10404369013426501148682) (lf 981886982274367546) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 140200551768223) (lf 1022431474018287628) (lf 140200551768223) (lf 140200551768223)) (node (lf 843875) (lf 999895880608120858) (lf 843875) (lf 843875)) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 1035953267681312868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 1022413883174158368) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 1153049059767681072) (lf 1941707) (lf 1941707)) (lf 3277113))) (node (node (node (lf 204817) (lf 3375485) (lf 204817) (lf 204817)) (node (lf 91277957943849737030778894) (lf 1116991671687888948) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728707) (lf 140754334498910) (lf 1728707) (lf 1728707)) (lf 2023635)) (node (node (lf 14027202705) (lf 11678031918) (lf 14027202705) (lf 14027202705)) (node (lf 136351858458776) (lf 138552156323916) (lf 136351858458776) (lf 136351858458776)) (node (lf 104576584825607806998102042) (lf 140750239547412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141303956054201)) (node (node (lf 34636831121423) (lf 927853682484691020) (lf 34636831121423) (lf 34636831121423)) (node (lf 13356277955) (lf 124807857881102) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1153035864554209312) (lf 57731273252903) (lf 57731273252903)) (lf 3162383)) (node (node (lf 8486285992611741450374) (lf 1144052852877934716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1022425978070679588) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 1153043562746331192) (lf 7315497005) (lf 7315497005)) (lf 3342663))) (node (node (node (lf 1253521) (lf 783713205641134110) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 136351522422836) (lf 11879702697) (lf 11879702697)) (node (lf 134155184259268) (lf 720658405899026446) (lf 134155184259268) (lf 134155184259268)) (lf 16980582645)) (node (node (lf 84022336846697872777953286) (lf 12080701492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1024059) (lf 126458199326806) (lf 1024059) (lf 1024059)) (node (lf 16980353243) (lf 1153009475603660822) (lf 16980353243) (lf 16980353243)) (lf 2056379)) (node (node (lf 122606352326807) (lf 1035941173053407310) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630279) (lf 124808529051668) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 8191147093527231856678) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293463)) (node (node (lf 12416524455) (lf 98967589650476) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1044959919260631078) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 1153043564356943952) (lf 8523735087) (lf 8523735087)) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 125355869110316) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945547) (lf 140752723574840) (lf 122609573945547) (lf 122609573945547)) (lf 15906709681)) (node (node (lf 11611021453) (lf 94566925910060) (lf 11611021453) (lf 11611021453)) (node (lf 93091568007182266614972436) (lf 16912449590) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 118211661586583) (lf 140748628738062) (lf 118211661586583) (lf 118211661586583)) (lf 7986667575)) (node (node (lf 5973155865) (lf 126452763508790) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148511) (lf 124803965108236) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245034143) (lf 1153035863883120662) (lf 122610245034143) (lf 122610245034143)) (lf 140204310257855)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 124805307432986) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 1153022671488221232) (lf 893003) (lf 893003)) (lf 3244331))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 112161863598126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448525) (lf 1044959921408114758) (lf 14027448525) (lf 14027448525)) (lf 958547)) (node (node (lf 5435957263) (lf 810743599364210734) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730988573316399126) (lf 126456320278586) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885015) (lf 140751447654414) (lf 16711885015) (lf 16711885015)) (lf 141303956299993)) (node (node (lf 1802400) (lf 12482723847) (lf 1802400) (lf 1802400)) (node (lf 139650795946142) (lf 140752723214348) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859747) (lf 140750239547418) (lf 1859747) (lf 1859747)) (lf 3383707)) (node (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 1022425977802244128) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 1153025970560024632) (lf 1958091) (lf 1958091)) (lf 3506491))) (node (node (node (lf 598041) (lf 3473789) (lf 598041) (lf 598041)) (node (lf 131404458762415) (lf 8412553066105004310580) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 999876089398591500) (lf 14430134419) (lf 14430134419)) (lf 2056371)) (node (node (lf 3422724115) (lf 1116988374160179246) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 119860592590926) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 999920069864292372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445854497302812229816)) (node (node (lf 34636696870935) (lf 1026932874152804428) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161633475) (lf 127558583386126) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 1153012775078117412) (lf 128108608413863) (lf 128108608413863)) (lf 3293455)) (node (node (lf 1384489) (lf 9297969747952281223198) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1044959919126413348) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 1153035866567475262) (lf 1941677) (lf 1941677)) (lf 3457359))) (node (node (node (lf 1646745) (lf 918821194462494750) (lf 1646745) (lf 1646745)) (node (lf 797232803100295312) (lf 9298194940028278063156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 990874387567788046) (lf 52232775720983) (lf 52232775720983)) (lf 16980549861)) (node (node (lf 118208171532435) (lf 1035926879268028468) (lf 118208171532435) (lf 118208171532435)) (node (lf 434221) (lf 125358956118106) (lf 434221) (lf 434221)) (node (lf 16980353229) (lf 8191102048734865047574) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345131228)) (node (node (lf 122056529404054) (lf 981902375571374166) (lf 122056529404054) (lf 122056529404054)) (node (lf 98530627489893313900199942) (lf 17181728788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 7305739406784581795878) (lf 15638257893) (lf 15638257893)) (lf 3277083)) (node (node (lf 15637749925) (lf 1144008871808253996) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 1022424879364341808) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958095) (lf 1153043565162250332) (lf 1958095) (lf 1958095)) (lf 3293529))))))
set_option maxRecDepth 524288 in
private def p26071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20a4a4c8ef137a196c32985bd0c9618c431786dd12e6080406b8949140a020c722804f0aca257c4e449499292281601e803f18b62f8c2a28c369293035c32586530dba08044b980831c8a16f432d86530aca013c37b895f05ee25224afcc5b17f6155c6224945838a2fb2477c9bd0cb6194c2de864b14be25142c686310c5e153c36e85510402035c01f808312be1bdc181830105ee228c0d988ee92bf1bdc4a882f505e622ec0d98908928b26f42de895f128a08042cb8630937b194c2de864b0b2a18bc1de86da928b297c2e485bd0dee281431a8945158e26ec4de808301a2090c51449458dee302c17b834f128a250c5e68ee981aa020a502ca5f0dee3be418182f7140a25144a18ee89df3297c37b8ac7137626f4041827d14530bd4514495f94be194c32586dd0b2e1654610834d06962f34605862b12bd29f604f824294bf194c37b864b12e6297c36f8c2102520d345e64a5f8b1a0b4452f8ac705e629f252fc2d10b1a0c0417b8a5e92e7194c32586db02561b724afc5c70b7a18d4626895f01a6020c71f8c4508522d8c20889729def132436f4ef5897e26562958c56932726544c980829de3071437986f706763bc2779c78f0e853bc60ed8bec8e8f1d1c07588370ed139860318e610ff93bae77587449ddf0ea408e84bb087a3bb63fd8eeb908a1f9a774c27d01053b9e0318747106e1ff425d495f989a171c01f803b080a30dc5a083e512bd3b962e485bd1c8a09b24dfc9bf1382020a771c86b1d8e3af2770c30f18513b7e09580829dbb142456e4edb84ea3b6630082689daf1bc427e8e0a88f3116c1ae838e88e311c432784789dab0d741ab846e9da70a441478e809d0f1bcc3058e869da31bcc35386030e453b3e37783211d2d3afe34f8ebe9c331bc43408e189d9b034c0c647ef909a1fba3f0c8150fc13b2e095820101ae020a3e0c7c50f813b263d88ec79072208a762c38d0ac539be29b8e6e9d871a542f7870a9d83170c33084e49d7f03d415f4ebd86fa156275dc36b00613ae610082dc9d6f10fc2144e858776020a704c3cf08aa13c42724e078dee381c1778e09051e0a447424eb58dee13f42ed8e0a8ef3214c3bc4eb39cc2018a703c6f70b96087c1108e069d63113c2444eaf8bba18ba41ac8350b5d3ab62fe87209d5718041324ea98d521c82741c6e90d2e1c3a42cc6f70cca0a3c1488e8309cd1cd639a88589cef1bb41e385d31ced3a9e10d85cc9d4b0f2c2154ea38ca219942394ea18bd6028c121480390ca200a388c6eb0e213a7e37b822105dd3a7634084fd0e053a6e2fa87109d3317f43934e978d321c3a74ac45708b200c2749c6f7066a1ca2257c20304fd12a6257865709511c362fb86eb0d320cac3864e918bfe1732747c3d707a600c2746c6eb0dfa1e8c745c6eb0d2a17bc386455d8a6e1572744c53b0c0a0e34355856a9cf30f2c73c4e8786661c8a716c1f903e61542417c53b0a7e075a39fc73f105e16ba405c5df1c9208fc13a81d68e771cec4054e258ba613ac431c5090dd638b437e88570e7e200c4318e249c5b14241e485f50dd618ec31f870b1c5a1342402c85b10093a161ed8e8387b200c2740c3d1079a00c2716ce2d100939ce73988689cff14f429f80309cfb1a5c287870a9cf7114c2564e798bd6391a73bc8670e6a2014431873f10ae13ac37e863f09a139ae375870c85e31bdc1784e678a72179472347a39cd6218a39ec73d0f451ce637587388e6f1bac38988690e6e1ebc10682851cce39d61a582b89ce721344104e71841a095216bc2d70b5d39be1be855c8e73082418c87389ccf1c4c73382548f4316bc404883910691ce6389886b0e721e8413882548fb3028c122470b8dd61c2a1f5c4d107d6200c43287d89cdb200c735c86510ad39a641c87a09ccf1e8441c886a9ccb075430381d89cc701340ea86071c6d398641b87469cbf0d5c1c84e5d807e023c1f880a49cb700f40f9819303710ab601c811901e10a8e15186510559396602681f504ba075272bc7651cab21543c2413788b6138209ac137000e04d2174c28905d1125632c8665094d123e24784950ccd394e2af83b51c8139460c981b69c9f1a241534e4d809e0d6c1e5838e9c9714e429e83749c9307d40f9823e88070ebc1d884029c8f1bdc10a85cc9c8301347204e45809a07dc0414e438672182c19e4e4183b200bc1c94e3f809e0ed40414e3d8a761bcc35386669c770b6c169867d05551e3e42a878e9c6b013471a4e3783e638da71cc127031938de026819303b138d60ec801901051f3e02681f503b51ee642987ce82e70b940b987b910b61e020b8c323015605c2719c6f10bc219fc380432d8dd61a6419687129c6320fc42687ba9c5f18342174e1d8dd60a1434c82e51c3a1c32716c73510cd381670284e69c570a241554e178de2385a714c5390a9d389e3b988450eb5389637585f507921c2c32184d09c470ee436d4e21825a0b9228bc6f508b6145c1ea84de9c3f14e41b985529c3b219c70dc85b0f71386627e86fe9c2f13f43834e158dd6200c402873f0e6a215c43386fd0b361c2a709c21505d9134e096820d09a619141724e118dd617dc104870d106316bc43382d790b620c216ac2d700fa0b52707c66f05961ada706c86510c5382e34087069c13139433282ee9c0f1394702c46108c600c2701c35b072d) (q (ReplayFast.packedGroup 6 0x114c23a46e595c6142458046e38dc619243724e3187ae02426aec12502461b7a697c6db0dba04ac1694cf38bfe3a9264ac67b08aa199a4a9c06b004206e24a2cd2f19e6057464a48ff8bfe10fc31a48f98bfe1654221862e91d314dc2f9869d038a156a463c53b1c61208e3508ae480cb019462289af10460c0c45fc2f71141208e4d780651dba086c45f406590460194039882f0a762fe446b8919038a269245fc03b007a0c0c33e82451135208e4d782ad1dba254c411870900ca00640398d5d03aa0cec7188d8b117e230e17b88c6917f0bdc4a381c51219208e4a9803f0eae019400c807303aa38c441183150632230a411c06500e600640ea88230cfa22fa411c8230cfa23fa411c5f70d2a3a2c4358839104619f447c88e9038a251233ec03d0cf9254e77089530d423ab4572833902f2314a4a9c2f712a53b8601e88f50cfb19f471549cb8ef204c24dec9cb06220a0c16185350be61a740e289bd057215b43d9855b0f8a209a76ec301135d38c62c186a3132936362c18d858bf618c26bec67b0db91f7e41c87de9abb0c6418788c698af14143854c53807604ea248c4910ccd30de7648c36979b00ec01e8bcc989b00f47154c45807600f413a8211048130de14182c3057130a62e08634984338c43234bfb83c22fda5f1c0631852025a5e6c21504892d06037807304fd2b962fe8722937b00f401f8d5d1b0a15146be49958bf615924a4c5271d59251629a803d007e357c2ad85451b19208622a84f508ed1d5e29c87568ecb208442687dc8eaf19e42c6854e855b0ab401d803f0b8e1d94202803b007e1d5c4ad4765855a00ec01e89490b9218ac120862b0ec9206e25f84a68ecb22b401d803d0ec91e2e41c881a8ecb302c5f1822916811d5e6268c3707ca2d023a2c04310a61d5c05746e78bde1562329c8450e8a018a325c7e9030e1f0c3c545479dd6018a156c2ad0c96194c4de89490b2e16f42a386350dce2b945e687650db20d3461047fb80c63bcc0d14765989a192c3298ae5179a03243568c530752047421d87e7108a1fec25d42ad8c96194c4de89490b2e16f42a386350dce2b942c186ad081631345e680c9132a314c08e82ad072a2512156cc4d18a60ea4205847b09721fec3fc884510aa1f9c3b2843d055a25125c0c12301050ab61ef83911cbe00a461b83e51682033c052823517c62e0414e82ac932b31344ca8b63128a104c2498c56932b313420586f50de60e54622840f13292e7612e81d695cb281440c86de92e71fdc3b7c8530edd23be76388089033049c4b946e78b7a171c02784290dce1b6440c894511dd20f642d883d0c8d25166268c4508222d8a477c65d0096013c32984ad12d6314c2408c449033012c5ce46e78096246c5ce86e705663082373c04d17f5151e4778945129215b44de8ae50c9619c42e785350dce197423a847306c613a42a38819109a217437e47478e8e018a570c18715c21dca72ac7f91c7f21543b24ad989d62b62614cadd0e852b9631586d915ca03546108c2918152b9636c862b0b2e2b9262dc4eb12b92b966108c0b15ca020c0948c2986a22f32572c5bd0b920134133804b1842302c5ce8b6317f60acc12688c495bf036c07c4adb95b62b942818afa95b714142848ada94bf2c0c514cadf0a1e2bca4a2c9490b2e26f432985bd0c9628a431a89450dbe26c452f8c290ca6192c36f86f50de6111477a4a5f8ca6192c36f8a5f088a30a6264808294bf194c32586df097e297a58cc12502011d3e72a874e928b251437986f715722b3c565c309155129be15d8a3d90d21ebe42687ae928b252436c85bd145218d42c1859711de26f4614894500d228f456581d9005e29bc2a0865d0c9610fc58c4c298b7a28a431a844500ce252436c85830b2e26f4537cc290de6197432985c90b7a1bdc51e833d04ce0764017839118b6129c5374c5b8dea1bcc32e865302f612b42954b1986ea11d24a2c6f30b9216f40418e4513ae099c4a2483f909a20fc3234b05908a1fea57ec78315eb214c3ab4ae1908a1e1a565c5c90b7a099a537cc5714bf1bd43798a5f160a2bc42818afc94bf297c76e8af494bf14142878ae0947b1bcc37b8a6e945325242c185970ada23bc4de86f30ca61bdc325862b14521b7c58c8a3d05a2048c55c8a5f04ea29be19d8c2894bf1bdc55c8a5f14dd2ae61878315151d29be37b8acb05e629fa52fc5350dce197432985c70b7a1bdc55c8c5b14be29ba55cc6950bde12b455c84aa98b71a542f7842b08522ae628083770e2639cc2ac4a6f8dee2ae41798a6e94bf1a542f78a5f0e2621ac41c88231d7a2acc17a8a1494bf143c5714a3d8b2e160c329864b0dbe2c64315856d0a6a1bd4373865d0b8e16f451e82791dca020c71f83070096272425684290bde1a5452f8c5b131528f62cb858316321bdc3e789451dc22b2c51e8a8f06323bc2770c6f30dee0cec77049458de61bdc19d89c911c624a418c894496333b8c37986f7159e294c1858b1913ae3bc45544ee38de61bdc567827505ea28c2514c6f314522c5262dc7131dc625ea5f6c7e515bb21543a74a5f8a02297c282850908562b7252fc50115ea143c2158ae094531bd458089490c56160c2cb89bd0b8e16f458684c914521404284842b15c528a64d8808304f2293413e8a250d2a17bc39c81c5153d2816094897381a6) (ReplayFast.packedGroup 6 0x3dee351856a9ef30ddc20d432d901a1cec3e0886d1076169c1964f77836615427bac1c504a93dce35585649d933b2415c4f7185120baa42dc5f910b53dbe34484749edb08841764f6b8b3a1bf27b4c74910ad3d9e15986b69ecb172c1214eb181ea1a7c7584f63824a041a7b0c3cb0a593d7e0fb81da9ebb01ec0c64f5b8d1211ca7acc45308e53d5e09382da9eab028c0a24f5385120a9a7a8c1b30bca154a7a7c47702520ee42654f4d842a0bc27a5c2890ccd3d26177821b067d151e2a384389e8f1a34335859e9e8b173c33886fc9e8708541744f41843e3cfe1108e949e7b06ac11f4f3b824e020a303c6a30c0d3c361e78f0c9e731a9c30187209c2b17ac05184068b3f3854268859f0b4a1bf43d1870a9e670c6c38746078b02181a716cdc909023432303c5630ad216c43038e2d1e66075279bc45508dd3cd630385629e67064c2a84f3186ae0e3a797c4f108aa0dcc23b4ebb85163aec23b4f2d820212b26a9cd571aa6104464c4f2b83f20752794c80509a13c9e1b287c300c5164e40988468a9f164c2a74f25907a219a791c21b04d9388609181008cef19dc7104f218cda15bc35a4f1f842a0bba78ec20105a5209633d86da8fc30f24227881f104a20143f087f309ae106c0ae848c9e3709a4135821903b13c6627484d08fdf121c3f788069e2f086c1784f1587aa11542734f1383e207942ad4f118ede1cca787c6a10e413c3627884e29e17182c7544ef18ba61bf25f1c5e317c53bbe3358ebd8ba613ac70e8e6d0df93a5e3048ea88e0b13fc2f387049c43179c27f86fe9c3b113c2758e05878e13426cac3c909a132561e384d497c71a141b98e28973b08341724adf8d422526304872090cb1f743f7848690b7082440044278b7e109a42acd950aae37ba429c357072521362b786b2909700cc5f143eb8dda0faa39bc3250e6d05ce377817289a70c8c269480b809a202a422c6f51c09153e29c854e9087032477748418d363af239cc5f70e7120ee3778e2090730c8470e455b8a6e156a41bc6eb1de120d637a8c949067011456f46e78a6e1b9a416c6f3129120ae0268b9c9033080440c481d82460b4a3ecc5eb0fb1205e3758e968ab314dc2ac41a5806e06920d3c037034d068e01b81a286cf00e41b3436580720d921b4c03906d1024e0198092812b00cc04a40978066025a07dc04501f503e602280f881fb011407e40f7808a03da076c03501d902b602180ac8163010c05840af808602ba05ac043016902ce02180b28393011c0e441cb808e072a0e3c047038d03c601a80f0839b011c0e640ef806a03ba075c03501d50e060248380870701241c1437f80920dfa1c2c04907091c3e375870e902b216c40b474990ca1d22409c86510391fae43287ea8f5721943d54013906e004a3e5c8370f951e6e41b879a8f2320dc3c84753906e1d4a407c83710591d7641b875c8fab20dc3ea4287908a0a1a3e9c84510551e6642287988ee721143b94767908a1d9a3e2c8450fa51ece3e287b28fe720543f94801907220d23e6c84d10951ea642687a88f871f0c3e647e98f8620023ebc7c30fd11f263e187d68f3b204c3ce479390261e4a3d3c855101d1e7e42a87c88ef721543bd479590a61e52323c8430c8d1d2e42086468e9320ec32345af906616ba143c7a7050d083e3cf820e80c71d2c03147438e92018a3a0c74300c51cce3a0806280271ccc0094e9b8dd63a6a172c6ef05c91bf637486fc8e271bac38944d58dda135226bc6ed09ad134637684d08a9314d42a4454b8a6a152a77ec04f1df92c660258b1890471bcc4114ae58de62b924cac53b132933ce21f8cf291ff177447f42ad8de20ab223cc04f08f1384e37b8e129db7084476d4e998de63a62756c6f31d593aa63798ea89cc707cc7314e65809a3992705c6f11c153a763788e9c9c5b14e47164e5f809e397a73ec5f51cf904de37a813685d31bdc1744e5183e63942729c1f91ca5075602681d483af01340eb41d9809a07620eec04d03b90e4e0278392872f013c1cb4391809e0e421c7c04f071d0e5602783949c07013c70147258de61c92391c6f30e451c9e37987268e431bcc39047298de61ca20edc04d03b506de01e81b689c71bd427144e18dea1382273c6f509cd137e37a84de89cb1bd427247038de21c0a0cec53f03390d8629e83608ad714ec2b541038096040a082c04b020904260258108820f012c08340a580760292080c04b0201154629c85508ad314ec2b445678a76159a2b2c53b0ac9158e29d8562836b00f40da41bd807a06f20dcc03d037106ee01e81ba86eb00fc1ba42eb8dee0baa176c6f705d90bbe37b82ee8aa714e42a947078de21c1a382c6f10e091c0637887008dff1bc437f4e098dea38224a9c03d12a51d5e2ec8756988b177c6224ec18dea3b02417c04d105d392e01f8e4a98cb08ac1138c649e130e4c29e835d0ccd3c1e33380e91e013c162e28221043e199c781c45d08be00c2780c5c50b86024473f4eff805a00941ee455b8bde156a77ec35b07213bee32686550db53be602682669def19e429c85510dba07f46974ef58cf2163436d4ef3960214344f64ec58d4a17fc29d85831d893bc62f986950e253bae33d8ef69dcb32d41268d8a9c472b8c2878af88a9f19e4711854e9dc71a9433d84bf0dbd29462fb85ef14a13b8625f84a89dbb))) (q (q (ReplayFast.packedGroup 6 0xafc2b0849f01ce157c665855500aa014c3588579101e1ff483f9083020923ee0288047193e0b646578049197a0afc2af8ccb1cb6326c47d8905198123ee0238c9f16c22d8c0248cbd057e158424f80e70949127e0248cbd008e327c15f855f199615840288b6316c2194433d868505b2396c6578c9b124633042358cb711f631ca15fc047193e012465e8b6316c20afc0ec802b0336252c24f8e410209252e0248cbd008e327c15f81d9005612946608e371936014433d868505b232bc4918ccb076a1662491c67b120b1ac4482829b18e512960928fea857f012465e808100fa0afc660849b072600b408242bf808e327c0fb8caf03f2332c02884b30d621b8c48282c3124501460238c9f009232f40798b6316c21a2484080510942126c24f8cc10502066c14484a503b207740fc81f71e16332c65786b11246252c4e989c30d320c8415f8a3d1d1512960248cbd00a2011c64f849b198242042af8ccb094a07dc65786b1135512960248cbd008e327c2af8ccb00a2128479c907316c22d8c344849f093633048408e5905b6326465784a50d6232d4491831513a541ce5b08b63009232f43448051093e126c0908e59193101460238c9f009232f40289073024604947208caf1982157c3588cca80a30a54002805120e6420c63990770ff141ce83e8689008e327c0248cbd16c62d84839508380a2015409284bb1981420683e8689052a011c64f8049197a00140288b6316c21ab463980ed0eda1fa483f8e5320e6048c09286e2a0ff012465e805100aa11ec24d84b7198141f60248cbd07660ebc03f868908ea114c22c8104a0f71f2c3fe48fb8536151447d5073820a00b40738561072512960908175020e0404072849f893e12943334e59808e327c83d8049197a066c0ec90731cb22b346574e5986a20d1c6518e59196941ee0fa81f719460d4465750798f0a41de71f80ec9c8301fc03e8e40a0eb07dc0ec50738abe158436d5071851e087c1784f2b8ad63cac2b1436d8bc60db42a9506f8bd60912836c0cf01ae1012835c6c10d9a199a834c5dd20cf112406684068c4b189430c85cca0cb012c0c1506390b2418417848598cca2162830c5cb043e0884422505f889e135a80dd01b108d41760fe81bca083231c6c6905b03ea410282dc5fb0b0618ba82cc47507fa11ca7cdc75d0efd18e62298f9a8c6f18e42d88636908314dc42050579d821732736c6fd1cda365282ac6090a523a4a829c02b03a9414628c8728a09f048c08348139026215a42cc4e707b62162826c38d0d56129a62bc69718ad412e27c8e0aa09321a43e686b29fc7084c10b8fe29c3f1a1470f5047862a39aa822c1fb04fd164e35985930ab1410e14682aaa083035c13f503f8afe17ec3174fbf9f7e39aa81ec1ff037940ee1418748a073195c22b86db206f0eec1ba503586e61d5a819c19303a940c610282da9e7f19948098f3f05dd40be1e783d906e940b61b58360a057114c2654815902a2122814c129204f03540c650259c1a39aa811c28d054d408612382430356085c018501f88aa13d47ad501d8cae1b8280dce0d0e153dde2f28f76a0330a6c0d146d182461b443639017820a039e07380e50ccd40563e487608803036c07643f388020fcc2e6464b8192192a809c28f043e0bba808c39b06aa03ac7ff8364a01f155c0e442d9824607dc16c500d818200cc02280db0e8d18762dc85cb080d184630e86110b991f0e2ec8598885b0d541b24427884e10b23aac7c30ea9402e03e84ca9bfb01dc265485590aa37f2804c0f7001b00340e3500788aa13d42705005876a0e52801c6490cae11ca800c60b066e1c9a7ffc7c30ed93ff609484ca9ff704647f4474581121d127fcc3a10ca53fde2db85cb047d3fd6341870688d7119423586669fe7036c0754ff18d86166435584ca9fdf065c0dc4fed81da001c0494feb893604127f4c0dd01d53f9e41987711c7e03aa3c6c7950f191dae3c9876a9fbb02147ee4fe595ba1d627d9c0ed1f6603e27f1c28d00613f8604280b09fbb02bc7ee87589fbf038c09980f90ee61df27eecadd01293f6e1ea851f09cd3f6610a8f1f05120a3c12182451faf07ec0dc4fd58d123f4e15382ab03fa06da7e8c0d31c713a1601f8e8494c3298417a89f894130bfc1798a0890a31fcc4284fcf8a0a3d1a7e6c50515fd166e2cd8e6a9f97038c07b4fc9811202ba7e3c3a918952c4e61d8bf50aae3142325c64b08712c2e589856f16152b3609182da940f2b3451682f7140d2b3618182f515993f1634a8e8b1ce61b9a7e1c0e900613f0603f82da90a70ebc4294fbf8f9a21a27dec18f03453eee11a81b693e70c0c17b830113e53ee627d84729f6f04840834fb581da3ece71f87709f6305746494fa386263e8a7d7c2f1052204227d6c21b05d13eae0f58eb29f530bac17686590b821c8a7d3c7530ed13e867598fa09f4b1a343874fa381ea1a7c7cf4fa18ffa12da7cfc2c305060aea7cec86d10c21c44387859b0c761bf27cdc6890ccd3e6630286ab071a158a7cbc283107d3e562d682e49f270c8c106883a9f2308441214f8f8182025a7c6c60b06661ca27c5c1b305553d261448f491ee13e2633182ee9f0f180c2b54f85858e1ada196c285063e0cb27c1ce8f0b991e8e37e87a30e1d3e0678282ee9eff1a1c71446078cf2181a7bec5d50df9) (ReplayFast.packedGroup 6 0x1bdc7824f09809e3c221f5c3c707d51cde2fb873689a71bbc269514f875a453a6fec15d1bf92b860718ae0a22702fc88950c58112431202ac05515754036087900ca2b713647034f2f8d0a3cba8a3c11322b5450608b9146a22b0edc8a04ee980963ba285ac1172169434e05f9114a18f02fc86350bf874e42fa85bc113216d0fbe1f790d2a12f078484b4f39821e3ce24e9c5df13a545ae08a80ea9fbb02e47ee442d873e10b2886c1130801403e0f3900ea03307a480c432d8a1a0cb2790c68f1e4143360ff910ca19307f4866509f877643227dec1e11f79412e2d9909e908317c4420503f8bb240fa7f0c0b91fc13eee0fd8fba9e271a54789455b8d2a156a419c10d10651b9e34a86e6905b1aa4416482b83ea20aa819c1f32065014602180509ea31a1c7a84f318bce412a2dac3af1e610ab62da82ac9cc7064c7314e5f875e397a728c03d1ca145a6306826c906314dc4188e8aa2770a3489d4ed39da60bba8b3c2c70d693e4613a8f90a26b1a8489a47d983160624041436d8d0e06cc3ec836d042e084c82180309dbf080476f516586ea00a4052516383f606d28b0c83d0f5a0ae28afc79f105145761d88421072944361dd910ca2b7120407180fa8ad31aac2b45159808a044c3294f7f836a3dfc0db4755831e06922a8c6790aa101860308059012e1d541b35157801602c28aac5ff0c66454e2db842aa2a31834214514f83e2453608f8652a297177c31951498b82172c2175147853603c28a2c14b2151450e2d885c1047d450601f80d107ee020c0118374a27f1d9c7f4512181a2448289ec685224544ee1458030a27300bc0db507b8bfe0f2c2ee85cc9dd304847744365a0f60d9289bc6a915c944d63968eac9e971bdc7a551338c160cdc391513185160a3474744ff89fe3fd2897c64f0cae1b7a713c3b1072137f686180e31c4d09ae03d8dfc84c709ac2e0826285b3178416c512d9cfe19ec1ab8667051e00c2895c85f0f16152a41cc20d107144a609987790ec53fce0868ff2a24f1284081512595ba43fa891c5d90aa144861fb80a4a23f088c0dd511d80fa01e40c64e1f810a44722f1c5e31c3d447605c8094846708cc2e6511b831e071a88cc03907463aca3a7c74f0129445e1d98082a22b0224863511382c6431a888c17703191b2e7598789030d1afe36586bf01cd091e1e090ba847b08f42dc8246a21f01243a34e279c4e03da85dc129217544362a68598a0f741ec25a5079a0f2061a885c12b05b544261e084caa20f036c086847b1fcd44161fb844aa207036c086876701d5440606283e5012943fe0438094a1fb04540aa90dea1f71aa429190b8a1f30e741bf4ae1821e052457080f8a1ef081404150f589ea43ce22a84e4a1e304a40c650ef83ee0b4a876c085017202ba875c58d21d3176431850e781ce040a872c08105b5438e0958e44a1c3132c411c72d1045437e06d8e5687c70f8c1b2489588aa1382449c8951126020a86ec3bd0995436e0248ff8803f005c00f8082a1b3005400e80829fdb2b747f650d780ee01ec81550d5877a035422550d3883e2412868c35906e9207e41e881f0ab9433e35286a307253c9e02483551e4d433615081b8a19708142cc408f822a3fa2046c08d011e1732864c54d06e9431e20880aea18b057412680aca18705747e44747806a1d1a860c03502320ea43a350bf86aa155c1c050bd88a612c285dc03b019a020a85cc6090e513a5e2918e96a16f120407c50b581ba0a6c0764fab806e044c02283ad1f55395608c80eb1caa12d27aec1291eba3ff2859c1e1031e069a858c20503fa1542857c453097e42b633d8474a157043406d81611fcd395e0c38e5701d542a604480aca14f2db42ab8b74a14b12045cc50a3869a0d3c5fe4c0f869a0d14607509f8b8a427a844d08917a60a745b850a181762d6284fc245211e090a70bc5e90c9a385a84ec3e5018a025a84dc55714d1426614c811701d9421608680db01ed420e1a68b7097f7420c61983a318952f7e8428bfb17bd425e14e8fbca12b047408a8b789c9339240ec5093807a00ec1225091810e024a847c5390a7e3f5a846c0cb017a2d62845c4f906e9422614c829716d5421e15582d4a10b07ac0f38bcea1070eac1d38c2c8ff7063c3fd507fa0fe1d02840c0c101922cda7f6ce3f1fd941fe71f80f0a0fb00d401c8b72a0ef41dc60381e317ed41de0f781e717c9307e1d98c1ea0e72dd42408b649fd710d4029497381f225cc25a4f7781723aca79cc0c1010e0524049874f8e9e061a730c2c714a91ff629c853f0ff939665d38ba105362d9a725c5451779390632a86610a7614f425684ab08420e42627c5390a7e07fc0dc4c378e0a392a60fc53b0a7a124c1c94b978d3a0c4447481c5186d28f61fa8a29876e0dd24e9c27b040a18c24e1cbdf16fa0a6c60d49ab98360d44603494b97a615146084923838a2faa482c0d1089523ee3ca87328ffb07f40dc46d18e122b6c514467f9796307c1a88c088af330f46278481172d158613a8630893f1cac75642d98cfe1c1a15fc6871eed01562828ab480a301140288c8280a7398425a405196c62d840248047197a327c15f855f0ac2127c02886db0dba126c368405196c22d8c0238c9f009232f415f8561093e039c02884a51981014647d854100a2011c64f82d9195e2d845b18049197a)) (q (ReplayFast.packedGroup 6 0xa1437782df22ce20fc2b68535057e47da162c35706e9069670d88051f2904be23d813710ce201443487cd0f5e21ac3c583210d260a14229812f058e0bd415d82b901e629e43448a25053e12cc0898f5b1ede3ee4274836315ae0f1c16291670ada0eb40f382bf096a2c243ff87030ba206942a542c58c7e19b42688b090a021a1c32c84aa853f0b1c3498f850d7219b42b682bf161104be4338e1b10d21f343d787a906421a4c14282c50cde0be47c082bb05721adc1d681e7022612d43ff87f70ff21dbc71f8ff3053e069441c8f93025e03e209bcb01026e21a43d783210d260a1416382f505760ae40df922908aa13d45128af9042203d44f6889509ca16fc91f813e826f2c0443487af06421c24356828505be04dc27a833d0e621a4c6f184ef1022335c3b382c71fe60aea914c3210d5a1c2439882df067648ac27a84550d12407c23b83b9099604ac914523f82f209b22b0c5df0c02158291eca811c7148ae356922aa47705747ef52398bfe10a291bc4f524413e0e2ff8f8292e7044c4b94f959f2a135a8d1c5d323451c0e29a85d10e0548d61ba84768e071bbc2fb820d10011a0e3418702a46714948264e11878e3842918c3b908ed48be33685d10a9148b63068266a4570b54914c2c71b7d06960c781a4a44f397c256413789ea04da912c2c7057521be108860104ea09923e0c7c110de1efc39d844f0a0a1c4c2d284d6a4471804133522188aa0f5427241a58f3a1e4c0e48f210349487e1c684b0a43b17d42878712a43317dc90c521b8422099a11bc5b70b7e18c2117c22f046e173290cc5f5148d159e2fd8566870f161435585fb070e158a41cc5f710710f4604d83d1080d485e10a827ea42b1ecc15d52138bf61aac2bf8562a4070a0c538502581ca04222d1c5df0c6116762fd92028b37166c2ce85a3204a1bf2908c5bf04cd482e2ee920a9ed314d47b48f44a41f0e241b0520d809605f2905c03f00761022904c32b23c1274e0fe914313a5191e2f88646a40f039c0845183a3061fc2901c5d92405175e377820b078a175a610c1f903b516a62d685a9184220ea2cdc6e9107a20fc433885d0b3516ae18f8285025a16aa902c5cb04d1480e2bf86308e7f17e41e2873ea3430f248d052018b82090a714c5d91c51166e2cd86fca3ff17d428a870aa3fb15bc2ad51fb8bbe090a2aec5ef0ab947e628289e88e4b1aa48998724a3ef2af417b8b089c871aa433347258e4a390c8e746ff8bb61cac37f41378a3604da8fac2bb0f661fd28f9c5fd0e513dd610482711ee913de27b82ef23e3172c27251ef807a0aaa8f6c60b20a31aa482851eb862a0c6451c51e9863247821d2c5ef0749479e2ed8706a3cb144c57951e3a3ae29741808ac2a3c317dc7354b0b96162c3a8efc51313d547662fb91d8a04b409442b51dd8636278a22fc45f158a476e18c8a3aa3b317d452151d785ee0bcc53c5199a33229e417f8a24a3330c0418189f69d4f1804753506f8c0241ba32ec3b50951117e187830b149d117625584a90cba198422f845d009e46628eac2f723a70bd451247258d52146439251d18a4e1c928e7c5191d5147361818a0287ff148419a83fea33346642e64ea58bfa14a421f8ea4a397292c8e4c289231d471e21f83cb0809471631684049d4309d41088ea0a38710fc1e58e149f6b036c0868fb4a3830cdc85cc529217140ee7c288470d2640ea8dac6a90c1646d28dfc5270e5146d629391b4a37b0cd47b851bb8d52129a8dcc3351c2539861658e60a36f182c8dac3370e513e163498f849a97352c65281511a0d46ce0c98240a0af1bd410d9056a36314dc2f883c9100146be89d8666a03b193c80e51ad85120bba8d5c3ab0ca546a619882eca34f1a8c2b151a58ca2196437051a3878a2002661c15d198546862fc88008ad70134027856a8f37071c3cd8774a33f1dec098519d89661ada3a7c08701821d3a7dacfb501ed466e06e80eca0f3037408a9078a2e714dc8b95199843a086401845e78a6e17c440044ff8bce13fa8b9c69b107d203614591728acb180c35385648b571bbc403880d107e1f042d582e48fc30df43f08840828302640a05173842645ca8cbc5b70b9609127c5c03d007608f2343c6871f1532ae0a58caa9f2f1a4c7cb49958d5626528cac0ab0a1632b28c9c07d00ee09fa8c8c0cf0149175e2eb8800954f080413f435986b20f72540c07900ee0b6a3f9c7f315020b0c55347f3858e1fca830d06110b20bba1ffc2f10b82172c394865709cd0fc61f883ff0b99463e1998f16a31b14dc34e81c522c1462e3d58846a313080416d51878d4615928c2c3311f59207e2df84e68fe70b2c52c46478d3e14dc1be881f0c8e0adc3f9848ca3073b1c2ae4e838636144c741518184360cc4178517f86361434387517d98ae113c2828f299e52219a8bdc5df0c6945e61068285038a45de15c825522eb39a43d84f3d84263cf226fc5cf0ce21522231c46109c2138c23183db0061118623083d909bd459e3499166a10f421c1525173835606728b8c33b22df0a2478f516d8bbe085411f50df838a3b24474c56f11d141be10885df0b993f5e2f5906f1fae090a7c0c2c50d261ad240fc537103d20c637b8f80874b1bac4184365874a0d9281cc10f21bd3c9e1cd8f269caf045472b446588ca40e27f8c3b91fe11f8628587e09e0b) (ReplayFast.packedGroup 6 0x18ba00fc12b256209042dd85b30a7614fc29e864d1f8218bc31887010402035c8c481d9003e436403280310f662734959cbf90aae310a7e0c12b0cc6193436b8fc0a5630904331864d18b24a9c36b812b1f830b5416d81fd055524b649689cd038a239a7c4c6d705a9392e62c8c350a8a2f82627ce4b1791248e2e28f8884833f0436a853b0a7e08140ec86550c9a248c4d989b5256249ec1688d5d189e29ec17f8a2704ea0902958c5bb0b8a09e41334a4f8246007c7104923949e14ec29f820503b2248a527c56d0676171429d91ad2561248e5878a4f15420c4449152b194f62c3c5278b9715413f0629d82050a723f042cc52af8782080c5604b0b8a7214ec58552ad8a7214fc94652ab9c2e198c29c853f1fa94a9629c853b040a4a92954c66314c63c7c4fd52a78cc2193423a52a58776166256ccad916293ce659e8b991e722ec2951c0d50c692e965d28ba706a22e7a7e1c1f903ad090633085c50cc616cc29f853d048202647e152a18132091294fc1f5105d28c651882f5159d41461e49050a53b0fdc1ba529b8cc2193423b52998a7614f424d8392979f2f3c2a28bee959314e433182f71e3e2b2294bc0650dae11d2725ce4b17652b6656c8b028e0f16cc32681390e0d4a5603a806d0caa1984331865b0c9a3c1a114cbe1181208a459f529382ea0632948c1f9105d4a3e32a86610cc6196c32681751e0d428e8518bb906962eda946c1fb036d4a2e330864d25130ee42395287800e45aa942c3bf15814a0e2dc85c10c614a060698aa68abb3b0c739855ca4ff36ac6b6822918e1454e2d89152a4fb12fc36d4fcf889e3f3a93dc5950b2e020a93cccbf082a37b293bcdf71be6104466452758d52116c40f45a787aa169a939c06900da44d426592718d52114c40f524f8bfe013c1e58eb6909b1a3c42651f78bea47da8bac37d157d180e30186a70ad5445e2ff85b7083e18ba73ac583234d39c62ea924e894b0ecc252849b104f00b41c7481f8096013c258459b8506166a1ffc3ff0cb2199440f47b3809e445a39ec5f9050a0c2434f81c51cde209c39e87b31cea39c212bcebf22ea095a937c2df067149b60df826c91df23bc737414589f605128abc0630ca61f243ad91570701167e282859ea4d70b546df526989d63bc2933c44f0c8d1f060a58cb289cf115427345a78c1210ba172c505089e1f040d282e510ce169c38952659d1639cc2ad51af87620e4a737c69b1cdd139e1ea851d09cd2c4634486f50b860f6c8d7429f853e0be458850518a161352185c30b1b411bfe34086fe958314ec29c8598853f0a7c17b8ac0854b1a2481981d503ee0a92511c1ff036d0a7e8288a2305fe0c0c53b8b110d120a7a931cf5314ed498634482ab054e07f47ab4e6f8be239ba92fc5050d2e167a828d16f14ee17a41808b108fff0f2c3ff4eaf8bfa0ce482847fb808e1fea5cec5fd1d5d207e40f87288f03113c09684d682e304b41e481710f02201470d84d70c8a2e7292ec69106fa17c42c9525b8bf63caa7c8c5df1f2149666d185451ac9495e2b786e6a3fb217c42e8ec70f9a47f41578f208b2715bc2c952558bfe1092929c3150e1d137e0f484dea3e347c48d648fb91f60732799c68d1e65494618a88168e2317dc18c8710a49f082416b524d8e763e72925c20d234149262ef91430c69460e3c887b6891b460c24647e18d361f82923c5cf1cd92526294894887170e2c795461f8c3e17324e5c9cb0ec549162ee8ea6a487464c766522f879248ba2a7c6790a9d49062c686368a9f17f4350854ea4770ecc1c94ecb8e5e3a722a7c5d90b1a43ac77a854f0c5e3b2c36e4a7d8bbe29f287bc3bf21ed48de165866f0d6948be2fa917ca4570f547174e198bb61cac70c52298a522b7a90fc4551fb548762818ebca413141475e51f78d1a1c2a8f3c12901060ecc1de8426a3af1a6482351d188a612fc2554a87a3a22a1a8eac6330c6e176c398425983ea066412c81d4a3a33e6454450098fbe106a3fdc1e10ff51e663b987992011471e04280aca353011c759512d820e040435280e69f2b17747ca5113843646a2769c5eb042a028c1b98ed30811432634482aaa18b141c75e4f538d123d4a7f1c43f0bfe3aba7a8c44f0a06365241ccf5110721a1c1b78fe29f67036c3a34f958e6218c2409c2f710253e4e17c8b1485b313f416c49d384f6274a753c6f71d4d3e0604491129e3302f48624ebb8d2e48722aec6950ab9378e35491d092e717748e34197832e4322474c6511d752056027912c9027204c40a48398bca3d440d982450d0e0dbc04c913a902b04bc58a481385ea04bc2f48a26826f15bc09b8f208bd313f42f48e0a90230ef422547ff887e10923fbc1ff05451ea6039803d00e20b6c1514703811248ea377cf45102623a224ac6f30d52199c2588495024a039c08045ed81b63eca2a5c275067513be355921e86db0eb44b9412f825e0be6340829e825f04bc8ea4137902a48ba097c2f706421a4c0978e6b0bea17b49048e8b1d9e04dc77986e50a022c0428289b1135e29345868af9042209d422986ab071a48b421784b103a603fc7474137a46e2b8a097c12f026e0a7e27e91e6826f1a04097c2f7026e21a409791d710ce0bd457c8505089e20143e689b1135e289414f84b305f219b4584836d0d0e2b5c33283c71e323d6a17cc7cd0d26)))) (q (q (q (ReplayFast.packedGroup 6 0x1954331865b0a76193413281cb00fe04ac0938c2f177a03043a08229059b0e7c72092bc84cb1d6403d80b70e8208a406a8b55177a05448e342298a7214ec1a48c2c839707245c781cb17fe2d5406187590f6e471a0e5c1c9171e1d645aa80b9059a471a0e4c1c916662a8c5aa41c98eb2099461181cb04522ffc527839900ea1e94100812305a646240258bef008e1e5c01a85390a7e3eec5ea818f03c2072493d8c330aae30ac1d983b1185e30b408c8a410e812a8e3ac82651846072c1148bff149e0e64091918917de011c01a80b9238e051c08384c3185e04645524a4f8f4a0804091804b149e020c0a3817500762ef45aa8b331f42471a3d2c53b0a7a01ec06b80cf16aa30b45998fe10816104495a42298b7617141378267045109ce063818d177908a683e8bef03c6072c1328c230246011c3d2803515463f041148741022a4a4c5de422984de048c0258399257630cc10286d5010600f401d822904e53f061328c2317de011c01a85390a763f043a083992576432c6194fc18b8a04545de8175067246b416a4aa3824601e416d8bef04ca308c09180350b762a8c61992bb038e045408c8bbd185e05d436b8107067e125c7544aa38daa30d20e5cbef03962ffc1268b5486930ea45fd8c2f0db2432a0e5c2651846080440e829503960d2438d8c348693080489a8acc8397092419f814703962ef45d48fa120f1099618385bb0b662a8c5ff8fc106920994319434986922ef409186610c9a05dc083849708e93f0661a8bef15462ffc0f18047006a189c61992bb1f821d0483ec0bd16a93f0608c8fc1185d2a8e5518c34954b295c3a04aa38402048c5f78047006a18a49658c3305a64adc0f38c2f02321d049628a418cc614e429f864d018a2ccc7dd82aa894f03240c342659862308c32a85bb186a2fbc2e186610b8a14e429d86d50c4e432c3148c2d076a0f045ff8265185610942538c2f049611f42078a4094af078c0f38bff259230ca3dbc147031a2ef40a48ba88f6b2d54166c14702a23f445de41c7808e079c3a040fd81a603f415982af171e1e3c61140fd838e03f49648c330d6230bc09492c71d9a051c0e58b8f1f6a2dca0e5c17518464acc5aa40fd8f6e4b2452b8c3317aa063c0f282c10caa14ec29e864d20fa020455186e1258e3b3416681470f6a1dbc3ca81cb0aae30ac1c9929908f603f45c74aa38a7214ec55292a9154541f63db8bd5031e034c0e3824903ca09fc11192c7059a460c0d14a5797aa0b0432a86630c9a04a43708b7305520a6c52b47b783ca011c29c853f1f76423c5998295059a1edc61a80330c5218b46168bfb018a3aca7d0c0bb16a9071e16092c3038e0acc5c78b7317aa063c08b907d03ca011c96082c7186a4b2c39980630f2a1fa40e486291866155c6158fa1076612ec6174fa18a7614f41c9929908f63e8461752cba57618a461952bb87324aec1d092b9a53230aa3c7c1212525071e5b9811720fa07940df804717aa063c14d81c70f2e1e543c787b525720b3496092c90e6615d461952c7852a423c9638bd4a59318a461a52c186964b045ff52c785362dca962c62d18594b065aa80bf258230b2961c6630c9a0a9c84752c18c5a30d295fc11501d94af67848c2a9f7b08b47de52b38a7614fc124825303ba2fba955c0bb018e2d3a950c5c50b664a82954c56f053d43960a88b46959f2b3c853c14902962d12845c04d04d93f1e29d853f03ea076270bc66323012b3e5c2815d1691298e27d844a93f714ec29f81f903b1007e00f8acf1c2e3f1c4fd82f51246298a7e3c2ff05e6248c5054acf9f8e2a0c1798923159d3f1e18092a897132e245cc85571721007e00f8f958cc619341534efb8d3a17cc18e9178986f01fc8724b1380fe020416944ff8ce248720cfcb1309761fe471f80ed214e2df200fc19f003e01fc04092ab05a5007e0cf801f0cc214e429e864d186e422c27f82d50dae11ca27fc01f033e14e429e84ff06e92fe695f8c3896174af45df42418816397a0cfc2410b7616cc0cf8b0b0c5e1b5c3984b0b8a7214f400f819f07720dd44da803f048216ec2d984491dbe18c436b8f94833f09040cf8c591df62c2a0cfc01f0a7214f40cf83af06ea13ec587c6610c9a11ca421c843075a0eac62348439f8e31420cfc19f0a762c3a0cfd075048219843268b13256611cc39886ad136a41d4120819f003e16ec33185b3147a18cc95f820117f200fc29c853d06ea20641ef8843257928f629c853d14794afe625855717e54af65da855717914ace00f82410b76198429c85b30a7a1934959808104020dd495f8632a567090439886ad136a007c01f86610a7214f432692b306ea0f7c95e92bf87ea11ca95ec5bb0b6618cc61c881910862efa959c19f0cc62fe603f8e3a962f4acc62c419f8caa198c326801f162e0ee432d853b03fa04ac16d84bf1e12067c83a824118b22fe46218557161d2c5e0cf853903fa007c12086550cc214f432686db05b601fc564cfb906e9067e0fe92b70a7e14e40db8e17033e007c1b18ac9162e2c54895c5cf0ce244ac7a24b178cc219342748472959314fc29c81fd036e385c5648b16a5770e9c1d68c2ea5732f548598beea56f04ac36b82daa0eb14ec29f9074a56b0e4461552b1985615145eb401f803e4a9a954c30305ee4aa200fc2410b7616cc7e0801f077a) (ReplayFast.packedGroup 6 0x296a058c7b7167a1b440588b2c8ebf04347d940b1817a0edc3db803f164a02c459190c30eb61d9c3e440b1964a02240f780bd07420354021804b1dd2048478080d916421d1c08b8b2f1c8a07f45958b29049a063c058900f0f3a1d7a368c7b7167a0edc01f8b25011203843688057015e1d6c3b387c91646012c40c8b2f022e2c82368c7b7147a2ce406a803f0da2092494f8b2b0aae094c598878f164a038404486550cc2198c32d853b0c9a2c8c3a68b3b02f22234783474d899e12147ef46d18f6e00fc59280e1011202d43ad87670f922c8c0258f0101b203ac59040e181aa058c0ae8b310f1e2c8a059c377016602e405e874d0f6e18ac59640b38a7214f41dd837507be0ddc07087510eb6387c3a68a3d01aa1edc3158b2d0da202cc0a386610c9a296e0c68a57825211ca368c249049a4a4459540e18a7214f41dd837507be0ddc2dd85c301c2051c7ee86d10f6e189c59f47c99fe62c82070c37701c20214044874d0f6e2c92070c37701c214e429e83bb06ea0f7c32a853b01621d6456e80950e9a03543138e39031a01f477585988e9b14e429e83bb06ea16ec2e186d188522cdc1fe85c30b8a198c29c853f0c9a38543838a2305de0aac5bb89fb17b1038629c853d07760dd4124929101c22fcc1268c03040629041c2c5c30b66101c0668e1504fd038612492910f6e18ac07080331656093459640e1870a0354124929100862f942768be703da03848788bf489db035471c438581aa010c126862b070a38e45fe438583ca03848788c0481c30e7c8a640df8a7214f45e083b70f6e0dd459383df0066021405c80951fba1d443a6814715ea02c412480df25222ed4126862b176d037e3b387c500862f241d08b691fe62e1406f8bb9022e07c432940dfa0ea2f241d0837716160e1423d904e801f1b4400284ed178a10c42e183770b7610a452085390a7614fc29e84fb06ea020400780df15cd003e29c853d000a10c42e183770b7610a427686d1178a13ec1ba808116d213f42348a4117922f0c58e80bf008614ec29f800f15de037e0ec8b0a801f046401a839d0ce23d14895885d03d64304031800f01c2037c3e4838122e643e2520c5390a7a0eec500c4fb06e91b4627680050b860ddc2dd8431085202fc021803f0caa171433185390b6614fc29e8a41105211a427a809105de293c1ba84fd00da01ec03f808107764a5401880d913ea088c1218ecd2526051c07f81770e52007c368808501263f9486349f58cc614e429d853f036e3f544fa89fb17b643040ec8bde93eb2c845b5822d13ea285417d8a00949f13ec4144a418b86171433185390a7e193409c870705de2dec3d38e151fa614e429f81bb13f62f72276c5c306ee16ec2188429000a171433185390a7e13a42768b9f10521c1c1778b670f4e38547ea81bb174227ee14e89f594b629ac17e89f48f4f198429c853d0c9a1e9a414c5c30a7216cc29e840725160dd23f2c4970a5913b627486610a7214f432684ed07be1e9e944837489db0ddc1ce80bf086e1f8c57a90d3017e10dc3f287a70b8616ec218842909da04b42e2866305de2aba3a2c0bf0b76170c29d8e5f10a6102c215843709421f8c56787448da31b4459d47d1856624523dbc5390a7a0edc94e45799892104461e447d8af21edc23e847f17211ede61d848517291ed6209841518711e967f280928af70ecc94c4005800a2dca1a4c6550cc2012c02784ac81fb148c39840a7856e2312008c53b0a7a46ba002c005002230440f681e917fe4b0c5ea400581fa30b40088c11022e00145c780db0af603b405380db008a30b40088c11022e00d429d853d0ec61da43b78eb307322fec1ce8c2b072611ec07d82b313f62fba002c0050ed2004460881171752037414c80ec800b03f461680a701fa30b41a480111822045c01a86550c9a3acc0248c2b000a0ecc1da8c2f18661b843cbc6b1053d001601a80fd185a0d240088c11022e3acc0248c2b000a14ec29e8393253211ec72a8c2e86930e641d4839d257230ba07ec011182203f41a48bbc81fb004460881170f2e03f47e38bee8f2f2ffc008834b182115ee008829918210d261a88c350c5a2ffa132c1ef21b503be0428092802309940088ba901ba38fc0774273824e3c72132c295053a1ff45ea42299c7e023a0e5c13908ed072606e92be814f02fc5aa4011a0ea1dc401a8bef008e07245c7810d14ae08a43a08011185a03141398b32802300445f781c9171e043452b8035008e1dc41148741016e036c1328771077a0ec46178c2b216e029c5aa401197de07245c7810d14ae00d4023877104521d0405b81cb166609cc0088c2c84e7198c29c853f019603245ff8bbd04023eec0938e3a80231dc40e48229171e2fbc3cb87d104ca0ef41d883bf185e30ac6198481201e155c008838284cb2fbc0e48b8f021a295c01a80470ee208a43a080db0caa198c32d853b0c9a09946178e411e1230ac85b87b520fa2ffa132cbef03922e3c0868a57006a011c3b882290e8220a432a86630cb614ec326812b059a30cc132847b1e1230ac2ab84cb0d5a15ea132c12b1066051c3da827317fd08a65c7853b0a7a0e641148265059a30cc1d08c2b07220e4c210847b18622d540b58832859b081436c928484cb0e6432a86630cb614ec32682cd185d072e5f781c9171e043452b8047006a)) (q (ReplayFast.packedGroup 6 0x10445a14063961e001451e8843016212d4155800f023a00d403187d7087a192a25dd28701290aae83a86b08007003c08e85390556192c21b87e70ece2c1425d800316ea023c5d540038f8a436c00183810ade2672325c00f023a001451e8c3900922eb44bb8b768557001451e800f0cc614e429f864d0192031c8408c0307fa3eec5bb8bd905560a7453244b5800a27ec5874347801e04740028b0f147a14e429d853d189603241a38e5f075e214c205837508f60f7c25a4347987e01240078005161e28f462580c9023a210c5be803513e902c60028b0f147a210c00785390a7a192c1a380b10f2e312c59e80c907fa2df41ba8035075e30fc02489f58e8238fc0478bb08f2f001458783470162003c3258a3d108614e429e8797182a2cbc5b880c907fa00d41ba83af182601243a08e3f011e2e9a3cbcb0f000a0d1c32a864d0dc2003c3258a3d108627d43cb8c4716f20324500c74701ba2eba4fac0050a7214f4330864d1f720dd41d786550dc201243cb8c3a92ef03743a343478b8a14e42d9853b0a7e077c1a381f103d6079c5e98be71c9206da1a3c1df0a7614fc60d81e503b22fda058c00f018200cc32a864d0dc2192c0028b0f147a210c29d853f0162306c14f8b7d068e26ac1658c2701e220ac3b491a917ed02c60028b0f147a27d400780c10caa1934370864b108627ec609829f16e225dc05849f58caa193437089f50f2e2de24fac00f0caa1934370864b000a2c3c51e884313f61e5c4fa8c3a93f714e429e83af140127d60f8800f018200cc29c853f0092436c3a087511c7e45ac0789141000e0a545ed911f012525de06e910e905f081474240ff829603fa25ac3a9086e3bb425a47e58296434a3f1c351165d1f2606380c116591c1e83a8bde8d6301240238bf08c97047408d8c168af3077c4178bde870b032485040ff8822192a06fcc51214a30fa059cc0306a23052058cbaf17621ac45d3400f8e0e25dc0078005007e19542dd85c30b8a198c0598469147a2d6409c80b10af2037c5a3809105de01b403d807f252a2d5c2148e7f031a05d40bb80ff16a62d7439482e115b61f8a059c7c91d8200fc1c283af01be1edc05947c98cc2193452b4385870a1f240c68b4716ae2d6c3d3803f0b76170c33085c50cc60bbc0a187b701362d642148e7f01d205d40bb8b5316ba0b8426787e3881e2ab23e4c5390a7a01ec3f14707800a003c3f289770e0e0eec3148b4f10522d4429e853906ea16ec2e286630a76193423481290da63ff45a187c90b32433423d81f916960aa4133829b031a27d40ba8179168a2d1c8558b5c93eb2d345a88b5304960abc5194977801e2d22414c6d525491f960078b608fc70dd43e4c5c30b66419a3dac85308511c1e1dd85798cc214e429e864d159110e62d985bb0c5d0e1629d804d16ae2d7c5a68557134d02c627a8ec0801f001400780b1000a1b4429d840b1cbe1ed42bc86610a7214f4326838508e613ec09c8375252a01ec03f9110870b14ec2058e5f0f6a15e433085b30a7214f41dc83750b8611a4203866309ca10e407480cd025200fc29f83d1006201ac0268385031a04a40bc852721c10e162dd85c50a7214ec2958531097e48fc2cc838523a91b460028a3d0f6e050a2b8c10d0bd9151e59a8415167510e60bb87e4816314ec2058e5f177e10445e087b7147a04f2007c0050cc214e429d853d0c9a003c0588bbf1cbe0ebc1ba83df08721edc2108b27178e3f740b58b8525323ee221cc5390a7a0ebc1ba853b10a6397c2dd85c30cc219342158c1f09422e1482c83df164e387c3a8910316d102c600285390a7a02c41db87b706ea0f7c21c8b351fba051c06a8547172204840c645479c3e1d443b38ff316e910e61db87b7147a00fc059c04f0caa1984331865b0c9a11cc94c8f06816300142dd85c30cc214e429d853d0c9a02c41dd83750872397c059842a8873001405885c30b7610a429c853d07760dd42e286630a7e19345208e1510522dd4511870717ae0aac17789fa816302c42dd85c30cc2171433185390a76037c2148c3f16ea1b4409c87a707be028c38384e517560bbc2a3843915de2afc17e8a128a8f2bac50882fd156110e601a83ab017e010c2b884390a8e1f8c086811915ea2e4461d8fc9028e05943f28c3c8da3037c5ba85c30b7610a405880bf008600fc29c853d166a021452783750f4e01b404083b9187604647808bab1246036427e8fe913ea1da411187530125037e2dd85c30cc214e429d853d0c9a397c1d7842b06ea02ce60f8fb8816316ec2e186610a7214ec29e864d1872397c1d7885308560dd460f84a107be2e4c5bb90591fe62cdc3b487531c3d003e002800f01be02cc0588c4b0742170c1bb85bb0852171429d86d1184a1f247e38bf917e609b41298a448f9316ec2d986328da32ddc2e185bb0852198c29d853f0c9a1b444158bf90f9230549618bd905520a6c53447c98a7625dc069803f10320ee4330864d08e604e49478e388da3312c0218c03211a07bc36887c9188e04643af8747172603640ba8e208f93049c2e185390b6614f41dc84690f911b4662581ef0b8614e42d9853d0da20ee423481290f930dd4203875f019a4a4c5c946d1982a312c32a85390a76193462386e10d622bb49548ae88163198429c853d0c9a0edc51e80d506ea0f7c0588fdd028e) (ReplayFast.packedGroup 6 0x3b43b590b281ff1984007800106c619340e5405b97ee0acc60d400f801e02e40628b5900b6003c06180b9169d016e00780b901fd004600083630a8a2f3c4a582b3170d003e0078b3500b6307c58f80bf166e00441d88e4080b7003c59a86550b76170c330853b0a7a016c25583b307222c7c21580bd165a18b459f405b8b76170c29d853d002210ac1cb400f9646195433083771642036c02d85010962003c2428b2502c227a2007c4850a0200041aa8377028e003c2a38b1e81c300041b192a680b72c7c591805b033e2c9c05f8b37017a2cb45908057164a03842f68295053a423c594405b817e2cdc05e8b2d0c562cf40cf8b271642036c000835500ae016c1b186610c9a120c23b84e9164a03840448ff320221d8c3b487790f9604cc1b4854307d5067e0cf8384801f015c02d800e833f4aac05d80ff8c5a2d82059c00106c64ac42ab8bce812b1a6414282e4801f003c07c406386aa0dfa02fc79b01ed003e3ba87d506fd00160008363253500060078095022a00d402f8005000211a43d383df00c61edc3e4819f048203fc3c2878701662cb41328b3481ff003c002800108d2018c3db805f0f92025408a87a707be061c0a380ff1c7e02cc0758ff3068e03647108b2281ff003c04a8115000a000403187b700be1f24120819f0ada00d429c853b01fe41d483b82ab0e820e8462186d7053e15d42b98b068483018c002800108d209043d340ff801e0254002800108d2018c3db805f0f4e0f7c0c2834701fe2e921a3c05f001e1f8c596419f801e018c02f8185033e0d1c313867e868f067c007805f1355067e0078005000211a403187b7012a1e9c1ef82cd033d0bee25884ca81672b7471f84ba80c716cc2dd805f0c66000400280630db24a92031c063001e025408a803500be001400083b90b7614e42d9853b0c6a1b4c866859903be07e417d8e5f0d6202cc3b38653068e0e7460a914117b10d1e04a8bd72282304a059c063001e017c002800108d21e9c1ef87e7016610f41ce8c0106a2304a059c00f00be02ca17dc5c30b7610a400085c30b76307c2154095800a003c368805f16de16cc2dd835116e22dfc414863280bf001400084690f4e0ee401f85c30b66017c20380d70c5602545be82fb16ea0d1c0f881e716e2438c5b64347801e02540028001068e2dc408d805f1642030401985b308d21e9c2e184070c562df41ef90db0ea243fc5b34347801e017c0028001012a2c840608033077216cc23487a70b86101c3158b7d01ae0f7c01f8edf1686012c020804f1c3e2d945ba8751021e3fe204ac05f001e025406080bb163d02560078115000a00041dc85b308d21e9c2e1805f080e18ac06b803f012a1d443b380f11fe60a54847834713862e640258ede868f001400080950ea21d9c17d800f022a03c414a908f08d21e9c01a85b30b86017c203862d18862f840f590da85f7001400085b308d21e9c2e1805f080e090629d8346812b16cc002800108d21e9c2e1805f080e14ec120809505f62cd41a3c43f1cbd0bee1208095001e001400083b908d21e9c1ef80ff1c3e0bec87e8b4525322eaa17dc00116ae307c5ae4241800a00042d984690f4e170c02f84070c560f7c007819f967a03fc5d840958092003c08a80350b66001400084690f4e170c02f840701ae0f7c1dc803f0742067c3af87410e8e38fc00380f1012a0a54591908f00962ca476f9141165d067e2d98005000211a43d385c300be101c06b83b9007e07c40f581e7033e2cbc8718b2a833f001400084690f4e0f7c0078e1f1f1e088c9568b4a81ff03040478fa721fd017e00287b7001e0e1400287b7000211a43d383df001e061407f8b7716ce2d0c0a5819f0ec22bd43eb8783030e017c21b874508222dd20cfc00f0296001429d87e51f9209045ba40ff819e14fc29c8fbb000a1edc00083b9001e00fc07f8edf033e0bec1a28b830a7e14e47dd80050002033c01f83b91dbe39643db8bad0cc6193415485bb0b8614ec0929299010610a410181f517462eac5d8841121350d1606e814b1cad0bee0078115000a00041dc8b51168e2d645a58b4503d24a645ab8049073a25da0cfc00f01e60bea07fc00f022a012c027819f01fe0bee06d8e57214e439207fc005000211a43d383df001e2e445a28b83073a03fa0cfc00f070a2d645c98151207102c61ce8eb280bb0e847594001961e001452080b10002017462881e720ea2fd202ec0010162017483a85390a7e41dc7dd8bde80bb00040cf81e70162003c02e805903be14e429f907516da2cac5ef87fd036e0a5411190771fda1e140c39075068a2fac29d853f10562e8c0a58b4c833f000402e805903be02c40028b0f147a210c00785390a7e2df438387fd036e0a54111819f167a3fb43c287f9030e051c79c904f159a11ec35684b8833f003c05880010e0e14e429f8fbb069e301a000c00116f2003c84a80b1096a0aac0028b0f147a311c06488431401000e892874080032c3c0028a3d108612d400183df0c9614e429e8375010202c41558347001e047429d84fd12461e5c4fa8001135a24ec4ce89a305f615bc83a819e93eb0aac08e8ee700a61ab456690728f2f047401a89770ebe3b9c5c186ad1599192e0028a3d00c70e140074003800a2c3c51e800f070a2c3c0028a3d10860d1c25a800300c6001451e8b7716ea))) (q (q (ReplayFast.packedGroup 6 0x177c7234015860213c400a85531375005600c84f1139e0b2c039807105ba13e4278801511c200fc25d88b8807f005401e822304e206845a08d60803300fc33d875700360054038806f003201cc03a81d505a6231c2a48407125626f44df440780e613c439686a100ca34bc2ef856d05fe01cc00a801903aa227c5cb84068a930054278801b11ca1cb417f80650bbe225a289cc6b045a3592278c4fd1d9613c2279c339104513c634086688963006c4d942099ac208b4633401b8036144c10486ad05f21ea448342098a2613c42798271063208242fb801b0a9247a44358e6904aa156c258801b09e20c6427982090bee09c42a491e910d639a412a8ecb0ab706fc4e788c7138e0714493454980361a6449386950d3213cc11180150bb615243979041123d152628984b18962240a289c2ff09e7006c27985130bd222b2289c8b90bbe424c3d48215120e13e6179894e89e7006c76588b91f16177c137909309e608544a744f39d9613c42fb801b002a006401e8073064a0bcc48382a303aa249c16088c70d3245e44e344b18bb61a243d4872f0e01006e258801b06060c0444d401b802a005c46184b10aa6005c00d88b105fa250a00dc4b10036005c45f85350d12174c17e890d0b261a641958e11126d12c625885df0d121be401e803f23de0a8c3d48665252d12c617b85df2126085418088ec803713e4258801b060223c200dc8ad0cfe006a278c01511ad006e00d85cf09e1006e47a803b007a19cc00d84f310ce1cd437e84e9232e482a00dc03b007e25cc34686970d2a0a7c857801b00ea0e3c4c2850f8bf639d2258c4f909621ea433e82f7125d12c601e803f09621be401d88ad0f523e2c8cb91c500c913e63258689007a38ac17e893c89e7005401d803f23c239ac46585f512e6233a25dc5df179912c62ee85df1149005e3448c4c802b005c4cf8015007e1d5a21bc0450ebd0e1635185830db5005e00b8919007e005485784b113020e142748f45135e143c279895b09f2263c1e3844f09a21cec4369250870b00ec0a14017886e215c70689190962005c2809250802f005442b8e0d007e42bc48c84bb096201c400b81050a92144c258803f002a42bc1c24549896200fc00a88571c1a00f440b82b11a2a33e42c185451a490e1627c921f070910de48c8015007e42bc42b8e0d086e12ee258807100de006c03980751c6a0e4c25d850109f248ac1c245139302144c44344bb89621a643858ec3097617d44ba44f989f2260225dc4b10d323b3c3878ec3060e251c10d9168886f246421b84bb002910de00a88c7037e1a8c29d84b10d32215c706843724a613e6282898e886f12c434c801510ba1ebc41a8281062a0ae2203c8c711650d461e384eb22f90056203895b002a263c278829f0bda13cc4d78455096225bc48c8c45025e22b449e835110ce1cd47a2830509d247c447a4351896217d43469046802b13c42e8829f0cda12c43468535080e1bac00a801b099a0f1c27c84b3086e0d441ee896f0bea47dc712886b10d226bc30085db10021f3437882070d6617342b7853b134910de038807509e20a7c27c84cb08a612cc2e8866d09621a3435886b3109e2124423878b1d8e1cd4706854924d226bc3408437134a14ec3558919188a04bc456893d03423d2c47a443789623b0c74586e70ab614041838377037e10da358c56d0ade3e644d244f98cda12c401f847109d213e44b786b11de23f3c42b89811c1a114c23a86490da2269474591fd12311b460388017071a48cc79646b1896200fc23884e9078e1a344d7868108ea113422989810a0a134439d886d0e1e19fe18a891889f300fc23884e9078e17d4712917d135e26043408edc89e3154c4cf44078962311401d803f12e613e401e85e3135e101c4b788ad09e219a4344864b860a23d2278c4e909e2218c4c744f980e200fc03a868109f2192a334c071007e01d4325c471205611da2a9c03d007e1a142ec855289e7115401f868109e517b627a8071007e01d423885170995143e3978704896312c44d944b58456358a258c4b50bda12c428791c1110d143e038803f00ea143a2f6c4b1135219a432b84b50bda14048db88868bdb17b44d7866b007e01c425880750cd2114c265847109d2192c01e8981131e19fc77785e312b519a633484b1096a01c401f807508ea132c8da88868cd3192c2f689af096212d4038803f00ea19243348685110e46d48db84cb0a0211c4274867f9302263c4b7899f089e491a325c5ed135e12c425a803f0c9613d4238464b80e201d426591b523da0ccc17b887a89e713cc23b45ed896a221c2588071007e01d48da84cb09fa11c2258c4b1066e208a2c9c03f104115d60b2815d19e9151e64b816118ed150e33284768a7b192432b84768a1f192432b86a9099611d225dc03f215e260225ccd2d1f6233c225ac147096301c4037818d18a510de8a49168880f173c2ea88b087d719b42c9438592de143c4c04351931e14244b74347809a172c2df826c85cb0b94286851512d90b96440850911090b16170813085570ebc162426585224602120c03300863dda0e5d0190ed642d207fc163215103b605f9118801f067c00083630cc2193400780ed03962e12076c00f033e015c00083630a7214fc07f8b691692036c05f80bd17822edc7dd862b1f8e2ecc6278bb5053a) (ReplayFast.packedGroup 6 0x24642cf8a9892333a0c17b92510a0a0154525918513d5243657f8ad515363f3473b9252921721b4229898305ee206455a49038d321a5c54a48f58ad62712436c4fd09f613d4229844d0cca13a457c8b0115ae1a5c48383c712061cec436917d0e1e17dc1838a4d1e2e2ae2478c4f509fa23c427d844d0cca114c57c890709d223d443388051205241e2828b0092072c047028ad691eb1a34580850518ae1c3c2fb8307149a3c5c561812f153d23c627a845311e22bcc346866509f613d4274890323d2292c47a8f17060e0cc48ef870e920719ac43387351de22b4a47ac4f5157604bc54c48f18cd61a342298665089a13ec2748f471f9e14344f48ad11de2215c70688f1156a46048f48a4891e304bc54a48eda46211ca474c4bf053d2396043813091c3036c84c48d7817242423ccc045228e0e7c7884365823a0d9226fc0c521fd02b617790130cc60a44422405f81c60574099400983e2137a003c1e30f321d6c05680070012017a467c1791d9907ee0fd82a89197160c54348c3a26a0a7a45fd19f0eb11e9687680850f4922e604680a49167085c04c8e309163195c7ad468785121a1a3dac3cb0f6a41b2456c58d0c5d22961e3917c914335cc6b485571abd227e35086de913707f4169476b908239cc73e432b86561daa44bc0e302be04c2443c2b31f6921ee0fe8071824605d40384865a12e0a743c887690801105e34d837d0be2140c1e4844f10ca105a00ac01524f5216600a8b108fb300543ec47b3802a1eca2a7c0150a9d213e00a91e6909300547694839802a20e2422c0151f05210e00a9062906f0054830445d802a1172231c01508c520c600a91309057005489d4829802a3b7a40ac0151029208600a9020903700547a04819802a3cfa40bc01510b11ff600a915a8ff7005441847f9802a3c0a3f2c01511d11f8e00a8f048fc3005478347d7802a20623e4c0151c0d1ede00a8e8e8f53005474047a7802a3a523cdc0151cfd1e5e00a88448f0f00547224031802a00c2041c01501051dae0e2875e8cd3248c33447658b9e19b47a291fd1d191d863798e428cbf005432f8291051e08547c1475f9cde39cc75d47458a6a19d4141883c8e6f1c6c683472f822203da058c04901611c4e3748e7082e30c8c0b84707806e1fea37ec66d24b91bc634992248dcf1bb492545ed8ce217b2076c04301d91b462f887e08d63141c7584401821a100234ec0dd2131018e1cd8062807f0f5c01f468183c2446a33fc0bb22890ffe19a83fe8b4f14742d3467d8172471a334c6891e95192e28c92748c4b19bc81d45ed8dd23da22f2c69d21bd178e37491a28bc31bb48d045698cde3e5a269c0391e4d1196327846488131a6439b41ad802a0f041018a0481630324058409d8bca1a141b985e3035a11dc00a837308b23a54740809d08110b9602782e5084e134c29783d52471145e691815d1989134e2b482e50a2e26d402784f7084e14044c8895d0bfe10a426984eb1c1626c2269c5d7134e172c1e388890bc22364197883710ce201470d845309a613542f68941235a23dc14f888900d2019c025806b031a0b744a282cb195517862eb89a70d2a17bc1e3888900d2019c0258347060e1c4c0c6886910ce114c3d788050bda1354268829f0c8a251448d81492449175e355856a8ad3493c172421d88a612fc10e4515809e012c35284bf1cf513de2d885b708510b9617289b48953036c086901085cb0b944448971095214cc22d8e0912ba14544d085ed053e1a348ff88690f9a13dc25985691362161470788f68b0b17847fa456989661a348ff88690f9a21ac22d85f5009e013433585850d6e15b42b489a70a6e0b2c47b91f1057e25042eb88ae89ef116c2f6829f009e012c2568659123604bc4a0901f09ee3c7c47b89b1060a22ba2f6c04f009612fc2acc6a509591456011806d0a820dd428a84b3097e0a7c33685590b0b1a3482491fe8ab3013c026856d0ade159c4d3451588b6013c0258f370c9212b2254c8890a2a12a42ad85588953145402585ed1902052464642e58a6226d41728889132225c41e4855b0ab2161474d886910ce1f3440284a90bdb013c02581510b2734642088d1c89532644444804f009a012c64e8c810292135c31f8643089e260c2548ee109660a7c7b3891a8b0b012c0ab81531901156e0348067031915660278d55192e10446a841cb831e072a154c689055113c605d8e3f0f0a13c224bc4971ec5154e08e8186855b048c08081070946039a00bc5dd0a1e231c29d82ad1b1a416c00b82591c9a18922a8c5871b09152600a90f6800700cc00144f9829203e21a2c0bb0689002e3ae87d5015e002c1bf436986aa0e6c1b443e386aa0f8a278c159030d12ee22986a5103512c62ac8765082d101e00a86570db644bc1028f3a854f376465884111bb9087633d847283431a9433d927c80eb005432c8665103e483c018407393de278419089e280e320745668689225901be344904280cb044c07c403f843a024201ec5d90b1a154201dc01500962e0200cc01509f61a2415390230cca23a200bc5dd0bf6111c2c2862e802b006400b8015007a228401d84b080330bdc00c403d8606006200bc017002900ee2ef87a909e21cb4032401b994a09346bd401989e226ba00ac01b002a242c2fe84f1120e00ec01e830305ee226c825919711da)) (q (ReplayFast.packedGroup 6 0x20a5a4c27b04fa020a5a3c58d1ded2d1637586951e4a3b0a58bc2cf01052ba62e78a1e93032c5c4db492b8c16086c0fa826c8d1f12f426090d884b7096c12f85cc849f0594649424b9dca092c1278c9e8aeb0e744c045478a8e15d40af8163190515d6647816919d9151e65a8d1302ba34fa0aac5750a8e24ac0aa8ae8801720cc005877489f3038c27c465f8cc6197a1f5c68f07d5212627d8848965b3d7c5964a3380d628ca04ac32101292d0e37691b08b3718042cd44f9821e13e21f1c39b07c505c6285817092ef07fc4bb475583c21d523ffc5ff0ffd0ffe29083fe8fcb19943f244b18be212c2001c0c10005205637b881488b7116c28c84e0968312fc16a481390262a7a2e3c5bd0b8e10ba59ec5271d512cee35491be9673368468282b11b3d2cde2928426966b3464692855719fd017e044805e966714bc9108532965f183490291508a7b433c1ab853c8a0b14145134a0b809e00c43d3835708ed27fe505881313fd2cb681981dd05160aa2595cabb09d62b0a594cb2d165605240a78d26930b261493c9276819702fc0658ca2800f2ca40034b2d99ee356c0b58c988e8f030c0628daa886f10dc3a38d0c9497292c6c84b2b99da05546a34b299a3e364c1598dcc88530aac8688428964b00ac0ec4b238176030462e4a4b8566346a51fca4d149613ac51f42578652095a522ca451aad2c8654980ab1471269676889a4911b22340e28878879f0f3c7b04b1f821a045c6864b15962a36da202c469080917ae2f58242963b043c08d8d0c962b35e42ab8da6800f36ac6c98dcd1a3e32fc05e8111000d2c4615b82b31b7d04ce3bd8132961f0d346e94a5f92ba26c427589908a2f145c6a24a139426297a583c06d00d2132a527ca4f160e323c0a88cec961749646db4b0782960524641458b8b16020a4d6c111160d0dae3d4836b15e523c683888f113591e6e33186610f352c1e159800688c3020480541f583ea25ba122c5b30b8a091211cc45508c23c3491a4231846208e42e64b058b6e3d9235dc5b124011ae61d983948c771ae431d86ba95ff182c1334233847608ca57dc2ab08ed2bce01887a706c12bb6000823d165a301c2a28bd095d7398414f49a9935236ec68782b31b1126a64d48d09055e33f24d4c2b1056e360225cc9a90971150e32885428f3703a43cd4aad808a2ab2574c15918e92b9e229847695ab10ac569c42707a60e4a567c4151b8526963058f1a897312e44d28c8502d2338a564c14902a6055469e4ab181ba395a556c047008631e2552cca31a7205746824aa3905603a210cc5b9043208447bf4a97818a02e465f4a87806a41fa520c0c91481071e0e38d7881df31c40778cbe94d742740498085196d029686c80a494d3013404141c78756071a4d4c9a51352055c0a98c7494bf35241a68d9e94b7296c6fc83a11bd9296e1d5839d1be91d360b0874c94af1edc7174a4f9a6632640ae8cf6948b32fc0a88d1e948302ec65f4a05940a393a35fc3b70d7d0d166a48cd3068a34e235fc0d10d7d0e461dd8357055616041c84a3d825640c2519c06905b5284e1a7834b1a9928464b78e37219128160fe90c893df01344f74a01874210da4fdc5b5071e27d61ae847693df20ac018819321911afe86c912080bb012402e41038d7e040a4a3c94714f527ae88384ca93d30ecc24d89e1824a132a4e7c2b31241271e38d873093871044869901500c526fe11a9190937b3ffc1b449bb808610441ce9156936707c48d549af8f660f0479a49ad9eda00c24d5c6ab09590b2616482bb02261ada4d4cce71a5a054464449a5934a058c0a6815f18ed269625c814b029231f2003c24d000d15d62a385750292053c6404547934a15d42a349a5990a338c0b58d30933f38e40c681290dbd1d1e08b8746933b1c840bc8722931f328c2088da6930b49dc209840f197907b662e841118dd07a60f481ed1ac9144e632851286d70dac0184257838a14441be82568fdf113c3f78f508a9f1cb42a74095825a02522d6c12701aa152212bc0ab0bf23afc12b87b10b5a40224c0c4111f0240541c049778a9a44e484f497581a20edc8824575829615d24b7c19b03b10a4e7848293072525b663683e51b9514162828a1a92b71a6434a8697152d250e4a189ef15f6141c581429b92b625b44b7829b19b60f9c66f496f9ba20f9c6e5496d9ad60f9c6b7495b98be31b414d8c62929f01340fc80828a0b141450b494ba15e0aac25d494794e214145364943928647944f549438a1a47e225ac4b5044e08b463444b5896a318a039c073064e250a2a2c22d0a8a287a4a2c6a523a1250e550831f15891976352865d0db524f62dc85b1211524de34c82b8925f2b6c52f4293805a00bc14945098a12283a495cceb02a23232493ca230551247e693904f1bad2466290900690b30f6442c490d80ee0b4a485c31305061bb422780f5107a1eb47cf4903836e0aa2478c29105d521b60ea81f703f21b722cdc44504f213de27b863488cf13f4233859b162917b63388ebc8b37119c2cd859f85ee2b122cdc46709fa2c54180830314f645bc51344678b3e21b447884f508ce114c22684fb053e13a42f68a6d152a19cc34c83150b3517b634b8757121a19c42f6925f24062a622cfc90b08a623c414f890310da119c22684fb09ea13a43ab890d0ce23d1442b8e0d23d2) (ReplayFast.packedGroup 6 0x16c5c44001800207c42e286630a7216cc326870102720bbc4a080111c9e254c44e40118b8a198c00082ef0272004407086550b760b342a28fd1133a007c27d80011fa2051c07081f10096003c034804d0b76170c2e290d508162fc4467923f25022fec1118b310f4a2d4a2a2c5b303e201ac2e285390a7e090c0db8544802316cc326870101c21714331800105de00440f889410272238472792c3113b412c844890905fa2272470c0e10b7616cc36c862e83e300140f880010cc6393c09c904b12463b2c4f941f1800207c406a85c50b66193409380e1077a1b5c0418b170fae1c040fe892311c107c60f8800491c308fc4f941f1924600040708663027200440f88e4f209613f44f941f18002131c3eb40118b7616cc00886d30c6500460008139002217142d982430cc6393c326870113e500462e285b304861b5c36c8a090a8900065b88b3f01c22f843698bbb009a07c40278b4d000200e4020804b001e28bc3a08e3f009e013402586630a7214ec96182a9211223ac47e890100222e2460d88e116f907c65fb81f103ce2f9a5fbcc1b03ca2fda5ddcecb01c22cfc5b884c70992248c961866305522d244f94341981e2eec1a08bb897c32cfc3318e4f16e2423c59f8be1211223da5f0cb3f1f2a03842648b710caa193459f86dd01c20f042d987011692260649189f286c700041b185390a76392c4c04b3f96e214e429f8663181243247dd813a8a8b000429c8c59167e15145f04c0996e203840958f1c96e303845b886d721452dc66048bca964f045408d8b7095db2bb41a78245000214e45934c09869e30225e4c52d066a14aa530c4a1020d282600083630b6614fc0fe8f7e93e727cc5048a6096af01240218b56964f2ecc593854517912e3611a9044970b0a7c4d0856f134d2b06036806b158128be5178bb902222e12517c10f02362e324ffc9ff145d309e2fe87c2960b11547a789e4885b44347ff842c8d772db491c461f8c26187a0eec5d91ca106662dc819903b906e63d3847282bf1aec11e8b051cce06e20a9cc2702be054c6954c2799de05346724c258bfe173420f863496ab2d546128c9102ba33ba612c14b029231ea611c6f717a6188c2e64845804e007401282171089307e1fc89048f8718dc3e18634982f414c0804c158c6a18dc2fd859892e725cc1e5885315452f7e3248bde87e300141f84c138d1a3efc35b405d83ce01720d0c1a10b061a9422990af097e489a608c035007233621b9c3730d0a11d24e1cdab1b4e328c6d189c31a7107760ee81d4980f16e46144c058bfe454c31a4c03882a3f220eec55103b930060cc91b297ff157c7e14bfd8cca12b2537d21b06751266324864f0955124624c8490898b131426180828d330c5434c8a6f23ad162e2c4858a97f70c3c8ed4bf983ee39925fad0af1cbe12ea5f9c3351045243603c890c87e30fc423843978d720e5a456c5d911592fc60278b4e97df12bc3174beb805e0e4a1cbced5072d2f9618885f31ee92d16763926d1cdd2b2e29b8b4495732ae45654ab78d122ada5efc65708e92f7633586b2956f2c5c36f48ef8d1a1a5c55b44039ea20714477439588060e525edc69f038a0c447648e6e97b318148c34bd78cb21b7a3d0c3c90f423d421edce1704ca0cc4753907107b60f641a3803097ab00f450f44b186fa12c2539c6730ce229ca31dc2b9037e15942b6863a97a7086c90b4bd185860a0c188918c979f180413a917a90db20740bf419b833621b25dec21f051e06724d6c6651779101683485dd080902f605e89ac979b16dc2df862e978f196436e4bc58f6e2bca5d3d117247127d691d885313e91b3e3678ba697872edc696816d19c52f0605c8dfc977f1a249034bbd90360bc251bc317061a0c4c51b4091844202424efc1fd0369276e4ef82f70602276a5b9cb73129e057c6404bad85ea42422c7c5910b1e020a5d2c08701123172074d01305ce0884074803096e7058c4a7442b88562e948aa4ad38b6e16fc319442b8bfe10ac8aa858315a51b3e3678b72929f32cc69e815d1a211f0621f85ff21d228a21ddc3bb129d055e0ab814d0f81055e69e815719191b3e5d68ac919d6056c67346c58d9e1b143334bb782c2059c6784bb181ba44a48cd4baf869e36d25d6c14d029234425d5c05f1f36430a5d4c0cf046222e2158c2b10e5d2e9e6598d1102a2353a5d0d0d117412e961da842680e701cc8ee8ac4974737ec69184811be12e861558b4e8d931b2435e866692b7256c3874ae98baa2ba25ccc5b904cd2e5e346901b0d692e5633686b4972740dc514863293cb115423949df93ca0bcc4ef4b918cf63cda5c7c2f723992c5e1688b16970f46941544b838c9e195c36d4b81802a1b6a223c449088e020a5bdcf9b00bd2de630a8b789667084c01844e188aa2ccc27048bf81c622fa5bcc62116ef034445c4b758bbe0854056c6f70159204e4098ac296e7325c0b48cf496bb18545ae4b6f8bbe3a425b6c5b70b7e18d2551c5ff1d6d0dae551836a96d7396c9098e3696cf1aac92d4b2b96562aaa5b2c12b1d712d7e6908cc31a852d7631085cc96b7346c69485571a012d666f98e010aae36621e8c5dd07a21f925aacce5190e05446954b5187820ef43194b4f8bfe10ba0e7c60103a6073c78d4b4d80020e9c1cd8c3e96970b1c5454279809e109a13bc27704f2))))) (q (q (q (ReplayFast.packedGroup 6 0x431c12186890eb6088c16981b50ca607a46cf429782c602242098fc90eb21dec16242339816466c34e829d1b3e15ec6b2414b9a72037463582330ece466c34e8295053a367c4ed8d6503fa404c0a542338ea21df440542138176328a049ce1f0cfa43b404283e107d2216c04941a39fe6334a0afcd0508fe1ed20a5c295053a057c4ef8d64824734e40a58ca28217045466940f1981603441fb83b7112e168c07883d3213e3fda078cc0b01a20fdc1db88970816088c24c82330b9a3594109812305560dd46d38353034601f40858cd3053a03c43b187690f721e4484b8d7903ae15541c0839f1b5a04a40958a1283470fdc1db83750046302c06888970b46088c88a83bb0a92077c6bc8d9f031e0a5c0d187910ed245046694123981603441fb83b7112e173410982331aca12642d182230b3a38cc2c88fc31af2048c742804b1a0a21946694123981603441fb83b7112e177c21e823300d2048c09387d9068a0a8c4ed4123981608cc6b2822319a6219468281231425225e2bc85d922c90d160908aa48003177c0004203830a080c1a243e3998a32dc1f18cbe81df2a5c0778a9714d521ee14c81e5150d103e2078cad1b9610446e3440f90f6329c2078ca890f7104c56745938b26320241ad0131069212e03f8ecc90932a5c425484585223c7a41ac215014621247eb4613911e262436889988463184c11840cf819e2e32195c98b11c6275c4bd89c9065624a20c9ce37032639948d3480d85c2225a405cbad11c903de07182b701ed1fde1e08083040a1fda3fccc9f0566320a357c2bb0d5e12223f7c0e716311f9613a82110de6126439691350bfa18d420f8aff03b200bc0138c0101460f722b9c99f01a64a8a1bdc37b0ae63f123ccce21234919e607381088c0f14445214581867e384a249c6790d4a160430384930db5039608480e50f311f86352867b08a6101a125c24b1b411f0633782cb1825085e10b8b328f6b044c06d8fe68d9f301c1334005810a00120adc5ff15a90566367815902b500461be80108f4b1a24843479b84b618d23ccd04f1c9d1d862ef843c8d93464c9469189055119d629a867501f9198e2ec86628d8b1a943fc86688ccf114c8dd4663840e10e2000c0011089184600086108c3f000430f46618002308a32fc0011849124600084908cbb00045d4465b80021b1232ac001177d193e00086c884630004118464d80022dda31cc00116b917360008b6e8b8b000483545c380022de212dc00104b516ee00090e68b67000480b4233800208ca081c001020501c600080708af7000443d4579800222e2156c001055915160009244845f0004117453f80021d8229dc0012259125600084948a73000473c44c380023a9a24cc00120dd123e000907a811b0004046448d800218e2073c00101cd0fce00083f288d70004235447d800220d2220c001091d10f60008e46887300042e644078002199a1c1c3550705014e1d581e700a50e8e2dc85c10c5d0dbe1b781b6818b191406243958bb218ca1b1c3130de1093e4f7880c848b0004144906b1ea5056e367824517862b24673415982b62f0a0abc15902ae059c0ad816f1909055e0ac81571a62058c64b415986c605641278d2c82b3053c0ac8c8886c7055c6a743498ca22f5a002c3a300090d065d38426859b380c1ca42c98f8218da12cccf3174100ee27d803a833309640cc4245829e2eda121c0b90f49007e03f801e801f130c00741f18bbe197a0e5c693059106ee3008f22833f02fc4dd40fd8d3e242a070c4410f69037e0898798818b1a6c246405b8c9e101a01dc28d0fc9007e04089ae8023140c3f7400f89321972002c3e5018a44045f6843c8003001427e8011001e198432a801f000201b47fe881f0076156c2938730807719840088655001e007c000806d1ffa207c5608067009e01342dd85b309f600ec22585250c623f4496183628077016c008400f89fa004401d800100d2019c036801f099613ec00780df01fa112a06fc011007601b4000801f00d2132c27d800f158216ec2d9863301be1c6c8c4834081bf0004008801f00d201b427d84cb0e62003e23d80011582013c5a6804b001e019c036805b0896102c5e58b9b16c2310c5bf81510015016e0008ac10871007e00f801080770004027804b0caa198440f8b0708fa260a00fc0011582013c02585390a760d244c18b8501bd004627e8011003e00ec49180e1000230dc3eb401189fa171433185b30076090c0cf801100b5067e2e285b30076090c33185390a7e288c02dd0c9130100ee09c801f89fa016c01d8923003e038696181f0803f00ec00f805b89fa00ec29c853f1f76016c4918663219227ca02dc663007614e429f8fbb0376432400085c50a76088c950879b01c215ec5ab8b4d04ea202c5b2857900b62e7c5b48bb31772072c5da405ba112067c5938a87210500ee2e285390b66016c01d824300222bb201dd0a300b616ec2d98245002207f404c809f0f3603845a8803a848b17142d9823f0cc643244918ed713e507c633182a9048a27ca0ddc001255e0382059c0d7077a20a2008c6630a7214fc00881ba80b7038400085390a760f0486590a2803f080400086550cc2198c32d864d159a1f82008ca091c9d000600280e103e2013c026804b0cc614e429d80010dae1b4c7278953211223f448088eb0166) (q (ReplayFast.packedGroup 6 0x15c68280e302f23684001814700c61dd41588d9f03aa3d7c838806480c7002c23d80571a0a12046d380631b6e011c6da81791b42000c03c83b11b56032c7d590331ac901e60bc807903a90216651840b08423f240658daa80f300bc838839300cb3b4422f4063876a2ffc2af8bea8067000c3ec400b828e015c6828d3901c6002c0198dac8017015c68280471b6a05e46d08ca30006051c094807900160354032400b828e01e4001800b009e1f62005cdab0196015c6828ca3028e369c4c7839d0016334a023cca3008e36b402b8d050006018c2428da7009e0ecc3ec4063808e36b40a3806300f30ef41dc83b31385018e00187d900ae341469c8147009e369c20a80630eea20cc66940638eba1f5487690d300c631ac6d580f11b45019653480831af2098c12980a6808f34e402b8d0508fe051c071803380ca021c3b840039a7202140198003008e051c0478d05058201f403c806b0102334c4f584fb0cf612fc29e89f50b1635f2047c033010a000c03e80811816126c4f484fb0cf614f42d940859b5a0214682808f010e1e12047c0571a92051c0648552810b36b40438047010a35240718045023e077c0a387710e5e0acc6bc8ca303f207cc05d8db71aca0eb401b8740810b038c08f8147010e1dc407c82b108fe0212043ce3f1ff6334a042c1011b4101260478cd28067011c01981211a9100ce651804700ae341408880710582077c03c8081028e02240198c6b009236d40bc8da116720ac45e087710eea102c56e82410896387c2198daa8093015c6828cd30112044434e82990ec615c45d88af501b100ce02b8d0502220b040a381391b62334c14c8fb517622ce426781008007011c6d38d390182352402b8d0501c6046c3b8877b000605e46518da101122032001cda71a7203046a48057000631ac09c80851b61000e0238da70182352469c80571a0a04440018db5006601246d84033810e1d32001c033008e369c0608d491a72015c68280e302361dd43ae80030582077c0a3817919462ce405c90c321a6037c2058dab21aa36b2024cd390066011c6d380c11a92015c68280e302361dd4088810b0092077c08c8eb28237015c6828111028e0ac407c8da1090a04060bc8db48183040463580c10066011c08d8d390006369c0ef80790102051c65181631b56112c2058fc90eb6436c1018db68203328c023811b1a72369c0a380bb02c636ac07881011b45058e2538afd21a50406023811b03be051c0804121830a0b045094119873e0e6c6d684691b45000e6d380031a72015c6a4804702360f7c0ef80c900ae35240a3874f030e31ac3c18af50202368c07881191b550406024803907361b2a064c05704263522001cda70006051c02382c11a9234e46518d0501762b8468280e30092077c0d1876319a62bd421b83791f91000e69c8ca31a0a000c6d88da7008e051c0718089010a05e46d082b10ee21dec4064085994602240238d0502220212001cda70092011c0ef8147019231ac01980031a92015c6828111020236ac3a3839d0e662bd469c8119a1a6328a080c0470006352402b8d050222032463583df1b4e0fd46d18101021702e46514003819231ac1ef8da7008e077c08d80c1000636ac1fa84d31b45000e6d38049073a000c69c40c987be369c02383f907fa36ac6d1810b01923522085cda7008e015c682811101960402064c11b019204060ef84d2808f367c0808d4902c636ac0648205023204840fe8d65006e01e4040807d0f0e35e402381df028e042c7598789094d058e6cf8205023204840808d4903fa359401b8079010201f43c38d79008e077c0788da31616058c4828c1f07be0fec2a88ca3017605dc71382cd06a611ec1b383650f3e36b43a0849b021e34120bbcdb71b4e2c541aa857722be0d9a0b1cd9f023203c40808d49028e102c0fe82051616368c0908d65006e01e4040807d0f0e35e40238db703be084c69c8ca31f921d6c3e287d30ca642fc2be810f023a369c3568d0513d236b2078c9750bfe03c2090cdb707560e9c1d08dab1b46369c4ba8357059104666cf81011a9231ac06081fd1aca00dc03c808100fa1e1c6bc8047040a36dc0ef8147023236b409083a71b4611a409e4121828e077c6cf8079010201f43c38d79008e07f46b280370202352463580c10d96042c6a44119823a0eb436541019a72015c68281fd1aca01e4040807d0f0e35e40a38cd310ca0a742898fb5080204e415b87631b6236843bc81791b6a328c267805e81b3140c87640858e9a36d2038c0571a0a036c66940579a72048402b81750f1e01ec8138dab01b2334c605911d00e2367c08b8ca3019a31ac04280b7006a03740808fe1049204643a884df2202235c1ef8da30446144c84c89771c7e36dc60b81c68233334c605805702ea44740388d9f022e44fa080ccd31816015c0ba911d00e2367c08b875b0ece08ca06ccca30816104c4c78db5224e128441340579946334c090804b1b4203640a381771a7236d406e808903160b84098877d0efe1d9c3ae869d1b3e015c20984151b56369c2d683b10f0e3a64941826305da117a02bc0891f9202d402b8253233635e414a90ee81b3328c6d0805119a600d40908c0b020244740c690271f6e34e401580d9016e03346d5808902c631ac14b8db5092e29842518dad1b4e263c07381190752) (ReplayFast.packedGroup 6 0x27b401a82f713c500d601a916f13b20be418189ec806b00d475a89ec806b0c044ee40338cf6131c4768471170620bc8974013a41a2222005c01305ee00cc005916f1281002e00983030066002c639804f197a012c641806900ce01ac03680a511460f7c8d684a917a632dc35f8c068027004c64c800b18e6012c641803302721a0c0278cbd00d2019c035806d006a088c05283df095232dc35f803712a246b45e98c06806f0bd401ac0131932002c639804b190600cc14a84010ed21f2c3b187b902721a0c0278cbd009a327c011806d10ca22ec64d81b301460dd465b83e3006e11c2019cc73008a32bc0268c9f0096320c034803310ca226c64d4033801631cc0228caf00d2019c010806b00da088c4ef80a519361c1414e83031211002e62e8045195e013464f804b190601a463980351936002c44d804b1906013464f8c73006a326c010802300d601b45b1829508021da43a98033036e0dd411183df012e2a5c06183ed00061864117403398e6012c641829508021da4407804d193e00d464d804f197a15042a68ccb03ce155c1d085768017012c641804d193e317401a8c9b002632640278cbd004201ac65b839b06aa00cc14a8689080200e43b4822304561f2c0db80030a820d9c1f2800b1c5100ce0258c83009a327c01a8c9b0066254a01cc04f197a32dc1cd804b1906043462e804508021d8c3b4876d0f721d4c3e587e901de00dc6608481085a12dc1c1813706d100de0278cbd06aa0e6c0258c83021a036c0228caf009a327c034901107be4354205837f217e00e46654035845a2192019ccb70096320c08680db009e32f42a089bd01d5004e0278cbd009a327c010806b0066004c64d81b512a6088c2a0803718ba2c8c6398035196e0d5402481e703c60184665800307ca002a024c04f197a32dc1cd804b201a320a01ac04d193e153466581e7006900de0198013193601ac01081b5046a0d3c0014035809e32f40258c830a9a280466540138096320c087804f197a013464f806900d600dc0f08035196e012463988650026088c3b486bf016232fa024c04d193e012c0248c82806b013464f804b190600d4024cc5d045a2194639403598e6013464f804b1906013c65e806900ce01ac0368865044602941ef84a88067013c65e804d193e012c641806900ce01ac0368c7300662c8c0638a410006012464d886504461afc01a80a48093013c65e804b190601a400e806b046a26fc35f803587be12a465b4033852a012c6418c7308021da43e587531c7e00d40878185008a32bc0278cbd009a327c010802300a20174665804919360a8402b874103c6000c02c8cb70066013464f81e30006008403581b71f76088c62e862b01dd01662a6909f1f76051202bc04f197a01a40358b6307360e7c65b8cc10a9a3fc42354049852a012c6418c7308021da43c88035021e013c65e804d193e01a4035805103c2063c7de81a701623acc62e8541197e0e6c88a8cb6808f0d2c0014045809a012c3fc891a808705e42ad403988f6120466086d921b900ce2a0836880270a74200400b8c5632fa001c00b1a92015c5528d390016352402b8d05002636b4089807119a603ac3b1877915ea00e42408da708f600cc6da8003010a14b4266805f194500e6669800b1a92004c6d680570f6a3412019ccd3002636b40058d4900ae057a009c00b1a9204a40019027002636c40058d49027231ac69c8cd30066367c34e87690ea61d8c3bc80710e8e202a019c00b1a92004c6d8813900ae34140018cd3021a38e405b84fd0295004e0058d490252000c00990271b55004e00188890016352409480571a0a004c6cf8033019a334c14c888713ba35e415187f71c9e38dc0f98e630cb21ecc2b14033886213a40018c6b07ce279c30e87050bd627b44ec830505fa27747a989e2802713a40058d490006050c0668e38801734e410981231562334a001cca31a7200cc04480031a92051c669811501ba002c68280390ec613c43bc8db5026205ec185400b99a603740018d49011202ec0a380450eb61df40578131001608a43b8400b806608342fc800301e605f418380dd1a92045401a80890176010c0a384f900161a7c14282f303921da4009834d22ed004e23d840b0382070c759801307320de41a9838f1b4d01163b38039800601246a440338006352433f875b0ece0122005c10f1f95000e0a380571a0a011c6da81791b4200cc6bc82b700061d6c3b9908519a5000e0a380571a0a011c6da8d3902f2368400580331af200e46d681291946094c131847b0112000c854867d016a02dc0658c6b0f6636ac6d383bd21ba0df485d88c711b900e615b8ca304a611ec089848101ee369c3bb87750f3a1d748548059019607346d5855522b900ce0238db502f200cc0e7804d00061f6401982490016015c68280471b6a34e46518179008a000c0a3839900c636b42408da707620ed41d78dab1b6e368c065803921521d6c8a791591b3e07ac5fc8d65043209a2031c0471b6a05e40018033134a002c23d8d391946022402b8d0501c6051c1de83b31b56369c59790d30a561d642668132806701340238db502f236846518d390006018c6d6806503ae155401983bd07720ecc03c4065808e36d40bc9071008e36d40bc8da1000601940ed40799b4e36ac6d183550ae9018e0238db51a72))) (q (q (ReplayFast.packedGroup 6 0x18bc75c8601057e2a9a003c0570026002c0278007001a03be51980a8801b015c00982c1001a237c5e788b705fa0c14931894c801b004c0278985001602ac4478179069a354a003c5d9060e3a6c43487cd10d63b1c02b80130016019c035866b000e03ec006824901de09fc2b68003049a499207dc5f5172e15b4077400d80263c4c18386950bb240fc2a0800b009603bc2b6876b1f8a2f749328411023e347c91b82b301fe35b48668de9001a1f1c1b4400d8ede1e5400680fa81ff42cc3c6868081df019c027804d00d618dc4af8bcd04b609fa003c3071d3621a43e6886b00ae004c0058069009e01ac003856d057e0b7407780a99b9a10446e4400780262f3c1bd866b0d2a14dc76385f50016012c35a8fc517ba49941608f13023e104468f82b3118a48dc111801300160134020804b015602a412880070e0e178c6b68849046a31c202bc013009e015c06dc98501b5015e384810b009e143c183801300d2019c035806d00ae0d0491c858d0786172c1ea8e9d0a2a03fc08788670e6a26c452f8e771e8a264a087cec30e1e1a5c4c340ff92ce258c4ac896115a219c42e7844f15960e9414082e305de24c202bc01300ae022e74e89b080af1c2407f81768027015c280810f0df2022c3988013060e057c07f8163022a26d40bb804f24722cdc1e1899102fa4934268417d8c86113c3878e7715a1058e07f924f02ed03fe704804f0a1e140428a84f508aa0b947ed80fe82bf013c28786f90a0213a40af82e50a3e146c70480ffa1e60f0c2db83070dd226d44d3895d130625c429b85ef1d86174c3b5837d0ebe21ac43382d70ada1f7c569841b04a223641ed827501bf250417e88ae8027043c37c808b0e62015c00980df02be03fc4da415f94be042e28a810a81ff01a4033818d009e143c37485010a3e146c70489a712ba260c4b885370bde3b0c2e983c506fa21ac43382d70aba1f7c103841b0236094446c40df80ae043c04586f90e62057c02b810f01161be4398801302fa01a4033818d0a02147c28d80ff02c60bdc4998e1301bd058e027850f054e0c3c18c816310ae38347618e7d130d058e0268f450606058c451886f119103fe02b806900ce043c0458013031a146c28f84cd0df21cc40be804f0a1e013402589cd131a25f41be82a71b1e345c65c8deb1a82094c05f8b7b01fd05f627a815f809e143c280815f02ef14542954163804201ac7b88e13036a2f520afc04f249e48e42e582ed134e26d476182f7127239dc498401382be004a045c057011601a40338521031a013c2d3871b00961cb451984b902ed052e17b894081171cb414f8057021e052c0b185270e3628cc3018501009a012c335891b13520b1c0be8f711c26069c06f808b0622064446a81a311a5069e301804d231e24ac13141a38dd23af4227864712c623741a3854483230a041419181118105f648d817d050a25020bec66b0dd2013402582c7135205f40c7c2f7126505f60458309157e24e4933893482c71c6c519816302ef223c440804d009621e416389a901160c24188887d037621da0b1c06900ce06340afc04b0971052e08780570a02148c9278137930604ce14f895d1dde2642091c88f10fe3bbc4424121933624e419288d482370134300826c8233013c025865917f9045628a852e8227155c45a410f85f226c2085d24f1c1214aa080d24f10fd03e6027804d12fa27343028f7a81df0b2c16388ea8117013c6dc84111949015e027842712e2022c02b804f009626443258983123200d4288859301cf03d448d40578116013c02580570a0603bc4c1405780ae022c4d892711306039c4ae8eef01ef1cb414f40ef8d5242f2073c603134e013c025859307920df465d80e720be202476388410ada03bc5f189a081df180c4d388410a821cb45c240e78c06269c0ae803520ca0cd419b891b12821cf446c408b80ae013c02580db01ce1bb41e489b101de140c2278593136a17d47128e7d0d2e257443588671d8e201482f80e30e62143c81a89a7134214dc1be8e6f0b9e19c416b883d19760bdc181830104a20644045820f056a0a1a077c98300ae03ba078c50f139103be28a873081cf401c4c840df860622a202bc05701b6037c47b40578bd213f4010802300da161402b85431fa9037e48d829500d2013c03582c305a6103a06dc04f084e25c206cc04b0972293c0aa872d138d032e0bd82ac8193146478686a90dea12fc33d847d128a12ec0738799072213d45c840c7884e114c27781251f321aac302856b07823a240fc84450105030e05c83371db502d605a80871d4a14a489a80b9015e182439087272002195c1838fdb053e030c17b8abf1476478c4a08b2b10721bbc55e40c3949a0b1c4d891e315862c3441c82850bca2c22060c57f0ac902e605a80b9144a02e405a808705ea2b0a05cc303010e02de17b8a02816b1cac294849f0c92176c38040af9c3202bc54f40b1860627f2057c087014f0bdc54540979e420b04727408f8d1220ac2034087a0aa1964042c33505d501e6230910a80e33fbc3274065824e0b4a031d18b1f45018619e8ed880bf13ec8e1405d8d72401436d40598bb22d1a02bcf3105b20dd201fc08d007d0146066818c80931494198826520e223c41c48a56808b1fbc24e8f62806b0be401a403989ea279201bc45511da11dc86890f2806b) (ReplayFast.packedGroup 6 0x48a428b80348013013c0258ba2800f013c026804b1bea21542408b5a800b004c0278005003a008c020809307be001c89b88231d32002400683472472063a006c501001a147429480a50246220a052c04b0a8d003648988d1063a24ca004cae50cb201ac411860300da17f43e18f4d0011001e02780a50bfe48e427b8347000e019c0358e1304fd001e02780a524720d1c1ea8121000e255446485f7065e21f459b83511269001e02780a524720d1c13c850100d2019c035806d001a0c3c003889313aa2cdc777898c814b25f418c88d1068e24f40544093808200740028093014a25f44ab85dd063223441a380a989860c3c49940a5809e493c91c8969068e0c644664093808200140098e990126013c92792390a5224441a3887f06522332049c01d12e1001e027897d24720d1c47383d51336493c4b485d30b960f0c13c85010bfe1ba428788ad01f2001c4e085f30ce214544c6869b089e38744048807100220fc106828105e22552020c0050026377c00e8cd7009e376c1ce800b017e01043f3843a8083012c8818d128047007400280131d3a013c4bd9239068e008c4bd804f24720d1c4718929009a362c0258d1300d2013c0358b11038a03c416d402391c60c44494401d800a004c020804f00160074049806900d6008c41182db01520abc48d40238126002c027801d04a62614205852b00460d1c87a4041a26e024c005804f003a094c0118347127a130c4da830f1281008e4738315118900766ef84111bb50036193832311cd0026033806b17a6046c13f40078a6a14dc4db400580260014027850101b50016009800d003a001474e897a800b00740098005001203ea002c0130126001c00e80d90c0600145e78ecb0043272447181c5125100160278013130a001c00e80d90bfa01a4033806b000a19dc2ee863504fe233c19b8041112100160098007003a03642fe88ad00d2019c036806b014a008c1ba8021036e004c003801d01b200140778e9d117503be027898500d2019c035927f04fe233c19b80411d3a2242002c00b009e10440f680051bcd03660098e9d13ad00760068007002601a4033806b00da036400e897d01fe224a00ec0d9003a0034009897101de04049378bcf05ea21d2080c06900ce03fa077c0ef06662f3c18188a281df024c027850f001601a403380ef10ee03fe0c6804081df02ac44640d9809e0074287800d0026036419a8337031e024c17b8abf121e071446440d9803a0034003801312fa03645e78331117a0bd44aa40d98026024c027850f1259024e005804f009a36442088d92803b001c4da800d0026007448c864b00d601b43018c27012625ac06c8978812701a402789850a423b34049401d80d6004c0368603184e0034034801d105a3b344b88093806a01060278d530016012c52281510822346a00ec013001a024c00e897900820366440891300d2012c03582c701ea0b6c6864041866a063a00ec013001a024c00e8b9d00820cd40a540418ada180c020861313890106301856d008221e448b86d1124101060058069009e01ac16d80408127002c034804f00d626244b582db122a010616380a8803b01ac0368603184e17f437986e90016019c027804d003a008c02583dd008226244b58ad112fe261c33583c50ba613ac934885f10ae179c401820709aa187c21c8b5b0bbe057413f833711050106020895c80af03d44884041803a008c1ee89910bfa180c3798eef1d7a38744bc89c50c7a19c440485f10bc6198c4dc400d800e004c02782790bfe493c91c84f707aa022c00680410a4604da020d24f00d2019c025806b00da27544b4899b1dde233c4c68525149e224a006c013000e022c027923907aa0d04927858d001a25a44cd89c10a2a19c475e898c801b013c00983410b1a022c91c83d50bfe13dc13c8523245200340808883110a17b4445400d80d2233c37c80d8800f004c02b80071d3a26c4183924f009e0d042b6923907aa3a742ff84f70e1200347d2868d0cd621a443387cd0e6a1acc35a84b30082256452f8fcf1efa2b4445381191e3e152a020c2c11cee0b2c17b88f31ea624e2006c99912ca39dc761870f0d1623d2003c0131d3a001a004c0131d39001e02b801300160c1c026804b12e23a6c435886910ce1f3400380ef001a002402084111a3e364c15989288083013c026804b149624a2004c68d0f1617d4375801300160c1c027804d009601ac0368093001215b42cc8bdd0bf6175c07f8411075231046c88a4b03ca247443885cf008103fe027804d009637b468f8d9309021f42004c5f50dd6013c026804b14b6159c4d189b70a6a173c00480411a3e273c6c940418016013c0268041009602fc208840d1a36364452582d70222094447d40939d8e1bac009800b009e0134020804b00d601b42aa837b1e2616645ad8111021621cc07f810f1bda02fc20689b30e861d443ad8793022a004c005804f1bda02fc0268d910c6e14dc0108223179e1d5446d88a101563eec0498c6e822b013c026802100d62ba40db8a1f0bce0894450410f8822155c6c940ff81fe3f12085c56f24ae03fe2088df8801b004c02b80ef001a2742003c0570026001c07dc9d101f603be02780ef001503ee1638928800f004c81f8057000e271433580fb058e248207dc5d90bea002c0348067009e2e5c054856d0c6e)) (q (ReplayFast.packedGroup 6 0x1be430583df0cd62ad48da87250d523a5c78587230a020c1c595893f12762a2c55d8b4b006a2abc7788693078e39b4229885f10ba215c32287df0f5e1f3440182b90396459c7c2905103ce0eb47f5806d9f0a0d8c25980f302ba12b41bb8418808b011456184f50dfd011622a84f512321bcc03680c90d12407c4768045006a0a7c54581990a322ad426580f502562a2c5a583130e6e34320ccc4f508aa1a24476901f09c6029411c80f9051606bc35480790551032637c91e280db1be48f184e7155e246401a80c9156a1a8433d845509ea1bcc32a8a8b11da03d44fd872d0a1e45d468d40298c0a0e2a012c029004a02640364191965a38dc108823f03ea1e920c7c2150159013e3448289009e46b20bec8230bbe0ce42b085970b061f920bbcc07026e4a0a0b4cf4324d5040e2fd858703a23dca063c38d018d023e0928102800b00140474033800a00ca024c0050091058e002883482bf001410b4151800a1b120a5c00516e902ce00280b2828b001455b4137800a16b2099c005037104be00284c4824700145e240e9800a03a2090c0051359047e002858e823700141b54119800a2e0208ac005162d044e00284468223001413b410f800a0f42085c005169104060028af2815b0014056405b800a016a07fc00503e10276002809c8033001400c40fb800a06b200ac005002903e6002885881e300143ec40ef800a210a073c0050f91037e002854e81b7001442740d9800a20da054c00510710296002846281270014418408b800a20a2041c005048d01b6002882080d7001440d4069800a2062033c005102d015e00287fc8077001401d404f800a1f8a026c0050fad012e00287b6808700143d44041800a1e9a018c0050f2d008e0028030804300140414013800a004c010871b0e2e19a440d82e880430a243798021091a17f40108e930de6004c3968f530cd22a0471c8145000a01e440d83f307e1008627d80130d521cb44588461256e3d4a009c2890de6008400986a90919008600282890d12008435487fa80433ea42fe88ff0bba18c431a83bf0892008c1448689066a008471e80411ea60dcc865404180f2393a010c0050bfa23fc2ee86310c6a0efc22480230cae3ab43fe80208047001414486890de61a8489a88230cd22adc22087fd1791004e0028289231e1a242ee8f71066a008c3509135002e19a41e78b2d0ffa004a011c289231e45bc8c991891c9d008629683cf15461514379848f043e06647f183b50bfa14e447f80210e3e3ea2010c2890d121bcc78480c10d91004e37986a1226a1cb4463852d11f23c24551400b82d233aa004c5fd0871001e27d8f5a800b0be44d880130012008c0028007060e046c5fd400580460024002800b0c3216fc2de80070e120014027804d0c2217ec30086150676376c6c58de50496155c46e400b8046008477c82750015008600480071282236410682f70041008e0038009040e17040058211029600865fd804f009a25444718929025e0a1438689d110d621a473487af001a3dec010400d8bee09541a5893680170024005895105ea22ea005c0df001346b42e590f5235a086c035806717a60a2478f8007000a013c00591490a02003445d88e304e21c44001886b125200247348be5139100361448f1f060622ba005c2891e3e001c00586e506061424455400b800e019c0028f71235a086c0358bd305123c7c16f82950e1201347a48147001a010c00587310012189c28a832b009601040118d35049a0c0c44c4041809e01346d28d77008236ca025c04f009a327465d8cc700830c0c0894023809e0134025802319fe2cd412688dc8047022407181310efa1dfc3b3875d08023c64667400b809a012c0058d47000636646938089117e3c62006c70900d2012c035817f0a561454398800c80372ebc6ad400d85b6284a003c00713690026027804d0c4e159a003c009000e052c00d4009800e01a403580090e5a003200dc72b136100260048603000a01a4027804d009601ac316872b0e5a0b4c00989c91252242401088e313a21fcc1418d7519f635fc188866f17d2463400d844d09061c6c38c881f1315004e18088f6801b0b6c7a940098666069a003c00500ce01b44da800914c6003430180051d2e01a4035806d1d3a004c26585991306269c5c28006802710fc02785a71d2e2b7c2808983136226444ae85ed134100360028e97001201a400690dd08d21d5a006c04f0b4e001421f8e9d1d2e004c0068501130604cc4d8400d800a013c21f85d91d3a003430180130c56000c34286090de63ab48a48657004608fc3268c65115d008e8668474801b004c30180b5087e013c2d38e9700d2019c025800d0a02063400ecb290069004e3508ef4801b180c027804d009600345ad89b100262b4402b887e8027260c09180f5122e3bbc492400d932e258c4e489871dde2712004c08b00d2019c0258009105a00d40c68a4e8013180c4d380050862013c0258983001225c41be8d1b001a12cc9398417132214840738034801b013c4c18603134e00244b8837d0096346c0268d9100ce0014036844b0bba17f434d86f3001610c46f7847f001a15b431584b100060f0c1e4824d0c22264446c821120ae037a006c603134e001c3018be3170a1a844124009800a013c2d389910012493c62d4009930601a4025800921ba) (ReplayFast.packedGroup 6 0x99617c8a2c84c70be4580425d85f22a7a12dc2f914f1095e17c8b0c84ab0be4554425385f22be2128c2f91635093617c8ad684970be4571424785f22932122c2f915dd090e17c8a4684830be452c423b85f22a0a11cc2f913f108d617c8a7e84670be450e422f85f22862116c2f9142908a617c8a24844b0be4515421985f22b1a0cec89b21de067210bc291004500e636686d70071080e0bc8e3883f70be48e941ef8d1213d4582813e834f0be450340eb8fbe3de2070c5dd0bfe23fc07081a681bb03744e580ea83c7072455541dd861a28dc18980451509075632c86c71c9d049609285b280cf039c78f84db00cd03de37680f683a318043cd40118d3600420e6c46708e107260228a3a83570a2c0d587a481ef0a1418f844f0b5203dc22785aa80172dcc0e4800b1919059633786ed089e2f420a9c1531a9505860b0816518fd06de7c288510d6102b6300863322960774056412b82561b64884403f8c1a00fa0d0d1350a4e06820cac60f0c3610e2089c46708e9033e1448057019e301c177403185123a7c34486f705d60bbc80980d90b9600c438f8406819f0a2486482ef0436033c09d405780ae0a2493091ad042a17042dc8057027e1bdc7a98a8102760fe42bc40e98512498206bc2890d121bdc034840681a31cb444f405780ae0b447a9405780ae0b3c7a9405785121bdc3f080d10d12015c06b862d004204641db8bde80af0a248648057022606540108015076e110c3ab80e9250646b20cac0d5039903a637b80d901d245bc0db40e9805e009c0ca83dd0c71015e14486890dee074401083b708861d5c0e38057080e1a84299918505de45bc13f821f01d2240a0e8c44501ae071c02b80e91ea5071e2958bc9104503a614486f70cb6171407440d18512393c05980d10db21b5c074d28305dd03461de82891c9e04ac86481fd0042034405986890dee435c26581d50922080c8d685cb038e03a47b841c783a20d820d7c20103f505be0f781e31b3505b6085917a82d7114c29f416794a602ac5784117838e05b40b7816718e902f6645816b19d102b62d88b988107080c10a8e13202645bc17780d90522085c0a3833502ea0cc410c80a30bd2026409c916d047607fc8198083035e1cc405690d5155a12fc49780bd022e084e6d7834b1ba1045e51f821319a236a46508d9d1aee045c05f83ab10f5084e1a582131b0506be09486650cb219440d78a0b11da0bea10cc203042a0bbc09c8ea2842f085417782030272085c0948ea2842f014410141ff824e226a041c1ff0105084e126834b1959083e3518e3680e307fc37b866900e102f66ea8db31a4a365c05e8cc6840708548fd40098de6002205ac9490d4e02d201ec03d00a60654117916283f30b7475c81fd047d07d632187a2821f17e4087403189b200c2007c00f022906be3288bc683371a240d7407b8ca2066a019c07b006507ce37b8244839f0b7c55c40cd8892033203ac28d00e9047e342811e829f053c0e741f18cda2132014c02f0051064e0f9819283db0f34816406d8dee01b200fc07b003d07ae8b78162818f031c826411b8082046a066c0cd0809043e37687a080eb13ec087404b809601d20f4c6f70a75079626384c90041047e1b8811f1c51070e1a486510cb203ec36e41a18a461bcc39681c3034107860a78ab083bf2a6455d83211605076e89e8a2883af04ac08a84ca83ab127424641d1805e0dba0e7c0bb18050736068813a8397034401041c9929e071e0e3816502c231f20e3cc8902d6339a0e1c67b055a3b8a0e0c31b06262a820ddc1b10041031612b80f50a220df406241b9840220720d9c6090a7106b612e9186834f10fc2ff85dd17de23fa07bc5070f01032e33c8f63200501b622c8291080d014e2c68394808b0114065872b1585011637981a7156a46d4354803500a62a2c036866b08a6011455d926910ba1ebc3e68f8509660c042558a5d01e61234140836280db230c029c1a7156a46d401a86a90df2032c1ef85010a4614645578abb165603dc2e9866b1de239b442e86430f9a014c5a586b680a719ac77888571006414442e87cd0f5e217c3ef85d31cda19143218ab508a624ec49f8a8b078a0b1c189916700da0ae40e5843500a5069e0d6829f008a2aec0d38eef0a06030c55741ad8e5a032a0ccc35907ba0d7c237411188e6119423840cb83321a84899803501963a5c55a860b03323c3c065851d1576066433d81ad01963a5c0cc860b0d421c8c18381b903761324263811103661b7494190ef15fd06ee22786ed070a227c55f82c10d362a2c07a8a5d05060aec3d68745157906e60658e9703321a8430581bb0db6227c2ca82d1037106ee0658e9703321a8430584c9098e06e608881b30c6e1b740dac445022906ce00a84450b36394c36741af828a01fc08c41ad81be0662065c045033206b455f860b0d421c8c8998f0f0de60f7c296849308a619ec77184bf019626ac15590ae835b182c0cc8f0f0d421c8c89986f30aaa06bc0d6852d08a63b8c25f80cb095a397c85741ad835a182c8e78ab4835f19ec0cc41ad83321a84899867b08f6155435086f30cf20174557837d1a3600d407a8a8a8333066474e8ac283331be40228abb053e06b45618aaf0cd648740cc41ad853e2b0c55d80c30332069e33590c5006906660cc81a385f22b0a0ccc29f0ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x3894022846709d203245c780a9006e006c2808aaf12962af414f80c7157e1d94545401b88f62e3c2ef80eb05ee13ec5558e25019202a40228e7724a23b0c3888abf14760e1c1088f9104ea040c465809f027209e460a801b089614940304037971e177c17b805f09f62aac07580c90152011402a8e771d861c4455f8a3b04ea00dc6c6800311de0d0c3874037806e09e202fc0eb01922e3c054804505ee06ac02a80a300be09e401b91c31d4214ac5fd91711bc100de5558e7724a22a3401b8a8880bf028c17b80eb035601540648045171e02a43448c551bfe14ac02f80011556059473b847711da1c4486882cc81470bdc5c782af0146050a0d5c2f7019201145c780eb0d12114c7ac821d11da12cc26082790216000c1a1834b03661bec0d541b39ba6274c88541ab853e0abc60991c31d424762075c0450b3d025e5878d58803f1a8c2c4801f0db5011618182f71406025c01a81ab0d5217f437980c905ee02a42468161157a2a2c0ee828105162aac0f181a10ce2011414f8eaf06722d2c55d90fb0e5217941e39269155e140455f885f0bf202ac0758b668357025c06482f702c22aac02284f3053e00d455a866b218a07bc55d416588ae11641278040812f0bdc04b8aab0606280c0b0c0a309f6050a04bc2f702c2059417b81c9019213ac04b8689053e1cb49148385105a2a2c5578abf08062ad204bc3df01921a2418182f7140602a404b8ab50a4e06ca04bc2f701920c0c50180a9157a14d4335926910ba1f3442b86ad0d121ba42278691243a1d2455782811166025c0d580411c7a2afa0d9c66705563b720b2c2f7096605840b2866b24d221743e68f851515059617b8161053e1cb491480df105a2abc55e84ff1569058648c8aba829b1b5c54040bd96be058405e40ef83620792072c63d1ed503160088f8c814b029459d83032372285a052cb3b04a501ce01a8073010b0a541584073a3720bfc1144063980e12bc1d140118cb2004404280348023018c35080a50cb201cc7a680c50e2e03bc0088f5315d63c5c0e985071b7a0c4c18b8a3880231a8406287150cb201cc7a680110966195c16a8a8123920ba40038f6f00ae1e9455385b912ee18ca062c65900e63d340a386a1018a03947b882d481cb3d4c5758d4d1b7e053469d40c5a23a3d5c058cf53053101ce0a3801109661a8405286a70d52195c324871900e644747db84751eae214c7a98aeb1c5901ce38f87190d5219640a38f1f1652039414c406384ba1a9c12b86a1053e029432c8063006a0ffc8de8263231e0592031c6a1053e09741638063014a1aa40a380f5062601cc38b80ef04c6141c6de904f1a2101ce6df904f1a25018e12e86a704ae0294354871f0e320ccc19a8035048e03d4062891f0496141c058401180c60044350829f014a1a2c039825d01ea0b1c18986b1036e1fd4320921480e7029400885070d420a7c353868b0cd63bbc0db8a9d152201cc5ee81f10ada077a039c0a50d420a7c00885071dde19ac0db8a910d4e2a74227868b108e1fac181848713fa0df40d98a9280c71a9c32c806304ae0c0c78f8a2080c701cc03180b189ce098a031c0110d420a7c052868b0cd602c407a82c70626018c7c288470f560af40e284e7239629c2058c4e7153101ce29b80110d420a7c052868b0162097454c8a930cd614441be86fd0be22a6c7978a91078a01cc5908a3908361f743ed87cd0e261adc4fe868715d502c613f8237016109fe052801101ea1a2c1258511018a0df4123848b0c160ccc10d8b450fe108de00883130d420a7c16380a501ea1a2c33586b7108e1eac3f582bd0de2071432284892392181a058c68b014a1a8414f801100c6196412d83031e3e27da031c0631c1d0046353803507fe46e4058801104c6074e1818a1a8163095c1818a208023029422786ed0d420a7c01a8087237202c48de85370022189453340118d521a8401a91bd15d60b548dc8087014a1a9c324837d002213a41cb8dc503a63722058c0b104b9077e5f18a9a83a71a8438c87150e2e1aa432c918f05e216e40c1846104d6278413f8b5082cb096c0b28246814b1aa40528a17237219640e987191e99074e350829f0d522a5416380a5142e1a9c57b8035062605a438e8333149207143b081d31b0e0b545408e39019d074e61087cf046d0296354830304a501ce32c918e807313d40734037806e1c2434b82cf0e1e01cc34b870f1556068c33892090e12077c34b8ec3157e1a8c2c1870b0bee28ec46381d30a1e1a2401c801f09ea029428f82bf08f21392167c47b00aa140480340378346219c39a8aab0d1219c4778926909d200dc55d42cd893228ea062c1c50be60312049c5270d521bcc229848d000a024c1c4842e80731b8401c86da859344d4497423d85063e4a0e5c50505fe251a04dd143047a49244e985a3077e072a00cc4fb0032026c0a141258dee04940bf42c58c2e188c32e41b5867a151419f402b888606d2013c0270056093a15fc4dd01f10ade15b8a030606068a15bc2f703f5059e17c8166839f0be40e742b585f2204a159c2f913e50ac617c91e2855f0be459542ad85f22b62153c2f9138d0a8e17c890685430be4518429d85f2486214cc2f923310a5e17c8ef285230be4528428785f21b92141c2f91c4509e617c873084ef0be4584426d85f22a3a134c2f91565) (ReplayFast.packedGroup 6 0x2f64149411d823a02fe0ac8181006902ee222843f0d821b3408f82150b8602ec173811d030202fa08fc6cd0d821854310802b08720f5c1e980db080e047c093817f0257055401a411f87a60f5c06d819d008104760c184ec82231124347410d8bbe160403384c281db00040b240eb8e5a05f2074c33f04be06b2072c36d0575038e07480ce80c745bc8d680cf0316018a06ec01b048d036e147821681b32a4454c84eb04b90326131825d04a6032412d40d597ea0422064c67504ed02fe71c813a817701ac20340b39a0634dc0ae8ca080e31af4038405380a6096a03dc65900f500ce03f8032814b01fc08f40a388ae07b2006c3190019027633d8110813713ac7ce873b1c09022614280a2810f13ec04e408180223a1a039cd0d1a9a052469d4061839e068a018c03100c209e48de8147060601cc12d403189d2018413c83ff010e46e48de8011066a47cc28085fd13fa020404480310465022622780891b2a283a044c089003608e2044c08906020992044c73b10c2201c22786ed0ad20394114406185be051c0308089027205d407482d515d634ec66a8ba5163e0372044c0cf15d6026c03080cf05aa353405980890117006c7c9408985aa353469d84e905be022c04480a51bad022e16a8d4d1a760b7c0a381350efe1d7405d8dd702f632bc6868b1d1f921c0c205847b09ea022a05dc77b0f0a1dfc3ae8147017632bc0a78fc91b92102c2528187023a373a05dc77b0f0a2c740c340b3817632ba052cd4d1a76078466a4089828e05ec6578d0d0176022407181310efa1dfc3b9875d09f248bc86140618136444c7b88e1305aa2bac6df806123d60c0c7c9409b80220cd4572408b925e14ac6eb4081866a0292010c96d1b81003e007808101aa0ef4059808b0dae04540bb80210135018603089fc81370bb4159402181161b5c04080d502520ef44e980208117022c04083bd001e3ff404d82790c2a2cea04dc08b01020ef47fe80d502521e1c0598137001e05dc4ca8eab0006378c23d8147004207f4160809b05aa0a5402b8a0508be335c1408d670ae2089c4ff89fd0d32006c148408ba052020604080bf0252022c7668636811702fc04086370192062c25e808a8193032403c40d380360932064c0bf010218dc06984c7011502fe00781290dae09e40a685fd02a20632022c0450451020636c8a3c809703d434f91f50915007e06a80c8801f0b0409484b301b21a2400780eb0dae05348788279054e1e3c2fe82db0de60cdc19a8719010208040fe81f708c22814891806f0aca42f4145801f017e02e412c8001009502fe72f881109f62b9a00fc37722aa452c0c7801b034e007c05f8abf05ea089205fc5f107d6287c17a8218803f006c12180ed04d208b41388efa801f03643448295025206ac101878f031a06bc0da800f0256075c04083bd07720ecc06d833b1eae007c5088249028e30444c2819f15b603b45ad80bf02de000c13a801b05060a82076c01b048902fe0768cdd199a31cc05f8baa81db15c40868401090a1da46f68cbd01da379a0cfcd991992349c6708e0116b237dc6f981e7021a067a007c1b501b206ac101878f001e06cc094818d035e0cec8c48f5703ee488a0dac1ab040604a40c6882d226a01e20d9c1290356063410185c103662cf47878078836703640d9821122e106ce06c81ab0252063415b81afa30a45bc8d6928102ed06ae06980d515021b6431b40d99f1203640948f1d00050366486826f0252080c3c7818d05aa1b1c5a080d903fe43bc0d540d984de020c19a80d903fe43bc0e58ce11a4e36646b8822710c906ae1599143133a29ba0c7c01b13fa0bd413640eb840a03aa0a8cb3b00f103ae36a910a81af006c11440c981a6301205bc5cb2421028e34f874a809310fc0244045808a2832030c311062a27c202fc4f509c1012637991350e5a208c2ee83cf03a100c650d80b700620c044fb40318062039a01bc0f909c9006e180805f006e2994024801a806f006c01b804981460182022c4eb143500de2e980450146017c01b801b060229dc029866b1de2215c7068a7b14e21a347e7886323d245fc5368a67146a012401a40a381460a6400d80c78022035a051c01b042a0bb402280a315d6006c0518f1f0502006c19983070602017c5328045060229dc335803700be014c778885d0f9a1ebc52a8a350d260ae48b381bf038a15b42b28a74814745bc00d405f8036017c009801b00be0186144804504f24984067405f8036058c14c405394ca13ac53840458036017c1448f1f0036011402f80610146177402b91ad0b82172c10f8f71036a014c067863525023d4a029c5dd00ae0a2406380530c661b5449340c7851206bc330818b014204ea030c05f008a006c18180c700c227f41838311062a3eb44f840c780be006c7a1830700c3006c02f804500c2028e8c28f4880c3006c02f8289008a00dc18191ad1e3e087c11082a502a2231c2828a2712b6283401b83031cee286a02fc01b06020a642ef8163031e017c5328037060229c47128a6680bf0c040228a7a80ab09f453e4045803600442fe872d10460cd40228689019e15cc2dc91ac808b44d428080df006e006c1808a71053229cc0b18a651d7a068453640378072006e0648689171e02a400d845509ea11dc476902f21e9006e17b8abb01d60bdc02f84fb1556)) (q (ReplayFast.packedGroup 6 0x11e074842a808b3d24589402b8bfe19ec00580cf115a0e1458980a5022611c2010c5ff0cf61cb406f804901a2033c589842900d211d200fc67b0016005437b8443088a10fc00f913500221cb441180df01020344210841f00da051436d838520ba3d7c3088bbd013a088417380f6803f00d4005852f003e18b431586e3209e00ac0ac401f8a5e00d400f81550bfe19ec37b833f0cf2041c084821b04ce1a8c03e8b24803f14bc00ec1570069002e0058f71001f005414c400b802a014c02c800b0dee003c396808f0a5e007409490291d9a10aa00ec52f0255003e01a800f1ec6293a007c035060e002c2ff84b3002a1bdc094800f205222b47a9801d0a0214bc88e8ecd00a2004433d84c7037a02ec35d83771e120a0402380f913fa012c00d822e803b002c00f90f0801700540338035001619ec2648f63038e0b2400e8ecd00a2063400790290c6e49045b68f530b061b0c81e9005019a02440368045017a11a48098100803b019c00581c71ec60072005c1c70dee019c047803500161cb449781c70dee019c047803502aa132436b86d30e5a3b34878902915a6033481484c900a23b3400a8035067e02b425a80210165019e00a805900a71b5c058404581a613a414d80528043034c0228213027211a41a5802080b3005488980570531005678f8031002a44d407f81a1038d005601881eb00f2052c7098f1f0cca016400a8071038e05ec03385590276199432c8651042a00c442286f70132036c40a835b0eae1d8407882c5032e450a038c0791e3e016400a916f00e205fc43681b903fa45b2038c6650cb21944018807b22da020c8d2858d00e1020e033812480f71964328821500aa00c4314827b234a04bc09240159c2645bc10a8055006206240bc8083002a09cc08584c72349016603c8f1f1c2645bc018805902f2020c13981c280b301e40a591131e3e1964018916f00b201ec46386650ca2085437b80fb02fe071c03383490db6156458981971dfa187c8b640fb842a015401888451aba041425f811880f33c7c07f85311e3e0a2407f86590ca200d40f582150bbe1bdc2c0827509863e448b680830132055403c8678806f1964332803680c7142c131405780ae018a017c2110bbe09d411f81b11e7a0154097802f03b2488a017c689070e231c2c18115005d03e6104822b044e318207bc041024611b420340f18dbe065437040e78bfa1cb4350899c805f1b841078b86804f00bc01340e18bb20dd2065c2971f2503163109152817f006c12e40bb8b06143c2108636809344d429485230e5a1bcc00b8fe311fe0f2c02480e1046225ca05bc507025a113c348828501ee03d418f81a50f5a1fb435740ab815602dc38f9006816f02dc05586a90d421964324845509ea407c476826b03ae393a05bc0ab123200d435486490de613d406586a105aa2bac5828152815702ac379891908aa02dc3428407017613d481280df006a0b545758b0516a902ee27a845a816f02dc27a813e816f401c29085fd08aa13d405d867b016e11da05dc4f5200e148428c85fd1eba11c405bce0921ea16dc1ec902f10962e4a055c45501f243d2052c853084a1ffc868407385564952037cfaf017d002e08b800a80cf12fc018d16f0062085416a8aeb237200d400885df0012211437b8067003601bc7568081195e029474b865f222e108c084807301f637246868dcf0902094a052c035012f091c055824a80df01bc16a8aeb237200d4062814b048e4654125406f854e384a033c031042a177c004806700b7006c13140318036016c14f868d00de00c48f48097006a0a5c7994097a2260372018c05b053e1a3443487cd012e090470784b3014a00c47518f1e814b0b54575805b006a0c6c052409790d20b54575805b062a025c052c0a50b0209e437b849904ea284c5e7856101060efc1f740a59f220cfc13c8168812f016c18a87af15d60a7c346806f042a01542ef91130062037478f82810572071404b8099028247ec7ec8189014a042a04bd1131e3e1964328901302961f34346816301b6025c3b085fb046a383c2598132812f0a742df819906b612cc79587c1046901e61ee922306b62daa037c0e70062043202dc01b04a208ec0b182cb00b609e403785df042a01e46e9812703f101e609c8e131f2200c419f406f803609440b1823b04f2016c165807905aa00c40378275142501e616a809680df00d412a8313067e052c0b38ca480b713a407382ac809b13ec7aa402b8056015c03c803500560cc4222806f0886052c55385ff05aa43ac026800f00b60964856404d80f202da015c06f00f200d405a833b088600ac05b804d024e05dc877922c816f05fc01a402b80de01e401a80b50676110c015817f1eae01340bb80f080f3051c03784ed165101be05b806f1eae055401a8f5702fd01be05b82d504f2185403780790de6024e05c8001012501be05b844304f20b543448621216209640fe862d00de01e601a84ed02a901be03c82d501723fdc11f806f169e057c1ae8f6e816f02dc37b85c90de60cf419d80bb0b8d03c60fb922c81770ec4316802b245a07dc078886c816f1b0436b86cd0c4e1cb421f86150c5a188405d811d067610e405b83d3083a07dc0c9856312de076c0e68406823b02ec221802b0c42185439686c10dae1b3436a85cb023a0cec1308e2f08ba) (ReplayFast.packedGroup 5 0x1a4435686f30062068c004824b002e1a240b080a901a609dc01385350ba219b40108041080e097414082c7061202248b086e7037e003a010c5df0156098c2fe86f3011a3e440a1824709d2083408740178d5a00b2007c029048d00263568031217202bc18382c700030ac406182470d5a00c40d180af050a02a400082770bca095a002c5fd0de6003c01986a908a6006c12d8669000a024c0114005803600cc379800f04b6097434986a908a619a40d1848d050202ac13186ed0bfa092c1e48005028e46d459d8247060e0b1c10685f905ea08a40b080a901a609dc29a85d10cda179439f85e10b5e20fc12b88470f62114401080e51729001600d824b00661bcc007825b04ba1a4c35484530cd2068c2468281006a0b1c01d803d000a081c10582290bbe015413a86a90de61234145828d0012010c00b823f097a13040dd40058156098c35484530cd2068c09686f304ba0c7c24682810d1220ec3de87bb0f7e2d0c3d7873b04ae0ae48288103037e13a400280c115f63e1a01ec0ab0036098c01986a908a6003c12d8669034604b4379825d063e018c1e48693091a0a042d0883b0f761efc3e6873b20a2135c274863f233a3d6a01dc0ab04c6068c01a812d04ba0c7c1258063048e0ce404b820d02e205cc0c280f3097100ce00d8252801f0a54055800f010900b601882b0801706840054019815603ac026923d003100ae2e985cf0baa034c54d808713f900a619b886e80031a9c05c80c300520002011c6890de6114c87d8e970a4605ac24a8339051a0a2c1c48023018a00fa010c6930f5e1f3431d40178bbe02ac3798275093200941ac81651edd001622986a90de612340038075022200ea000c6f3000203b4002400b904644d40058bf302f6005c158401f8036068a00bc68901ce1cb405a8bf30d4217f4379801f01a6177400b805d09f6028c019813d011a028401d811b0336045415481a903c9007e1ef82b70276027c0cd84c9098e20440b6400b8e5a02ac00f800b02fa0ada005c6890e5a02ac1998015003a002c1449243113e05dc177401f815600d406f801b0191007600f81c7002a002c89a801d004219ec19f802b0b6a143c7dc812b0cf603540f4802d1dfe01fc07084c2805719ec00f81c7002a002c23a8021a26a1bdc32b806b08ce04ac33d904f0b7603c4238813d00ee397200ec01f038e007200fc00b003e008401581cd215900ae015800b003e008429780450cf61bdc7dc806f007a07cc067403d8bfe172c01e8072808b0484015c00b003e0084297867b0056011480e804708ea214c21340458b0616540ad402b8016007c010852f00561b54023804502b5))) (q (q (ReplayFast.packedGroup 4 0x2415b829900360a2412982a304ba404c34b82a50e72002e46381c504ad001e14f800700360004005801d0a5e250c007825b04a6447401a825d00ca3edc07a82c31a15003e0008f48801700d4004801b04c6094c0d1809504b90026000808a800f00d414f88e9000e0024053825c8013000422986a50cd20024550825d038200ac54c8a5501a60364286809b0ce607d2003c4530d4a001c00a86690531002627d821c800f000401a86a508a600240058ac503461434180925114ba39dc00380d28017000401a86a508a6002409682f71f26032c19682b1000e3d6c06984e919290026131830114e219a4002c2f715750006000800b053d000605f80ab00b6002435682d515d6000401a80050a0e02dc008866b001e297407e8313183230741538c0c801f0044055800e8023000401a8005016e002435682d515d603d423d80ab0de6096c0d1866f01fa03240088b8b0d0a19e2004c001006a0014055800904c602fc05b80c7034500263358005000200d400b90c501a6004c00c8008802f02ac17b8abb001f0054004c30301ad000600d80090022068c0fd8001048e0cdc00486a70d5a177c4378191002d00060048011034609741848285058e1a9c12b800517b6092c00082b68013002400791bd056d003e14c8009800a02ac131844f0dda) (ReplayFast.packedGroup 3 0x98a006c00104f2003401880e305310036000800d053d003e00082530a020a8c78a823c8007006c001400b89ea0872001c003001600e40d1400b80060b7c005829f056219ec22a84f50dea407c0ea8037080d002e00082df0569000e000800b053e000c006c01b0569000e00d8001002a002c13c824704520bfc138825b0006015c92180ce8017000400782df08be002c00d8f93048e004412b825d038a0a141068e8b10d621a473487af001900460008f931d8a0a1c46381bf08120972007c01f002a002c352804f0531002e005800f01ae006c00a81a28017002400d82530546091c12e8409037e002a007c0dd0446)) (q (ReplayFast.packedGroup 2 0x444c00680030022001200bc00322260ac200ac003002a084413a800d22260ac42ef867b004a009c11f805501de04ca00ac00322260ada009c4f5112a05e409f4011805e0ada007c0032226000c00d81a31db607ea002c00109d213ec01980d30d2e00142d2801b001e0184131870f089e3ca2002c8a5000a) (ReplayFast.packedGroup 1 0x100060034356800700be003435680030016001a001c009002e0054001800f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26071 : (runProg 6 (evenMask 217) (s26071,get4 s26071 0) p26071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h71 h74 h77 h78 h91 h96 h106 h112 h120
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26071 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),Z5104,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z6466,Z1970,Z1970⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7852 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4080,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z5415,Z1235,Z1235⟩,⟨Z2198,(R Z6914 u71 71),Z2198,Z2198⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z540 u91 91),Z4296,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z5821 u48 48) u112 112),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2401,(R Z7226 u64 64),Z2401,Z2401⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z754 u77 77),(R (R Z4594 u48 48) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1788,(R (R Z6168 u64 64) u74 74),Z1788,Z1788⟩,⟨Z2694,Z7582,Z2694,Z2694⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z5173 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2008,(R Z6532 u64 64),Z2008,Z2008⟩,(R u120 Z2899 120)⟩,⟨⟨(R u78 Z269 78),Z4134,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1316,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1316,Z1316⟩,⟨Z2233,(R Z6979 u71 71),Z2233,Z2233⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z577 68),(R Z4352 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1566,(R Z5958 u74 74),Z1566,Z1566⟩,⟨Z2443,Z7287,Z2443,Z2443⟩,Z3258⟩,⟨⟨Z882,(R (R Z4652 u48 48) u112 112),Z882,Z882⟩,⟨(R u4 Z1828 4),(R Z6238 u77 77),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R Z7659 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3839,Z88,Z88⟩,⟨Z1125,Z5259,Z1125,Z1125⟩,⟨Z2060,(R Z6649 u64 64),Z2060,Z2060⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z345 4),Z4192,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1394,(R (R Z5569 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u106 Z2272 106),(R (R Z7030 u64 64) u71 71),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3085⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u94 94),(R (R Z4396 u48 48) u112 112),(R (R u78 (R Z702 u77 77) 78) u94 94),(R (R u78 (R Z702 u77 77) 78) u94 94)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z6028 u64 64),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2560,(R Z7379 u77 77),Z2560,Z2560⟩,Z3351⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨(R u68 Z1864 68),Z6326,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z7709,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1166,Z5338,Z1166,Z1166⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z396 1),Z4246,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u30 Z1450 30),Z5730,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2344 u77 77),(R (R Z7171 u64 64) u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3102⟩,⟨⟨Z718,Z4492,Z718,Z718⟩,⟨Z1706,(R (R Z6098 u64 64) u71 71),Z1706,Z1706⟩,⟨Z2659,Z7501,Z2659,Z2659⟩,Z3390⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,(R Z6398 u64 64),Z1928,Z1928⟩,⟨(R u117 Z2784 117),Z7791,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),Z5113,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,(R Z6490 u64 64),Z1975,Z1975⟩,(R u117 Z2846 117)⟩,⟨⟨(R u1 Z186 1),(R (R Z4096 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R Z5422 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R (R Z6923 u71 71) u77 77),Z2212,Z2212⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z545 u91 91),Z4308,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1554 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2415,Z7242,Z2415,Z2415⟩,Z3211⟩,⟨⟨(R u78 Z785 78),Z4612,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1802,Z6182,Z1802,Z1802⟩,⟨Z2700,Z7599,Z2700,Z2700⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5181,Z1088,Z1088⟩,⟨(R Z2026 u71 71),(R Z6600 u64 64),(R Z2026 u71 71),(R Z2026 u71 71)⟩,(R u120 Z2903 120)⟩,⟨⟨Z291,Z4148,Z291,Z291⟩,⟨(R Z1338 u74 74),(R Z5508 u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2237,(R Z6986 u71 71),Z2237,Z2237⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z590 68),(R Z4364 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1570,Z5974,Z1570,Z1570⟩,⟨Z2447,(R Z7292 u64 64),Z2447,Z2447⟩,Z3263⟩,⟨⟨Z892,(R (R Z4662 u48 48) u112 112),Z892,Z892⟩,⟨(R u4 Z1836 4),(R Z6262 u77 77),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z7675,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z5278 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u120 Z2072 120),Z6662,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z352 4),Z4200,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1404,Z5576,Z1404,Z1404⟩,⟨(R u106 Z2284 106),(R (R Z7035 u64 64) u71 71),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3089⟩,⟨⟨Z706,Z4404,Z706,Z706⟩,⟨(R u32 Z1614 32),(R Z6042 u71 71),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2582,(R Z7433 u64 64),Z2582,Z2582⟩,Z3357⟩,⟨⟨Z940,Z4704,Z940,Z940⟩,⟨(R u53 Z1885 53),Z6342,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),(R Z7717 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1179 u71 71),Z5368,(R Z1179 u71 71),(R Z1179 u71 71)⟩,⟨(R u106 Z2173 106),Z6826,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2946⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R Z4254 u91 91),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨(R Z1495 u94 94),Z5740,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2348,(R Z7184 u77 77),Z2348,Z2348⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z722,Z4512,Z722,Z722⟩,⟨(R Z1736 u42 42),(R Z6110 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,(R Z7551 u64 64),Z2663,Z2663⟩,Z3417⟩,⟨⟨(R u4 Z984 4),(R (R Z5022 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1940,Z6407,Z1940,Z1940⟩,⟨(R u117 Z2788 117),(R Z7807 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3745,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),Z5142,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,Z6502,Z1984,Z1984⟩,(R u120 Z2891 120)⟩,⟨⟨(R (R Z225 u71 71) u77 77),Z4116,(R (R Z225 u71 71) u77 77),(R (R Z225 u71 71) u77 77)⟩,⟨(R u121 Z1280 121),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z6935 u71 71),Z2217,Z2217⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z554 4),(R Z4324 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1558 32),(R (R Z5850 u48 48) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2419,Z7262,Z2419,Z2419⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z823 1),(R (R Z4624 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z6206,Z1814,Z1814⟩,⟨(R u120 Z2705 120),(R Z7617 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5192,Z1105,Z1105⟩,⟨Z2030,Z6618,Z2030,Z2030⟩,(R u120 Z2907 120)⟩,⟨⟨Z304,Z4166,Z304,Z304⟩,⟨Z1347,Z5536,Z1347,Z1347⟩,⟨Z2241,(R Z7005 u71 71),Z2241,Z2241⟩,Z3072⟩,⟨⟨(R Z620 u14 14),Z4376,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1593,Z5994,Z1593,Z1593⟩,⟨(R Z2451 u112 112),(R Z7304 u77 77),(R Z2451 u112 112),(R Z2451 u112 112)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z901,(R (R Z4668 u48 48) u112 112),Z901,Z901⟩,⟨(R u68 Z1851 68),(R Z6286 u77 77),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z7684 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3863,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1141,Z5305,Z1141,Z1141⟩,⟨(R u57 Z2102 57),Z6682,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z373 68),Z4212,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1436,(R (R Z5673 u48 48) u112 112),Z1436,Z1436⟩,⟨Z2316,(R Z7115 u74 74),Z2316,Z2316⟩,Z3094⟩,⟨⟨Z710,Z4416,Z710,Z710⟩,⟨(R u32 Z1623 32),(R Z6058 u71 71),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2608,Z7471,Z2608,Z2608⟩,Z3375⟩,⟨⟨Z950,Z4724,Z950,Z950⟩,⟨(R u117 Z1907 117),Z6354,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7727,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3914 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1184 32),(R (R Z5390 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6873 u64 64),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4266,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1499 u77 77),Z5752,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u106 Z2379 106),Z7193,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z729,(R (R Z4528 u48 48) u112 112),Z729,Z729⟩,⟨(R u106 Z1752 106),(R Z6126 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2670,(R Z7565 u64 64),Z2670,Z2670⟩,Z3424⟩,⟨⟨(R u4 Z990 4),Z5072,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1957,Z6422,Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R Z7829 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),Z5163,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1999,Z6521,Z1999,Z1999⟩,(R u120 Z2895 120)⟩,⟨⟨(R u78 Z262 78),Z4124,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u30 Z1300 30),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2223,(R (R Z6945 u64 64) u71 71),Z2223,Z2223⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),Z5868,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2439,Z7275,Z2439,Z2439⟩,Z3244⟩,⟨⟨(R u65 Z849 65),Z4640,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6226,Z1818,Z1818⟩,⟨Z2716,(R Z7631 u64 64),Z2716,Z2716⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1118,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1118,Z1118⟩,⟨(R Z2053 u56 56),Z6630,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u120 Z2911 120)⟩,⟨⟨(R u4 Z335 4),Z4182,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1363,Z5557,Z1363,Z1363⟩,⟨(R Z2267 u48 48),(R Z7018 u71 71),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z693 78),Z4392,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6014,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7342 u64 64) u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3335⟩,⟨⟨Z914,Z4684,Z914,Z914⟩,⟨(R u68 Z1859 68),Z6306,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z7698,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1156,(R Z5325 u91 91),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6710 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,(R (R Z4228 u48 48) u112 112),Z387,Z387⟩,⟨(R Z1444 u91 91),(R (R Z5692 u48 48) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2322,(R (R Z7151 u64 64) u74 74),Z2322,Z2322⟩,Z3098⟩,⟨⟨Z714,Z4484,Z714,Z714⟩,⟨(R u65 Z1692 65),(R Z6078 u71 71),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7485 u64 64),Z2634,Z2634⟩,Z3384⟩,⟨⟨(R Z967 u91 91),(R (R Z4914 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),Z6378,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7778,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4064 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u120 Z1218 120),(R (R Z5401 u48 48) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6904 u71 71),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u121 Z2974 121)⟩,⟨⟨Z515,Z4290,Z515,Z515⟩,⟨(R u30 Z1505 30),(R (R Z5800 u48 48) u112 112),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u106 Z2391 106),Z7212,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3158⟩,⟨⟨Z741,Z4544,Z741,Z741⟩,⟨Z1770,(R Z6150 u74 74),Z1770,Z1770⟩,⟨Z2690,(R Z7577 u64 64),Z2690,Z2690⟩,Z3441⟩,⟨⟨(R u68 Z1006 68),Z5086,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R Z6446 u64 64),Z1965,Z1965⟩,⟨(R u53 Z2822 53),(R Z7842 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),(R (R Z5108 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z6470,Z1971,Z1971⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z174 68),Z4088,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R Z6916 u64 64) u71 71),Z2204,Z2204⟩,(R u121 Z2979 121)⟩,⟨⟨Z541,Z4302,Z541,Z541⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z5822 u48 48) u112 112),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2412,Z7235,Z2412,Z2412⟩,(R Z3207 u94 94)⟩,⟨⟨(R (R Z757 u71 71) u77 77),(R (R Z4596 u48 48) u112 112),(R (R Z757 u71 71) u77 77),(R (R Z757 u71 71) u77 77)⟩,⟨Z1789,(R Z6170 u77 77),Z1789,Z1789⟩,⟨(R u120 Z2697 120),Z7585,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5175 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2014,Z6570,Z2014,Z2014⟩,(R u120 Z2900 120)⟩,⟨⟨(R u78 Z274 78),Z4136,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5496 u91 91),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2234,(R (R Z6981 u64 64) u71 71),Z2234,Z2234⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z580 68),(R Z4359 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1567,Z5962,Z1567,Z1567⟩,⟨Z2444,(R Z7289 u64 64),Z2444,Z2444⟩,Z3259⟩,⟨⟨Z885,(R (R Z4653 u48 48) u112 112),Z885,Z885⟩,⟨(R u4 Z1831 4),(R Z6242 u77 77),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z7666 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3840,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1126 u94 94),(R (R Z5261 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2062 120),(R Z6650 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z346 4),(R Z4194 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1395 32),(R (R Z5570 u48 48) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2276,(R Z7031 u71 71),Z2276,Z2276⟩,Z3086⟩,⟨⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u94 94),Z4398,(R (R u78 (R (R Z703 u74 74) u77 77) 78) u94 94),(R (R u78 (R (R Z703 u74 74) u77 77) 78) u94 94)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z6030 u71 71) u74 74),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2572,(R Z7392 u77 77),Z2572,Z2572⟩,Z3352⟩,⟨⟨Z928,Z4699,Z928,Z928⟩,⟨Z1871,Z6330,Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z7712,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1176 u71 71),Z5339,(R Z1176 u71 71),(R Z1176 u71 71)⟩,⟨(R u121 Z2128 121),Z6803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1452 30),(R (R Z5736 u48 48) u112 112),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2345 u77 77),(R Z7173 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3103⟩,⟨⟨Z719,Z4496,Z719,Z719⟩,⟨Z1712,(R (R Z6100 u64 64) u71 71),Z1712,Z1712⟩,⟨Z2660,Z7509,Z2660,Z2660⟩,Z3412⟩,⟨⟨(R u4 Z976 4),(R (R Z4972 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,(R Z6400 u64 64),Z1935,Z1935⟩,⟨(R u117 Z2785 117),(R Z7793 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),Z5114,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z6492 u64 64),Z1977,Z1977⟩,(R u117 Z2847 117)⟩,⟨⟨(R u1 Z187 1),Z4100,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,(R (R Z6928 u71 71) u77 77),Z2214,Z2214⟩,Z2999⟩,⟨⟨Z546,Z4310,Z546,Z546⟩,⟨(R u32 Z1555 32),(R (R Z5842 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2416,Z7245,Z2416,Z2416⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z786 78),Z4616,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1803,Z6189,Z1803,Z1803⟩,⟨Z2701,(R Z7604 u64 64),Z2701,Z2701⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1090 30),Z5185,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2027 u71 71),Z6602,(R Z2027 u71 71),(R Z2027 u71 71)⟩,(R u120 Z2904 120)⟩,⟨⟨Z301,Z4160,Z301,Z301⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5525 u48 48) u112 112),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2238,(R Z6988 u71 71),Z2238,Z2238⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z592 68),(R Z4366 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,Z5978,Z1571,Z1571⟩,⟨(R Z2448 u112 112),(R Z7296 u77 77),(R Z2448 u112 112),(R Z2448 u112 112)⟩,(R u120 Z3292 120)⟩,⟨⟨Z895,(R (R Z4663 u48 48) u112 112),Z895,Z895⟩,⟨(R u4 Z1837 4),(R Z6266 u77 77),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R Z7677 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R Z5285 u48 48) u112 112),Z1134,Z1134⟩,⟨(R Z2078 u112 112),Z6666,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z353 4),Z4206,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1407 32),Z5579,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2293 u112 112),(R (R Z7036 u64 64) u71 71),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3090⟩,⟨⟨Z707,Z4411,Z707,Z707⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z6046 u71 71),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2585,Z7435,Z2585,Z2585⟩,Z3359⟩,⟨⟨Z941,Z4706,Z941,Z941⟩,⟨(R u117 Z1900 117),(R Z6346 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z7720,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1180 u71 71),Z5371,(R Z1180 u71 71),(R Z1180 u71 71)⟩,⟨(R u106 Z2176 106),(R Z6828 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4256 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5741,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2356,(R Z7185 u77 77),Z2356,Z2356⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z723,Z4520,Z723,Z723⟩,⟨(R u106 Z1743 106),(R Z6114 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,Z7554,Z2665,Z2665⟩,Z3418⟩,⟨⟨(R u4 Z986 4),(R (R Z5029 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,Z6414,Z1948,Z1948⟩,⟨(R u117 Z2789 117),Z7819,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z5143,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,Z6506,Z1986,Z1986⟩,(R u120 Z2892 120)⟩,⟨⟨(R Z249 u14 14),Z4118,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1282 u91 91),(R (R (R Z5457 u48 48) u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,(R Z6937 u71 71),Z2220,Z2220⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z555 4),(R Z4328 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1559 32),(R (R Z5851 u48 48) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2420,(R Z7264 u64 64),Z2420,Z2420⟩,Z3237⟩,⟨⟨(R u65 Z840 65),Z4626,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z6210,Z1815,Z1815⟩,⟨Z2706,(R Z7622 u64 64),Z2706,Z2706⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R Z5193 u91 91),Z1108,Z1108⟩,⟨Z2031,Z6622,Z2031,Z2031⟩,(R u120 Z2908 120)⟩,⟨⟨Z306,Z4170,Z306,Z306⟩,⟨Z1349,Z5540,Z1349,Z1349⟩,⟨Z2242,(R Z7006 u71 71),Z2242,Z2242⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z621 u14 14),Z4380,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1594,Z5998,Z1594,Z1594⟩,⟨(R Z2452 u112 112),(R (R Z7306 u64 64) u77 77),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3323⟩,⟨⟨Z908,(R (R Z4670 u48 48) u112 112),Z908,Z908⟩,⟨(R u68 Z1853 68),Z6294,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z7685,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3866,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1146,Z5312,Z1146,Z1146⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6688 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z377 68),Z4220,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5680 u48 48) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2318,(R (R Z7117 u64 64) u74 74),Z2318,Z2318⟩,Z3095⟩,⟨⟨Z711,Z4418,Z711,Z711⟩,⟨Z1659,(R Z6066 u71 71),Z1659,Z1659⟩,⟨Z2611,(R Z7473 u64 64),Z2611,Z2611⟩,Z3376⟩,⟨⟨Z956,Z4727,Z956,Z956⟩,⟨(R u117 Z1909 117),Z6358,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z7729 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3950,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1205 u56 56),(R (R Z5397 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R (R Z6900 u64 64) u71 71) u74 74),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u57 Z2953 57)⟩,⟨⟨Z493,Z4284,Z493,Z493⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5789 u48 48) u112 112),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u106 Z2380 106),Z7198,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z731,Z4532,Z731,Z731⟩,⟨(R u106 Z1755 106),(R Z6138 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2674,(R Z7566 u64 64),Z2674,Z2674⟩,Z3425⟩,⟨⟨(R u68 Z999 68),Z5074,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1959,Z6426,Z1959,Z1959⟩,⟨(R u53 Z2819 53),(R Z7831 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R (R Z5165 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,Z6526,Z2003,Z2003⟩,(R u120 Z2896 120)⟩,⟨⟨(R u78 Z263 78),Z4126,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1302,Z1302⟩,⟨Z2224,(R (R Z6958 u64 64) u71 71),Z2224,Z2224⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1563 32),Z5872,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2440,(R Z7277 u64 64),Z2440,Z2440⟩,Z3247⟩,⟨⟨(R u65 Z851 65),Z4648,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z6230 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R Z7632 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,(R (R Z5228 u48 48) u112 112),Z1121,Z1121⟩,⟨(R (R Z2055 u48 48) u56 56),Z6634,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z339 4),Z4184,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1364,(R (R Z5559 u48 48) u112 112),Z1364,Z1364⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7019 u71 71),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R u78 (R (R Z699 u74 74) u77 77) 78) u94 94),(R (R Z4393 u48 48) u112 112),(R (R u78 (R (R Z699 u74 74) u77 77) 78) u94 94),(R (R u78 (R (R Z699 u74 74) u77 77) 78) u94 94)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6018,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7352 u64 64) u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3337⟩,⟨⟨Z915,Z4686,Z915,Z915⟩,⟨(R u68 Z1860 68),Z6314,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z7699,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1157,Z5329,Z1157,Z1157⟩,⟨(R u121 Z2121 121),(R Z6712 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4232,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5718 u48 48) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2323,(R Z7160 u74 74),Z2323,Z2323⟩,Z3099⟩,⟨⟨Z715,(R (R Z4486 u48 48) u112 112),Z715,Z715⟩,⟨(R u65 Z1698 65),(R Z6086 u71 71),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z7487 u64 64),Z2635,Z2635⟩,Z3385⟩,⟨⟨(R Z968 u91 91),Z4938,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),Z6382,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7781 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4066,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u120 Z1221 120),(R (R Z5402 u48 48) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2189,(R Z6906 u71 71),Z2189,Z2189⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z517,Z4291,Z517,Z517⟩,⟨(R u30 Z1507 30),(R (R Z5801 u48 48) u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7216,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R u30 Z3177 30)⟩,⟨⟨Z750,Z4548,Z750,Z750⟩,⟨Z1771,(R Z6154 u74 74),Z1771,Z1771⟩,⟨(R Z2691 u56 56),Z7579,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3443⟩,⟨⟨(R u68 Z1008 68),Z5087,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,(R Z6448 u64 64),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7845 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1016 68),Z5109,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,Z6474,Z1973,Z1973⟩,(R u117 Z2844 117)⟩,⟨⟨(R u1 Z176 1),Z4092,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R Z5419 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z6917 u71 71) u77 77),Z2207,Z2207⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R Z543 u91 91),Z4303,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u30 Z1518 30),Z5837,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2413,(R Z7237 u64 64),Z2413,Z2413⟩,(R Z3208 u94 94)⟩,⟨⟨Z758,Z4602,Z758,Z758⟩,⟨Z1790,Z6174,Z1790,Z1790⟩,⟨(R u120 Z2698 120),Z7586,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3791,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1081 30),(R (R Z5176 u48 48) u112 112),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2024,Z6578,Z2024,Z2024⟩,(R u120 Z2901 120)⟩,⟨⟨Z277,Z4142,Z277,Z277⟩,⟨(R Z1336 u94 94),(R Z5500 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2235,(R Z6983 u71 71),Z2235,Z2235⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z581 68),(R Z4360 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R Z5966 u77 77),Z1568,Z1568⟩,⟨Z2445,Z7290,Z2445,Z2445⟩,Z3260⟩,⟨⟨Z887,(R (R Z4654 u48 48) u112 112),Z887,Z887⟩,⟨(R u4 Z1833 4),(R Z6246 u77 77),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z7670,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1127 u94 94),Z5263,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2066 120),(R Z6652 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z347 4),(R Z4196 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1398,(R (R Z5571 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2278,(R (R Z7033 u64 64) u71 71),Z2278,Z2278⟩,Z3087⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z4400,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z6034 u71 71),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2576,(R (R Z7394 u64 64) u77 77),Z2576,Z2576⟩,Z3353⟩,⟨⟨Z935,Z4700,Z935,Z935⟩,⟨(R u53 Z1874 53),Z6334,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),Z7713,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3881,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1177,(R (R Z5356 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u106 Z2164 106),(R Z6805 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z427 65),Z4250,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,(R (R Z5737 u48 48) u112 112),Z1473,Z1473⟩,⟨(R Z2346 u77 77),(R Z7177 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3104⟩,⟨⟨Z720,Z4504,Z720,Z720⟩,⟨(R Z1734 u42 42),(R Z6102 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R Z7511 u64 64),Z2661,Z2661⟩,Z3413⟩,⟨⟨(R u4 Z978 4),Z4977,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z6402,Z1937,Z1937⟩,⟨(R u117 Z2786 117),(R Z7796 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z5131 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1981,Z6497,Z1981,Z1981⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z207 65),Z4104,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R Z5425 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,(R (R Z6929 u71 71) u77 77),Z2215,Z2215⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z548 4),(R Z4314 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1556 32),(R (R Z5845 u48 48) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2417,(R Z7247 u64 64),Z2417,Z2417⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4620,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1808,Z6190,Z1808,Z1808⟩,⟨(R u120 Z2703 120),(R Z7611 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1093 30),Z5190,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2028 u71 71),Z6606,(R Z2028 u71 71),(R Z2028 u71 71)⟩,(R u120 Z2905 120)⟩,⟨⟨Z302,(R (R Z4162 u48 48) u112 112),Z302,Z302⟩,⟨(R (R Z1340 u74 74) u94 94),Z5534,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2239,(R Z6989 u71 71),Z2239,Z2239⟩,Z3052⟩,⟨⟨Z615,(R Z4368 u91 91),Z615,Z615⟩,⟨Z1572,Z5982,Z1572,Z1572⟩,⟨(R Z2449 u112 112),(R Z7298 u77 77),(R Z2449 u112 112),(R Z2449 u112 112)⟩,(R u120 Z3295 120)⟩,⟨⟨Z897,(R (R Z4665 u48 48) u112 112),Z897,Z897⟩,⟨(R u4 Z1838 4),(R Z6270 u77 77),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z7681 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5296 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2083,(R Z6672 u64 64),Z2083,Z2083⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z371 68),Z4208,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1418,Z5584,Z1418,Z1418⟩,⟨Z2295,(R (R (R Z7067 u64 64) u74 74) u77 77),Z2295,Z2295⟩,Z3091⟩,⟨⟨Z708,Z4412,Z708,Z708⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z6050 u71 71),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2602,(R Z7443 u64 64),Z2602,Z2602⟩,Z3372⟩,⟨⟨Z942,Z4708,Z942,Z942⟩,⟨(R u117 Z1903 117),(R Z6348 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z7722 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1181 u71 71),(R (R Z5383 u48 48) u112 112),(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨(R u106 Z2179 106),Z6836,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z464 u42 42),Z4258,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1497 u77 77) u94 94),Z5744,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R Z7187 u64 64) u77 77),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨Z1744,(R Z6118 u74 74),Z1744,Z1744⟩,⟨Z2666,(R Z7556 u64 64),Z2666,Z2666⟩,Z3420⟩,⟨⟨(R u4 Z987 4),(R (R Z5040 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,Z6416,Z1951,Z1951⟩,⟨Z2806,(R Z7822 u64 64),Z2806,Z2806⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),Z5146,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,Z6510,Z1995,Z1995⟩,(R u120 Z2893 120)⟩,⟨⟨(R Z250 u14 14),Z4120,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1288,Z1288⟩,⟨Z2221,(R Z6942 u71 71),Z2221,Z2221⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z557 4),(R Z4336 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1560 32),(R (R Z5852 u48 48) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2421,Z7269,Z2421,Z2421⟩,Z3242⟩,⟨⟨(R u65 Z843 65),Z4628,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z6214,Z1816,Z1816⟩,⟨(R u120 Z2709 120),(R Z7626 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R Z5201 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2034,(R Z6626 u64 64),Z2034,Z2034⟩,(R u120 Z2909 120)⟩,⟨⟨Z307,Z4172,Z307,Z307⟩,⟨Z1355,(R (R Z5552 u48 48) u112 112),Z1355,Z1355⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z7008 u64 64) u71 71),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z622 u14 14),Z4388,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1595,Z6002,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7329 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3331⟩,⟨⟨Z911,(R (R Z4672 u48 48) u112 112),Z911,Z911⟩,⟨(R u68 Z1854 68),Z6298,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R Z7686 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3868,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1151,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6700 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z378 68),Z4224,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5687 u48 48) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2319,(R (R Z7127 u64 64) u74 74),Z2319,Z2319⟩,Z3096⟩,⟨⟨Z712,Z4420,Z712,Z712⟩,⟨(R u1 Z1663 1),(R Z6070 u71 71),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7476,Z2613,Z2613⟩,Z3380⟩,⟨⟨(R Z964 u91 91),Z4728,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1911 117),Z6370,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),Z7730,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4052,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u120 Z1212 120),(R (R Z5398 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z6901 u71 71) u77 77),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u57 Z2955 57)⟩,⟨⟨Z512,(R (R Z4286 u48 48) u112 112),Z512,Z512⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5794,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7199,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z737,Z4534,Z737,Z737⟩,⟨Z1761,(R Z6142 u74 74),Z1761,Z1761⟩,⟨Z2680,Z7567,Z2680,Z2680⟩,Z3427⟩,⟨⟨(R u68 Z1002 68),Z5077,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,Z6430,Z1961,Z1961⟩,⟨(R u53 Z2820 53),(R Z7832 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z5170,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,(R Z6529 u64 64),Z2004,Z2004⟩,(R u120 Z2897 120)⟩,⟨⟨Z264,Z4128,Z264,Z264⟩,⟨(R u30 Z1305 30),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2225,(R Z6968 u71 71),Z2225,Z2225⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z564 4),(R Z4348 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,Z5895,Z1564,Z1564⟩,⟨Z2441,Z7280,Z2441,Z2441⟩,Z3255⟩,⟨⟨Z859,(R (R Z4649 u48 48) u112 112),Z859,Z859⟩,⟨(R u4 Z1825 4),(R Z6232 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z7640,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1123 u94 94),Z5233,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6642,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z340 4),Z4188,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1366,(R (R Z5566 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u106 Z2270 106),(R (R Z7021 u64 64) u71 71),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3083⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),(R (R Z4394 u48 48) u112 112),(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6022,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7367 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3339⟩,⟨⟨Z916,Z4688,Z916,Z916⟩,⟨(R u68 Z1862 68),Z6318,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z7702,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1160,(R (R Z5333 u48 48) u112 112),Z1160,Z1160⟩,⟨(R u121 Z2123 121),(R (R Z6730 u64 64) u71 71),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),Z4236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1446 u96 96),Z5723,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2332,(R (R Z7162 u64 64) u74 74),Z2332,Z2332⟩,Z3100⟩,⟨⟨Z716,(R (R Z4488 u48 48) u112 112),Z716,Z716⟩,⟨(R u65 Z1700 65),(R Z6090 u71 71),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z7490,Z2639,Z2639⟩,Z3386⟩,⟨⟨(R Z969 u91 91),(R (R Z4945 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1919,Z6386,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7783,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4068,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u120 Z1224 120),Z5406,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,(R Z6908 u71 71),Z2194,Z2194⟩,(R u121 Z2976 121)⟩,⟨⟨Z518,Z4292,Z518,Z518⟩,⟨(R u30 Z1509 30),Z5816,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7221,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z752 u71 71) u77 77),Z4552,(R (R Z752 u71 71) u77 77),(R (R Z752 u71 71) u77 77)⟩,⟨Z1782,(R Z6162 u74 74),Z1782,Z1782⟩,⟨(R Z2692 u56 56),Z7580,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3445⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7848 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5112,Z1023,Z1023⟩,⟨Z1974,Z6486,Z1974,Z1974⟩,(R u117 Z2845 117)⟩,⟨⟨(R u1 Z180 1),(R (R Z4094 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1256,(R Z5420 u91 91),Z1256,Z1256⟩,⟨Z2210,(R (R Z6921 u71 71) u77 77),Z2210,Z2210⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z544 u91 91),Z4306,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1553,(R (R Z5838 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2414,Z7239,Z2414,Z2414⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4604,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1799,Z6178,Z1799,Z1799⟩,⟨(R u120 Z2699 120),(R Z7587 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1087 30),(R (R Z5177 u48 48) u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2025 u71 71),Z6594,(R Z2025 u71 71),(R Z2025 u71 71)⟩,(R u120 Z2902 120)⟩,⟨⟨Z289,Z4144,Z289,Z289⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5506 u91 91),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2236,(R Z6985 u71 71),Z2236,Z2236⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z589 68),(R Z4362 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1569,Z5970,Z1569,Z1569⟩,⟨Z2446,(R Z7291 u64 64),Z2446,Z2446⟩,Z3261⟩,⟨⟨Z888,(R (R Z4656 u48 48) u112 112),Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z6250 u77 77),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R Z7672 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3557⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1128 u94 94),Z5266,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u120 Z2068 120),Z6654,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z351 4),Z4198,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1401 32),Z5575,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2282 106),(R Z7034 u71 71),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3088⟩,⟨⟨Z705,Z4402,Z705,Z705⟩,⟨(R u32 Z1612 32),(R (R Z6038 u71 71) u77 77),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2581,(R (R Z7396 u64 64) u77 77),Z2581,Z2581⟩,Z3355⟩,⟨⟨Z938,Z4702,Z938,Z938⟩,⟨(R u53 Z1879 53),Z6338,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z7715,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1178 u71 71),(R (R Z5366 u48 48) u112 112),(R Z1178 u71 71),(R Z1178 u71 71)⟩,⟨(R u106 Z2167 106),Z6818,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z428 65),Z4252,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,Z5738,Z1484,Z1484⟩,⟨(R Z2347 u77 77),(R Z7179 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3105⟩,⟨⟨Z721,Z4508,Z721,Z721⟩,⟨Z1735,(R (R Z6106 u74 74) u77 77),Z1735,Z1735⟩,⟨Z2662,(R Z7538 u64 64),Z2662,Z2662⟩,Z3415⟩,⟨⟨(R u4 Z980 4),(R (R Z4995 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,⟨(R u117 Z2787 117),(R Z7802 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3743,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R (R Z5141 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1982,Z6498,Z1982,Z1982⟩,(R u120 Z2890 120)⟩,⟨⟨(R u65 Z208 65),Z4112,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z5429 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,(R (R (R Z6931 u64 64) u71 71) u77 77),Z2216,Z2216⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z551 4),(R Z4316 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1557 32),(R (R Z5846 u48 48) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2418,Z7259,Z2418,Z2418⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z4622 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z6202,Z1813,Z1813⟩,⟨(R u120 Z2704 120),Z7614,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z5191,Z1103,Z1103⟩,⟨(R Z2029 u71 71),Z6610,(R Z2029 u71 71),(R Z2029 u71 71)⟩,(R u120 Z2906 120)⟩,⟨⟨Z303,(R (R Z4164 u48 48) u112 112),Z303,Z303⟩,⟨Z1346,(R (R Z5535 u48 48) u112 112),Z1346,Z1346⟩,⟨Z2240,(R (R Z6991 u64 64) u71 71),Z2240,Z2240⟩,Z3068⟩,⟨⟨Z618,Z4374,Z618,Z618⟩,⟨Z1573,Z5986,Z1573,Z1573⟩,⟨(R Z2450 u112 112),(R Z7303 u77 77),(R Z2450 u112 112),(R Z2450 u112 112)⟩,(R u120 Z3301 120)⟩,⟨⟨Z899,(R (R Z4666 u48 48) u112 112),Z899,Z899⟩,⟨(R u68 Z1848 68),(R Z6274 u77 77),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z7682,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z5297 u48 48) u112 112),Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z6678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z372 68),Z4210,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1435,Z5586,Z1435,Z1435⟩,⟨Z2299,(R Z7104 u74 74),Z2299,Z2299⟩,Z3093⟩,⟨⟨Z709,Z4414,Z709,Z709⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6054 u71 71),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2607,Z7458,Z2607,Z2607⟩,Z3373⟩,⟨⟨Z944,Z4722,Z944,Z944⟩,⟨(R u117 Z1905 117),Z6350,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R Z7726 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨(R u106 Z2183 106),(R Z6868 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4260,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5745,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7191,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z725,(R (R Z4526 u48 48) u112 112),Z725,Z725⟩,⟨(R u106 Z1746 106),(R Z6122 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2668,Z7561,Z2668,Z2668⟩,Z3422⟩,⟨⟨(R u4 Z989 4),(R (R Z5041 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z6418,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z7826 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),(R (R Z5158 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1998,Z6514,Z1998,Z1998⟩,(R u120 Z2894 120)⟩,⟨⟨(R Z254 u14 14),Z4122,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u30 Z1299 30),(R Z5476 u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2222,(R Z6943 u71 71),Z2222,Z2222⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z560 4),(R Z4340 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1561 32),Z5862,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2438,Z7274,Z2438,Z2438⟩,Z3243⟩,⟨⟨(R u65 Z845 65),Z4632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z6222,Z1817,Z1817⟩,⟨(R u120 Z2710 120),Z7630,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R Z5208 u91 91),Z1115,Z1115⟩,⟨(R Z2052 u48 48),(R Z6628 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u120 Z2910 120)⟩,⟨⟨Z334,Z4180,Z334,Z334⟩,⟨Z1358,Z5556,Z1358,Z1358⟩,⟨(R Z2266 u42 42),(R (R Z7015 u64 64) u71 71),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z623 u14 14),Z4390,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1599,Z6006,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7340 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3333⟩,⟨⟨Z913,Z4676,Z913,Z913⟩,⟨(R u68 Z1857 68),Z6302,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R Z7687 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1155,(R Z5324 u91 91),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6708 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4226 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5691 u48 48) u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2321,(R (R Z7144 u64 64) u74 74),Z2321,Z2321⟩,Z3097⟩,⟨⟨Z713,Z4472,Z713,Z713⟩,⟨(R u65 Z1689 65),(R Z6074 u71 71),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z7478 u64 64),Z2623,Z2623⟩,Z3382⟩,⟨⟨Z966,Z4732,Z966,Z966⟩,⟨(R u117 Z1913 117),Z6374,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R Z7731 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4056,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u120 Z1215 120),(R (R Z5400 u48 48) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6902 u71 71),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u121 Z2973 121)⟩,⟨⟨Z514,(R (R Z4288 u48 48) u112 112),Z514,Z514⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z5797 u48 48) u112 112),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u78 Z2384 78),(R Z7201 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨Z1765,(R Z6146 u74 74),Z1765,Z1765⟩,⟨(R Z2689 u56 56),Z7575,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3428⟩,⟨⟨(R u68 Z1004 68),(R (R Z5081 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6442,Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R Z7841 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z5172 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2005,(R Z6530 u64 64),Z2005,Z2005⟩,(R u120 Z2898 120)⟩,⟨⟨(R u78 Z268 78),(R Z4130 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1312,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1312,Z1312⟩,⟨Z2230,(R (R Z6970 u64 64) u71 71),Z2230,Z2230⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z566 4),(R Z4350 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1565,(R Z5954 u71 71),Z1565,Z1565⟩,⟨Z2442,(R Z7282 u64 64),Z2442,Z2442⟩,Z3256⟩,⟨⟨Z864,(R (R Z4650 u48 48) u112 112),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z6234 u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R Z7642 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3521⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z5251 u48 48) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u120 Z2059 120),Z6646,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z341 4),Z4190,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1367,(R (R Z5567 u48 48) u112 112),Z1367,Z1367⟩,⟨(R u106 Z2271 106),(R (R Z7026 u64 64) u71 71),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3084⟩,⟨⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u94 94),(R (R Z4395 u48 48) u112 112),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u94 94),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u94 94)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6026 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7369 u64 64) u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3341⟩,⟨⟨Z917,Z4690,Z917,Z917⟩,⟨(R u68 Z1863 68),Z6322,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R Z7704 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1164,Z5334,Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R Z6745 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z395 1),Z4244,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1447,(R (R Z5725 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2342,(R Z7167 u74 74),Z2342,Z2342⟩,Z3101⟩,⟨⟨Z717,Z4490,Z717,Z717⟩,⟨(R u65 Z1703 65),(R Z6094 u71 71),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z7500 u64 64),Z2649,Z2649⟩,Z3388⟩,⟨⟨Z970,Z4950,Z970,Z970⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7786 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4076,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1229 u96 96),Z5410,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,(R Z6913 u71 71),Z2196,Z2196⟩,(R u121 Z2977 121)⟩,⟨⟨Z532,Z4294,Z532,Z532⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z5817 u48 48) u112 112),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u78 Z2394 78),Z7224,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3205⟩,⟨⟨(R (R Z753 u71 71) u77 77),Z4592,(R (R Z753 u71 71) u77 77),(R (R Z753 u71 71) u77 77)⟩,⟨Z1787,(R (R Z6166 u64 64) u74 74),Z1787,Z1787⟩,⟨(R u120 Z2693 120),Z7581,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3446⟩,⟨⟨(R u68 Z1012 68),(R Z5101 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,Z6462,Z1969,Z1969⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7850 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26071 ok26071)
