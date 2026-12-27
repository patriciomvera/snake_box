import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s15623 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 102261427191866) (lf 155659) (lf 155659)) (node (lf 90673421238057828838834188) (lf 1802302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 13651140117477859147826) (lf 112155421147164)) (node (node (lf 79174300680324) (lf 123153356161114) (lf 79174300680324) (lf 79174300680324)) (lf 68723570810925) (lf 3457325) (lf 86868264140830)) (node (node (lf 5973155865) (lf 1044913185855356942) (lf 5973155865) (lf 5973155865)) (lf 12249124496039062568972) (lf 3424627) (lf 1008908577555300396)) (node (node (lf 1318945) (lf 96767761055776) (lf 1318945) (lf 1318945)) (lf 5839118367) (lf 8926396494) (lf 125351842578478))) (node (node (node (lf 1597587) (lf 112158239735884) (lf 1597587) (lf 1597587)) (lf 33538930286613) (lf 1711436586065756220) (lf 8053768220)) (node (node (lf 5435957263) (lf 6936651388628737638412) (lf 5435957263) (lf 5435957263)) (lf 12617973936) (lf 3391803) (lf 918821192918990878)) (node (node (lf 85231410240267290920763402) (lf 9932619796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 62127843434573) (lf 8925839388) (lf 123151745499180)) (node (node (lf 1335331) (lf 103365099356196) (lf 1335331) (lf 1335331)) (lf 827491) (lf 138547391594608) (lf 1008905279020646452))) (node (node (node (lf 1237127) (lf 138546787303502) (lf 1237127) (lf 1237127)) (lf 31339772698647) (lf 3326217) (lf 86864505962526)) (node (node (lf 14027202705) (lf 9395748876) (lf 14027202705) (lf 14027202705)) (lf 98531217821732469624815622) (lf 3457357) (lf 86869472395294)) (node (node (lf 33537319477261) (lf 96767089967126) (lf 33537319477261) (lf 33537319477261)) (lf 14564237461) (lf 8926461996) (lf 123151745204270)) (node (node (lf 11275657350) (lf 114360350015526) (lf 11275657350) (lf 11275657350)) (lf 66527500755045) (lf 5234851868) (lf 6040436790))) (node (node (node (lf 1384593) (lf 8053801046) (lf 1384593) (lf 1384593)) (lf 94905178124558541550600218) (lf 3277079) (lf 86867458768926)) (node (node (lf 84022336846697872777953286) (lf 720654009865863182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 13490512069) (lf 3391845) (lf 7516569644)) (node (node (lf 2080595991) (lf 87971265249306) (lf 2080595991) (lf 2080595991)) (lf 15101272265) (lf 98964972896308) (lf 138546787237934)) (node (node (lf 15637749927) (lf 1044936275599540280) (lf 15637749927) (lf 15637749927)) (lf 13355992207900459745322) (lf 1135006070465789980) (lf 138546787336246)))) (node (node (node (node (lf 1138821) (lf 1008908577555562554) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 7969930297422576746566) (lf 34637770711055) (lf 34637770711055)) (lf 8389566565) (lf 5772001308)) (node (node (lf 1171471) (lf 138546787516506) (lf 1171471) (lf 1171471)) (lf 16980091067) (lf 3440943) (lf 7527109338470707314718)) (node (node (lf 14563877015) (lf 114358739402766) (lf 14563877015) (lf 14563877015)) (lf 121509793800333) (lf 3424633) (lf 112155958018092)) (node (node (lf 87046200935750735069642768) (lf 891800691847708704) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6510288929) (lf 9060434006) (lf 8053981230))) (node (node (node (lf 172037) (lf 112157702930508) (lf 172037) (lf 172037)) (lf 103916265447589) (lf 2072764) (lf 6845841436)) (node (node (lf 3288604689) (lf 84671790792716) (lf 3288604689) (lf 3288604689)) (lf 103366442483872) (lf 3522875) (lf 86868264337438)) (node (node (lf 86871821664394) (lf 118757188632596) (lf 86871821664394) (lf 86871821664394)) (lf 62128917192781) (lf 123151744991239) (lf 123152148201516)) (node (node (lf 55528894308389) (lf 127554355527716) (lf 55528894308389) (lf 55528894308389)) (lf 107598678076773038304280644) (lf 86866653331484) (lf 1008905279020679220))) (node (node (node (lf 204817) (lf 138546787336270) (lf 204817) (lf 204817)) (lf 66524279136309) (lf 3162383) (lf 86866653446174)) (node (node (lf 1812127763) (lf 127552744914956) (lf 1812127763) (lf 1812127763)) (lf 13423403142) (lf 3244369) (lf 9298167906335885885470)) (node (node (lf 18144022454295) (lf 936831191234363414) (lf 18144022454295) (lf 18144022454295)) (lf 14765719700) (lf 9060139054) (lf 102260621656110)) (node (node (lf 3288670247) (lf 103365904662576) (lf 3288670247) (lf 3288670247)) (lf 66528037642341) (lf 8053424156) (lf 8053702710))) (node (node (node (lf 1646761) (lf 123153356161110) (lf 1646761) (lf 1646761)) (lf 12617998490) (lf 3195163) (lf 86869472034846)) (node (node (lf 83573018345606) (lf 8560027918612425900046) (lf 83573018345606) (lf 83573018345606)) (lf 14027399365) (lf 3457383) (lf 98962086723628)) (node (node (lf 34636696838159) (lf 103364428267546) (lf 34636696838159) (lf 34636696838159)) (lf 15101305037) (lf 125353251864630) (lf 7516897326)) (node (node (lf 12416589993) (lf 14765457464) (lf 12416589993) (lf 12416589993)) (lf 7584194605) (lf 6040240156) (lf 8053981238)))) (node (node (node (node (lf 1138823) (lf 1135009369000984634) (lf 1138823) (lf 1138823)) (node (lf 62125695688749) (lf 127556637229126) (lf 62125695688749) (lf 62125695688749)) (lf 1693419988130267192) (lf 6845743132)) (node (node (lf 711647915559436422) (lf 1135030259722010720) (lf 711647915559436422) (lf 711647915559436422)) (lf 34638576148527) (lf 3424565) (lf 8264979101420431556638)) (node (node (lf 12416458905) (lf 82473304375316) (lf 12416458905) (lf 12416458905)) (lf 120960037978252) (lf 3219847) (lf 8053702700)) (node (node (lf 10625756950164750401552) (lf 108862389141536) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 123709890961569) (lf 138547525812310) (lf 918833285265195060))) (node (node (node (lf 1220741) (lf 112158239834188) (lf 1220741) (lf 1220741)) (lf 846777897163456660) (lf 3482023) (lf 123152148201500)) (node (node (lf 10805715087) (lf 90169349013516) (lf 10805715087) (lf 10805715087)) (lf 11953832472922519257092) (lf 3195205) (lf 86867459096606)) (node (node (lf 18143888236565) (lf 693636810148102166) (lf 18143888236565) (lf 18143888236565)) (lf 1008921229187940496) (lf 86870478929950) (lf 125351842578476)) (node (node (lf 810740302977712260) (lf 7674674288259443916838) (lf 810740302977712260) (lf 810740302977712260)) (lf 127558718357668) (lf 1026907583170199580) (lf 102259816349750))) (node (node (node (lf 1187975) (lf 123153356161102) (lf 1187975) (lf 1187975)) (lf 11511308765289750265880) (lf 3326223) (lf 86868264058910)) (node (node (lf 1220629) (lf 675618013592076302) (lf 1220629) (lf 1220629)) (lf 5973286983) (lf 3227993) (lf 1134993975838294046)) (node (node (lf 18144022421519) (lf 7674737329858134196246) (lf 18144022421519) (lf 18144022421519)) (lf 5973401671) (lf 123151745138693) (lf 112155958018094)) (node (node (lf 3825541157) (lf 108863462883376) (lf 3825541157) (lf 3825541157)) (lf 128108407095464) (lf 6040174620) (lf 6845808694))) (node (node (node (lf 1812062219) (lf 7517028438) (lf 1812062219) (lf 1812062219)) (lf 1548349) (lf 3211553) (lf 810734801861902366)) (node (node (lf 2214797335) (lf 990888684574605326) (lf 2214797335) (lf 2214797335)) (lf 15638077641) (lf 3457387) (lf 5771804716)) (node (node (lf 88521357615255) (lf 118757591285786) (lf 88521357615255) (lf 88521357615255)) (lf 6510305367) (lf 138547391594550) (lf 6845841454)) (node (node (lf 3959791659) (lf 114361826410556) (lf 3959791659) (lf 3959791659)) (lf 7315497005) (lf 138546787041308) (lf 918836586618650682)))) (node (node (node (node (lf 1204363) (lf 1135009369001230394) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 14765719640) (lf 3959857203) (lf 3959857203)) (lf 1007675) (lf 6040502300)) (node (node (lf 1187857) (lf 138546787582054) (lf 1187857) (lf 1187857)) (lf 12685090993) (lf 3227961) (lf 918821190637289502)) (node (node (lf 32437673631771) (lf 91269397528596) (lf 32437673631771) (lf 32437673631771)) (lf 43435743043599) (lf 3441021) (lf 6845808684)) (node (node (lf 15100813471) (lf 14765260832) (lf 15100813471) (lf 15100813471)) (lf 123709823844512) (lf 1135032459349426276) (lf 98962086936628))) (node (node (node (lf 188423) (lf 6040502350) (lf 188423) (lf 188423)) (lf 103366241058964) (lf 3211529) (lf 7517028380)) (node (node (lf 11879456909) (lf 96766418878476) (lf 11879456909) (lf 11879456909)) (lf 15369609413) (lf 3162439) (lf 1134993975838162974)) (node (node (lf 33537051025429) (lf 8560009908611962896406) (lf 33537051025429) (lf 33537051025429)) (lf 1008921229187940496) (lf 8925921324) (lf 98963563118638)) (node (node (lf 56628540203047) (lf 120957419634726) (lf 56628540203047) (lf 56628540203047)) (lf 1612345848116297766) (lf 1134993975837704220) (lf 1135009369000722486))) (node (node (node (lf 1253509) (lf 138546787582030) (lf 1253509) (lf 1253509)) (lf 1531963) (lf 3277077) (lf 86865042849822)) (node (node (lf 10182836931263069331460) (lf 5903651735997144842254) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 7047028805) (lf 3473755) (lf 5771739180)) (node (node (lf 2214846479) (lf 14765178902) (lf 2214846479) (lf 2214846479)) (lf 1777753) (lf 8926461998) (lf 6040436782)) (node (node (lf 7046897705) (lf 14765391920) (lf 7046897705) (lf 7046897705)) (lf 892971) (lf 8053440540) (lf 123151745499190))) (node (node (node (lf 1155085) (lf 138546787516502) (lf 1155085) (lf 1155085)) (lf 33539064438813) (lf 3162407) (lf 86866653528094)) (node (node (lf 3825410069) (lf 101164599672846) (lf 3825410069) (lf 3825410069)) (lf 6107553867) (lf 3408241) (lf 7516635180)) (node (node (lf 87971601793174) (lf 90170691190816) (lf 87971601793174) (lf 87971601793174)) (lf 6510272543) (lf 1135009369605242938) (lf 123152148201518)) (node (node (lf 33538393350157) (lf 13288128574) (lf 33538393350157) (lf 33538393350157)) (lf 1657386792527724592) (lf 1008908577555300380) (lf 102262098214970))))) (node (node (node (node (node (lf 548875) (lf 102262098280506) (lf 548875) (lf 548875)) (node (lf 34637904994343) (lf 15570108478) (lf 34637904994343) (lf 34637904994343)) (lf 8389599349) (lf 1008918473160097820)) (node (node (lf 918813498284261508) (lf 7517028442) (lf 918813498284261508) (lf 918813498284261508)) (lf 68723570810909) (lf 3506477) (lf 86868935229470)) (node (node (lf 10268893333) (lf 9529966606) (lf 10268893333) (lf 10268893333)) (lf 121510062301381) (lf 3252619) (lf 1026922976333217836)) (node (node (lf 18144022470681) (lf 101165807632416) (lf 18144022470681) (lf 18144022470681)) (lf 1576312651909808158) (lf 9060614222) (lf 125352379449390))) (node (node (node (lf 1597603) (lf 112156226535500) (lf 1597603) (lf 1597603)) (lf 31339638464533) (lf 1711436586065690684) (lf 138546787303452)) (node (node (lf 2214731789) (lf 990874390789013516) (lf 2214731789) (lf 2214731789)) (lf 12617973920) (lf 3440955) (lf 918821193455861790)) (node (node (lf 85232590831888008332066826) (lf 8560181044298291658772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 53331750412361) (lf 9060073500) (lf 6845841452)) (node (node (lf 2617548835) (lf 8560181053094384680996) (lf 2617548835) (lf 2617548835)) (lf 843875) (lf 86864371630108) (lf 98963563397172))) (node (node (node (lf 1368199) (lf 123151745499214) (lf 1368199) (lf 1368199)) (lf 34638307581975) (lf 3195149) (lf 810734797835304990)) (node (node (lf 1204243) (lf 114358605185036) (lf 1204243) (lf 1204243)) (lf 109964519030918) (lf 3490125) (lf 1134993975838195742)) (node (node (lf 33537050976269) (lf 7674674279463350894614) (lf 33537050976269) (lf 33537050976269)) (lf 14832672917) (lf 138547391594540) (lf 7516635182)) (node (node (lf 11208507526) (lf 127554489745446) (lf 11208507526) (lf 11208507526)) (lf 57731273498665) (lf 5771722780) (lf 123151745400886))) (node (node (node (lf 1646737) (lf 138546787336278) (lf 1646737) (lf 1646737)) (lf 94905178115550791936065562) (lf 3293463) (lf 1008893184392413214)) (node (node (lf 84023517438318590189256710) (lf 990879888481452046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14027399367) (lf 3359079) (lf 8053440556)) (node (node (lf 34636696870927) (lf 91269800181786) (lf 34636696870927) (lf 34636696870927)) (lf 15101272217) (lf 98964972961844) (lf 6040502318)) (node (node (lf 11879653541) (lf 12348538936) (lf 11879653541) (lf 11879653541)) (lf 7584194661) (lf 102258474139676) (lf 123152148201526)))) (node (node (node (node (lf 1204357) (lf 102261427224634) (lf 1204357) (lf 1204357)) (node (lf 11142112670088899674150) (lf 114362497499206) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 8389566517) (lf 6040436764)) (node (node (lf 43433863667727) (lf 138546787582042) (lf 43433863667727) (lf 43433863667727)) (lf 139100906021045) (lf 3457327) (lf 837756397344473118)) (node (node (lf 10805780629) (lf 14765113358) (lf 10805780629) (lf 10805780629)) (lf 120960239378628) (lf 3449251) (lf 1008918473160097836)) (node (node (lf 10625756950164884652056) (lf 1044923081460006944) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 6510223393) (lf 9060532310) (lf 138546787516462))) (node (node (node (lf 303109) (lf 112158239801420) (lf 303109) (lf 303109)) (lf 103916265447573) (lf 16980345020) (lf 7516930076)) (node (node (lf 5436088337) (lf 6493974566855176880140) (lf 5436088337) (lf 5436088337)) (lf 4765294659) (lf 3350935) (lf 86868935426078)) (node (node (lf 102265185853586) (lf 14765162516) (lf 102265185853586) (lf 102265185853586)) (lf 101553310987325458780586000) (lf 9060532252) (lf 123152819290156)) (node (node (lf 55528894341157) (lf 990888686185218086) (lf 55528894341157) (lf 55528894341157)) (lf 107598678076773038304280612) (lf 86867190202396) (lf 98964100300852))) (node (node (node (lf 598033) (lf 1026943867054456910) (lf 598033) (lf 598033)) (lf 66524279119913) (lf 3211535) (lf 86867190317086)) (node (node (lf 10134659219) (lf 8559955861018387841038) (lf 10134659219) (lf 10134659219)) (lf 1646665) (lf 3342673) (lf 1026907583304990750)) (node (node (lf 18144022454287) (lf 120956345892886) (lf 18144022454287) (lf 18144022454287)) (lf 14497120404) (lf 102263507337262) (lf 1008908577555300398)) (node (node (lf 3825541159) (lf 120958090723376) (lf 3825541159) (lf 3825541159)) (lf 66527500738601) (lf 138546786959388) (lf 138546787237942))) (node (node (node (lf 7379454317793767374980) (lf 125351171489878) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12617998490) (lf 3277083) (lf 1134993975837835294)) (node (node (lf 86871620378758) (lf 990883187016384526) (lf 86871620378758) (lf 86871620378758)) (lf 14564270277) (lf 3539303) (lf 1026919677798285356)) (node (node (lf 2080563215) (lf 10335272986) (lf 2080563215) (lf 2080563215)) (lf 16980386013) (lf 8926314550) (lf 8053768238)) (node (node (lf 15637815465) (lf 12616974396) (lf 15637815465) (lf 15637815465)) (lf 8389501029) (lf 6845546524) (lf 138546787582006)))) (node (node (node (node (lf 1204359) (lf 1008908578629353530) (lf 1204359) (lf 1204359)) (node (lf 11216124826914795094032) (lf 118761215164496) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1693419988130136120) (lf 7516831772)) (node (node (lf 79174434898054) (lf 1135030259722092640) (lf 79174434898054) (lf 79174434898054)) (lf 34638576148511) (lf 3424567) (lf 837756399626174494)) (node (node (lf 14563942553) (lf 84672327663636) (lf 14563942553) (lf 14563942553)) (lf 5436465223) (lf 3375485) (lf 138546787237932)) (node (node (lf 10805829785) (lf 990906277968871456) (lf 10805829785) (lf 10805829785)) (lf 123709890896033) (lf 125353251881060) (lf 918833286070501428))) (node (node (node (lf 1351813) (lf 8412724216084984234060) (lf 1351813) (lf 1351813)) (lf 103366442524836) (lf 3547567) (lf 123152819290140)) (node (node (lf 11879456911) (lf 6936723446222775697420) (lf 11879456911) (lf 11879456911)) (lf 11953940559313576148996) (lf 3227973) (lf 86868264402974)) (node (node (lf 18143888236557) (lf 990876590483390486) (lf 18143888236557) (lf 18143888236557)) (lf 114912656949392) (lf 86870478995486) (lf 125352379449388)) (node (node (lf 1026913085091496068) (lf 101166210285606) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15369535652) (lf 86868263944220) (lf 102260353220662))) (node (node (node (lf 1384583) (lf 138546787434574) (lf 1384583) (lf 1384583)) (lf 11511308765289616048152) (lf 3178773) (lf 86868935147550)) (node (node (lf 83417800140907063963435012) (lf 7305586271203111387150) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7047028807) (lf 3277145) (lf 1134993975838375966)) (node (node (lf 34636831121431) (lf 108861718052886) (lf 34636831121431) (lf 34636831121431)) (lf 5973401623) (lf 123151745138695) (lf 112156226453550)) (node (node (lf 7046766629) (lf 8560226095687728234544) (lf 7046766629) (lf 7046766629)) (lf 128108407095464) (lf 123151745138716) (lf 7516897334))) (node (node (node (lf 9597722763) (lf 8053899350) (lf 9597722763) (lf 9597722763)) (lf 33539064504365) (lf 3244321) (lf 9297969747952281223198)) (node (node (lf 3825410071) (lf 8560081961807954444302) (lf 3825410071) (lf 3825410071)) (lf 15638143177) (lf 3539307) (lf 6040240172)) (node (node (lf 88521357615247) (lf 14765211674) (lf 88521357615247) (lf 88521357615247)) (lf 6510305359) (lf 102263641718842) (lf 7516930094)) (node (node (lf 3959808043) (lf 118759872987196) (lf 3959808043) (lf 3959808043)) (lf 62129454063665) (lf 102259816349724) (lf 102260353384506)))) (node (node (node (node (lf 1335435) (lf 112155958034508) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 127557845188696) (lf 3959873587) (lf 3959873587)) (lf 2072701) (lf 123151745466396)) (node (node (lf 1140973581) (lf 138546787582064) (lf 1140973581) (lf 1140973581)) (lf 12685090977) (lf 3277113) (lf 918821191174160414)) (node (node (lf 50029859676187) (lf 96766955749396) (lf 50029859676187) (lf 50029859676187)) (lf 5302181903) (lf 3473789) (lf 7516897324)) (node (node (lf 15100813465) (lf 127554087092256) (lf 15100813465) (lf 15100813465)) (lf 123709823778976) (lf 8926396518) (lf 1008905279020580916))) (node (node (node (lf 319495) (lf 6845808718) (lf 319495) (lf 319495)) (lf 31339772796967) (lf 3227913) (lf 8053899292)) (node (node (lf 14026940557) (lf 101164465455116) (lf 14026940557) (lf 14026940557)) (lf 8412634141899923931268) (lf 3211591) (lf 1008893184392773662)) (node (node (lf 33537051025421) (lf 87970996813846) (lf 33537051025421) (lf 33537051025421)) (lf 6107619411) (lf 102263507337260) (lf 5234933806)) (node (node (lf 88858040197222780681601030) (lf 11140579366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1612345298024710182) (lf 98959536521244) (lf 112155958018102))) (node (node (node (lf 1384581) (lf 123151745499222) (lf 1384581) (lf 1384581)) (lf 34638710399003) (lf 3162391) (lf 918821190502826014)) (node (node (lf 12147957909) (lf 693632412101591054) (lf 12147957909) (lf 12147957909)) (lf 5973352521) (lf 3318163) (lf 6040174636)) (node (node (lf 4228128799) (lf 127553416003606) (lf 4228128799) (lf 4228128799)) (lf 66526963769431) (lf 138547391594542) (lf 123151745400878)) (node (node (lf 11342766245) (lf 127555160834096) (lf 11342766245) (lf 11342766245)) (lf 811083) (lf 138546786975772) (lf 6845841462))) (node (node (node (lf 42334217805837) (lf 138546787582038) (lf 42334217805837) (lf 42334217805837)) (lf 68723570860077) (lf 3309863) (lf 86867190399006)) (node (node (lf 5972893717) (lf 8560136005003482988558) (lf 5972893717) (lf 5972893717)) (lf 1679437) (lf 3457393) (lf 138546787041324)) (node (node (lf 87971601793166) (lf 747685503234785312) (lf 87971601793166) (lf 87971601793166)) (lf 6107619407) (lf 9060401230) (lf 123152819290158)) (node (node (lf 33538124849165) (lf 1044949469739221054) (lf 33538124849165) (lf 33538124849165)) (lf 958563) (lf 102262098051100) (lf 102262635085882))))) (node (node (node (node (node (lf 286739) (lf 102262635151418) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 108864805060676) (lf 26941189316623) (lf 26941189316623)) (lf 8121131109) (lf 112157702848540)) (node (node (lf 112159649513604) (lf 8053899354) (lf 112159649513604) (lf 112159649513604)) (lf 68723570745373) (lf 3359023) (lf 86869472100382)) (node (node (lf 10805780631) (lf 7969885230639977381902) (lf 10805780631) (lf 10805780631)) (lf 114912724033677) (lf 3375481) (lf 102262634922028)) (node (node (lf 53328528793629) (lf 103364830920736) (lf 53328528793629) (lf 53328528793629)) (lf 1843297) (lf 9060679758) (lf 7517028398))) (node (node (node (lf 7158066364012550996100) (lf 1008918473160179788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 33538661720085) (lf 14020088513050675347516) (lf 123151745499164)) (node (node (lf 3288473613) (lf 6493947545257412608012) (lf 3288473613) (lf 3288473613)) (lf 12617908384) (lf 3473723) (lf 86867190595614)) (node (node (lf 102815008776339) (lf 990906277163565076) (lf 102815008776339) (lf 102815008776339)) (lf 62128917192783) (lf 9060139036) (lf 8053801004)) (node (node (lf 11208532131) (lf 114360215797796) (lf 11208532131) (lf 11208532131)) (lf 1876069) (lf 86864505847836) (lf 98964100268084))) (node (node (node (lf 1630343) (lf 7516930126) (lf 1630343) (lf 1630343)) (lf 11437260579666835947558) (lf 3244301) (lf 86865042833438)) (node (node (lf 1543675923) (lf 118756651761676) (lf 1543675923) (lf 1543675923)) (lf 109964519030918) (lf 3178833) (lf 1008893184795475998)) (node (node (lf 10478020867438799962124) (lf 101165136543766) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 14765719748) (lf 98964972404782) (lf 102259816349742)) (node (node (lf 1384489) (lf 8560118009296671146032) (lf 1384489) (lf 1384489)) (lf 66528037642343) (lf 6040158236) (lf 6845743158))) (node (node (node (lf 1384601) (lf 123152148201558) (lf 1384601) (lf 1384601)) (lf 94905178124557991190806554) (lf 3326231) (lf 86868264075294)) (node (node (lf 84023517546408279848181766) (lf 8560009904213916385294) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 14564270279) (lf 3408231) (lf 837768490630152236)) (node (node (lf 2080595983) (lf 96767358402586) (lf 2080595983) (lf 2080595983)) (lf 123159866572952) (lf 102263507337270) (lf 123151745466414)) (node (node (lf 12416524453) (lf 114361557975096) (lf 12416524453) (lf 12416524453)) (lf 8389533805) (lf 5234933788) (lf 123152819290166)))) (node (node (node (node (lf 1335429) (lf 102262098313274) (lf 1335429) (lf 1335429)) (node (lf 11142112669538808283150) (lf 118760544075846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 66527500640313) (lf 123151745400860)) (node (node (lf 81604190059559036492267526) (lf 1026943867188707424) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 16980091061) (lf 3522863) (lf 837756397881344030)) (node (node (lf 12416393365) (lf 127552879132686) (lf 12416393365) (lf 12416393365)) (lf 114362968211596) (lf 3473785) (lf 112158239719468)) (node (node (lf 10625756950164884652048) (lf 10737926176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 53332287299617) (lf 8926396502) (lf 138546787581998))) (node (node (node (lf 565253) (lf 1008918473160212556) (lf 565253) (lf 565253)) (lf 101716973625493) (lf 3195139) (lf 8053800988)) (node (node (lf 5436219409) (lf 7674566187574735667212) (lf 5436219409) (lf 5436219409)) (lf 13356277955) (lf 3547567) (lf 86869472296990)) (node (node (lf 102265185853578) (lf 127553281785876) (lf 102265185853578) (lf 102265185853578)) (lf 123709085556881) (lf 9060614172) (lf 1135030259721961516)) (node (node (lf 88253503491431971867082756) (lf 8560081975002093977638) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15571132612) (lf 86867458637852) (lf 1008905280094470196))) (node (node (node (lf 598057) (lf 123152148201550) (lf 598057) (lf 598057)) (lf 11511025036863824265240) (lf 3244303) (lf 86867458752542)) (node (node (lf 10403094675) (lf 5682272792713718054926) (lf 10403094675) (lf 10403094675)) (lf 4899528773) (lf 3178841) (lf 1026907584512950302)) (node (node (lf 34636831121435) (lf 1044917583901868054) (lf 34636831121435) (lf 34636831121435)) (lf 14765555860) (lf 9060335662) (lf 102262098051118)) (node (node (lf 7046766631) (lf 11811668016) (lf 7046766631) (lf 7046766631)) (lf 15638233288) (lf 3624255516) (lf 6040502326))) (node (node (node (lf 1006739467) (lf 125351842578518) (lf 1006739467) (lf 1006739467)) (lf 12617998490) (lf 3490077) (lf 7527082316872943042590)) (node (node (lf 86871553228934) (lf 8560036925811680657422) (lf 86871553228934) (lf 86871553228934)) (lf 15638012101) (lf 3359083) (lf 1135006070465789996)) (node (node (lf 4228112407) (lf 990906277566218266) (lf 4228112407) (lf 4228112407)) (lf 16980353229) (lf 8926396470) (lf 138546787303470)) (node (node (lf 15637881001) (lf 107764756545596) (lf 15637881001) (lf 15637881001)) (lf 8389501005) (lf 7516635164) (lf 918836584605384762)))) (node (node (node (node (lf 1335431) (lf 9298167921729048674362) (lf 1335431) (lf 1335431)) (node (lf 11879645328) (lf 14765654096) (lf 11879645328) (lf 11879645328)) (lf 1024123) (lf 8053702684)) (node (node (lf 86871083442310) (lf 125351842594916) (lf 86871083442310) (lf 86871083442310)) (lf 34638576082975) (lf 3522871) (lf 837756400163045406)) (node (node (lf 14564139161) (lf 87970862596116) (lf 14564139161) (lf 14564139161)) (lf 44535523106831) (lf 3391869) (lf 6040502316)) (node (node (lf 10805829777) (lf 114359947362336) (lf 10805829777) (lf 10805829777)) (lf 123709622460577) (lf 125353251962980) (lf 8265060178308352278580))) (node (node (node (lf 1613957) (lf 1008918473562914892) (lf 1613957) (lf 1613957)) (lf 103366442524820) (lf 3383707) (lf 125351171489820)) (node (node (lf 14026940559) (lf 8560036924712169029644) (lf 14026940559) (lf 14026940559)) (lf 11953940561512800755716) (lf 3260741) (lf 86868935491614)) (node (node (lf 33537319477275) (lf 84672461881366) (lf 33537319477275) (lf 33537319477275)) (lf 123159329734800) (lf 86870479028254) (lf 8053981228)) (node (node (lf 1026919682161262724) (lf 103365233573926) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 57731273252903) (lf 86868935032860) (lf 102260621656118))) (node (node (node (lf 1646727) (lf 8053981262) (lf 1646727) (lf 1646727)) (lf 12416622761) (lf 3195157) (lf 86869472018462)) (node (node (lf 10182728842672787832836) (lf 990874390923231246) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 5436416069) (lf 3342681) (lf 1134993975838441502)) (node (node (lf 2214846487) (lf 114359276273686) (lf 2214846487) (lf 2214846487)) (lf 48934106488855) (lf 125353251864622) (lf 1008918473160097838)) (node (node (lf 3825606697) (lf 114361021104176) (lf 3825606697) (lf 3825606697)) (lf 15638003880) (lf 6845480988) (lf 8053768246))) (node (node (node (lf 10403029131) (lf 138546787434582) (lf 10403029131) (lf 10403029131)) (lf 33539064504349) (lf 3277089) (lf 837756396002263070)) (node (node (lf 5972893719) (lf 96766553096206) (lf 5972893719) (lf 5972893719)) (lf 5302231115) (lf 3285391) (lf 123151745204268)) (node (node (lf 88521357582479) (lf 127553684439066) (lf 88521357582479) (lf 88521357582479)) (lf 6510305311) (lf 1026922978548154426) (lf 8053801006)) (node (node (lf 33538393350181) (lf 14765490236) (lf 33538393350181) (lf 33538393350181)) (lf 1657386792527921232) (lf 102260353220636) (lf 1008908577555464250)))) (node (node (node (node (lf 1597579) (lf 112156226469964) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 15571058792) (lf 1482805) (lf 1482805)) (lf 1711436586065756268) (lf 6845808668)) (node (node (lf 2214731791) (lf 13959454800) (lf 2214731791) (lf 2214731791)) (lf 12685025441) (lf 3309881) (lf 8265060166213724373022)) (node (node (lf 50031738724379) (lf 101165002326036) (lf 50031738724379) (lf 50031738724379)) (lf 1712209) (lf 3539325) (lf 8053768236)) (node (node (lf 15100813457) (lf 8560036937906308562980) (lf 15100813457) (lf 15100813457)) (lf 123709555343520) (lf 8926462054) (lf 98964100202548))) (node (node (node (lf 581639) (lf 7516897358) (lf 581639) (lf 581639)) (lf 34638441930791) (lf 3260681) (lf 8053981212)) (node (node (lf 11879587985) (lf 846753699920838668) (lf 11879587985) (lf 11879587985)) (lf 56630687948871) (lf 3260743) (lf 86868264435742)) (node (node (lf 18143888187405) (lf 7674593214670058078230) (lf 18143888187405) (lf 18143888187405)) (lf 14832836805) (lf 9060335660) (lf 5771804718)) (node (node (lf 92370185240710) (lf 108862791794726) (lf 92370185240710) (lf 92370185240710)) (lf 1908841) (lf 3624239132) (lf 112156226453558))) (node (node (node (lf 1646725) (lf 6845841494) (lf 1646725) (lf 1646725)) (lf 94905178124558541550665770) (lf 3211543) (lf 86866653462558)) (node (node (lf 810731505810817156) (lf 990876589946519566) (lf 810731505810817156) (lf 810731505810817156)) (lf 7047094345) (lf 3342687) (lf 123151745138732)) (node (node (lf 17044242358287) (lf 720660606935629850) (lf 17044242358287) (lf 17044242358287)) (lf 12691792317210438467608) (lf 98964972421172) (lf 7516831790)) (node (node (lf 11879653543) (lf 103366441533496) (lf 11879653543) (lf 11879653543)) (lf 811051) (lf 98959670804508) (lf 7516930102))) (node (node (node (lf 81000833945388945089052676) (lf 123152148201562) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 68723570860061) (lf 3375405) (lf 86867458834462)) (node (node (lf 3825475609) (lf 103363622961166) (lf 3825475609) (lf 3825475609)) (lf 44535388872717) (lf 3482023) (lf 102259816349740)) (node (node (lf 87971601760398) (lf 91270202834976) (lf 87971601760398) (lf 87971601760398)) (lf 6107619359) (lf 9060433998) (lf 1135030259721961518)) (node (node (lf 90673421238059478307651620) (lf 13959299134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 811091) (lf 102262634922012) (lf 1135009369000886330))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135009369000951866) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994319) (lf 14765555780) (lf 34637904994319) (lf 34637904994319)) (lf 8121131061) (lf 112158239719452)) (node (node (lf 112159850864772) (lf 138546787434586) (lf 112159850864772) (lf 112159850864772)) (lf 12685107381) (lf 3408175) (lf 1134993975837900830)) (node (node (lf 12416393367) (lf 108861181181966) (lf 12416393367) (lf 12416393367)) (lf 121510062301325) (lf 3408249) (lf 1135009369000722476)) (node (node (lf 10625473221738958618640) (lf 882793492458749984) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 6510288977) (lf 138547525812302) (lf 8053899310))) (node (node (node (lf 106501) (lf 112157031841868) (lf 106501) (lf 106501)) (lf 93091568025198314593337380) (lf 2072796) (lf 125351037190172)) (node (node (lf 5435957261) (lf 6789095450437302304780) (lf 5435957261) (lf 5435957261)) (lf 12349472928) (lf 3506491) (lf 1008893184392675358)) (node (node (lf 102815008776331) (lf 114359142055956) (lf 102815008776331) (lf 102815008776331)) (lf 62127843418185) (lf 9060335644) (lf 138546787336236)) (node (node (lf 1351717) (lf 14765293604) (lf 1351717) (lf 1351717)) (lf 57731139018789) (lf 86865042718748) (lf 1135006070466068532))) (node (node (node (lf 139269) (lf 8053801038) (lf 139269) (lf 139269)) (lf 1515577) (lf 3260685) (lf 837756396002181150)) (node (node (lf 1812111379) (lf 14765096972) (lf 1812111379) (lf 1812111379)) (lf 109964519030918) (lf 3211601) (lf 1008893185466564638)) (node (node (lf 1302559) (lf 103364159832086) (lf 1302559) (lf 1302559)) (lf 120960776175764) (lf 8925921326) (lf 102260353220654)) (node (node (lf 2751782949) (lf 101166881374256) (lf 2751782949) (lf 2751782949)) (lf 66527500754985) (lf 7516553244) (lf 7516831798))) (node (node (node (lf 1646745) (lf 123152819290198) (lf 1646745) (lf 1646745)) (lf 1540283) (lf 3162395) (lf 86868935163934)) (node (node (lf 711652314142883974) (lf 87970459942926) (lf 711652314142883974) (lf 711652314142883974)) (lf 15638012103) (lf 3424615) (lf 98961818288172)) (node (node (lf 4228112411) (lf 101165404979226) (lf 4228112411) (lf 4228112411)) (lf 12765696388194831515674) (lf 9060335670) (lf 6845808686)) (node (node (lf 15637749925) (lf 118759604551736) (lf 15637749925) (lf 15637749925)) (lf 7584194637) (lf 5771804700) (lf 1135030259721961526)))) (node (node (node (node (lf 1597573) (lf 102262635184186) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 14765572166) (lf 1450033) (lf 1450033)) (lf 1693419988130267224) (lf 125351037091868)) (node (node (lf 81605370651179753903570950) (lf 123152819339360) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 138551150198964) (lf 3309873) (lf 837756398149779486)) (node (node (lf 14563877013) (lf 990874391325884436) (lf 14563877013) (lf 14563877013)) (lf 120960239378572) (lf 3187075) (lf 5772001324)) (node (node (lf 10625756950164884619280) (lf 107762877497376) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 123709890961617) (lf 9060679766) (lf 9297996781644673400884))) (node (node (node (lf 1155205) (lf 112157031874636) (lf 1155205) (lf 1155205)) (lf 103915996881045) (lf 3416479) (lf 138546787336220)) (node (node (lf 9731956877) (lf 87970325725196) (lf 9731956877) (lf 9731956877)) (lf 1613893) (lf 3178821) (lf 1134993975838097438)) (node (node (lf 102264984453258) (lf 5903651740395191353366) (lf 102264984453258) (lf 102264984453258)) (lf 123159329734856) (lf 9060679708) (lf 125351171489836)) (node (node (lf 88255274414891845003001860) (lf 96768163708966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15571132580) (lf 1008893184392282140) (lf 98964100481076))) (node (node (node (lf 79791760605869320014184452) (lf 123152819290190) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 94300641405253634983526424) (lf 3260687) (lf 1008893184392396830)) (node (node (lf 10403111059) (lf 5903633721598635327502) (lf 10403111059) (lf 10403111059)) (lf 5436416071) (lf 3211609) (lf 86869472493598)) (node (node (lf 2214846491) (lf 10066837526) (lf 2214846491) (lf 2214846491)) (lf 48934106587207) (lf 9060401198) (lf 112155421147182)) (node (node (lf 3288670245) (lf 107763951239216) (lf 3288670245) (lf 3288670245)) (lf 15638233256) (lf 5771739164) (lf 123151745466422))) (node (node (node (lf 1812045835) (lf 125352379449430) (lf 1812045835) (lf 1812045835)) (lf 1532058) (lf 3178785) (lf 810734800385507358)) (node (node (lf 1677910037) (lf 91268994875406) (lf 1677910037) (lf 1677910037)) (lf 14564335817) (lf 3391851) (lf 102258474139692)) (node (node (lf 4228112399) (lf 114359544709146) (lf 4228112399) (lf 4228112399)) (lf 138553499295948) (lf 8926462006) (lf 123151745499182)) (node (node (lf 3154485291) (lf 108864268189756) (lf 3154485291) (lf 3154485291)) (lf 8389500973) (lf 8053506076) (lf 8265060181606887161914)))) (node (node (node (node (lf 1597575) (lf 102262635364410) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 127557308317776) (lf 3691421747) (lf 3691421747)) (lf 1007707) (lf 138546787237916)) (node (node (lf 86871016292486) (lf 8053981286) (lf 86871016292486) (lf 86871016292486)) (lf 34638307647519) (lf 3178809) (lf 9297996769550045495326)) (node (node (lf 1269787) (lf 90169885884436) (lf 1269787) (lf 1269787)) (lf 5436465167) (lf 3416479) (lf 123151745466412)) (node (node (lf 123705863954577) (lf 118757993938976) (lf 123705863954577) (lf 123705863954577)) (lf 1013430876934635680) (lf 125353252028516) (lf 98961818501172))) (node (node (node (lf 122887) (lf 1008918474234003532) (lf 122887) (lf 122887)) (lf 101167217803412) (lf 3178761) (lf 125352379449372)) (node (node (lf 10805715085) (lf 7674638245168773726220) (lf 10805715085) (lf 10805715085)) (lf 15369576645) (lf 3342661) (lf 86869472362526)) (node (node (lf 15944730714125) (lf 990879889018322966) (lf 15944730714125) (lf 15944730714125)) (lf 123159329702032) (lf 86870479126558) (lf 138546787581996)) (node (node (lf 1026919682362613892) (lf 936839987327385638) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1612345848116297798) (lf 86869471903772) (lf 1008908577555300406))) (node (node (node (lf 1187973) (lf 138546787516494) (lf 1187973) (lf 1187973)) (lf 101716906541208) (lf 3227925) (lf 1134993975837818910)) (node (node (lf 10182836929063844724740) (lf 82472901722126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 5973286981) (lf 3359067) (lf 5234868268)) (node (node (lf 34636831121423) (lf 118757322850326) (lf 34636831121423) (lf 34636831121423)) (lf 5839052823) (lf 8926314542) (lf 5772001326)) (node (node (lf 7046832169) (lf 118759067680816) (lf 7046832169) (lf 7046832169)) (lf 893027) (lf 7516569628) (lf 138546787303478))) (node (node (node (lf 10403045515) (lf 8053981270) (lf 10403045515) (lf 10403045515)) (lf 68723570860085) (lf 3195173) (lf 918821190502891550)) (node (node (lf 2214797333) (lf 8560117990604973473806) (lf 2214797333) (lf 2214797333)) (lf 6107537483) (lf 3375473) (lf 125351036895276)) (node (node (lf 87421577519247) (lf 738678303980027936) (lf 87421577519247) (lf 87421577519247)) (lf 6510272591) (lf 102263507845178) (lf 138546787336238)) (node (node (lf 26941055082509) (lf 127555966140476) (lf 26941055082509) (lf 26941055082509)) (lf 1657386792527921200) (lf 102260621656092) (lf 102261427126330)))) (node (node (node (node (lf 1335443) (lf 1026932871938031692) (lf 1335443) (lf 1335443)) (lf 33538930286629) (lf 14020088513050675347516) (lf 7516897308)) (node (node (lf 3288473615) (lf 81373255860236) (lf 3288473615) (lf 3288473615)) (lf 12416589985) (lf 3359035) (lf 918821192247902238)) (node (node (lf 50031738740763) (lf 103364025614356) (lf 50031738740763) (lf 50031738740763)) (lf 53331750412365) (lf 3383707) (lf 138546787303468)) (node (node (lf 1008894837821472912) (lf 96768029491236) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1013430876934635680) (lf 138547391594598) (lf 98962087002164))) (node (node (node (lf 1171591) (lf 8053768270) (lf 1171591) (lf 1171591)) (lf 34638441930775) (lf 3293449) (lf 138546787581980)) (node (node (lf 14027071633) (lf 103363488743436) (lf 14027071633) (lf 14027071633)) (lf 98530627489893313900199942) (lf 3342663) (lf 86868935524382)) (node (node (lf 33537319477269) (lf 91269531746326) (lf 33537319477269) (lf 33537319477269)) (lf 14832836757) (lf 125353251864620) (lf 6040240174)) (node (node (lf 92370185240710) (lf 8560226090190170095654) (lf 92370185240710) (lf 92370185240710)) (lf 62129454243941) (lf 102258474057756) (lf 5772001334))) (node (node (node (lf 1253521) (lf 7516930134) (lf 1253521) (lf 1253521)) (lf 94905178124558541550665754) (lf 3227927) (lf 86867190333470)) (node (node (lf 1237015) (lf 84671925010446) (lf 1237015) (lf 1237015)) (lf 7047159881) (lf 3514795) (lf 125351036829740)) (node (node (lf 34636696870935) (lf 990879889286758426) (lf 34636696870935) (lf 34636696870935)) (lf 12691900403601495359512) (lf 98964972814388) (lf 8053702702)) (node (node (lf 12416524455) (lf 936849882932035640) (lf 12416524455) (lf 12416524455)) (lf 614443) (lf 837768490630152220) (lf 8053801014))) (node (node (node (lf 81000834017446539126980612) (lf 123152819290202) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 33538661785629) (lf 3391789) (lf 1008893184392478750)) (node (node (lf 5972959257) (lf 120955809021966) (lf 5972959257) (lf 5972959257)) (lf 12249124497688531386380) (lf 3359091) (lf 102260621656108)) (node (node (lf 87421510402190) (lf 7674638256163890004000) (lf 87421510402190) (lf 87421510402190)) (lf 6107553823) (lf 9060532302) (lf 125351171489838)) (node (node (lf 90673421238059478307651596) (lf 14496235582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 679987) (lf 1135009369000722460) (lf 1008908577555529786))))))
set_option maxRecDepth 524288 in
private def p15623 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1192561c3d5158301941b24abf80be0d924abc35712ad2af608983648eb32af41b883770eb12af63b183730ead2aee0348061066d14060678500890b0f942424ab98716275255bc0c501a92ad603a8082956701b4047807d14be112a558c0d31546038a557c073015e0242242c48508390bb601a82ec955b01c404742c585c20b12555c28507de108a554c0b7010d2a9e08280ea954b02c404a4aa388aa1172550c07502512a7e0578086953b085c5464a9b863e20a254cc1d308792a5e2018420888f111c22c430185ee0c0254ac43d09a60d7a549c21708012a461468428841b022c17a820d08660f82547c3ef0839039e08180e6951b0e8c2004a8b8506102c21045158a2a061a544c10901d51d3614b82930e992a1e149811f12d52a1605b830c83bf077c0e04a8380c201940cf4a818232097a53fc1f104c129f61f58409083929ee236814494e70a1c1334a5b8292253a341c7c70fba0dfc3414a3f856212dc0274a3394a2103c282c4bd0a09287e2178506884b0bd421246e3820e039a28fc4050782104223dc1ed07a9025e03b8096842710e423d82128a2f01dc0484511830a1b8a287c3ed08390ae615c83ac8a1707cc13e841f0a13294c1304503816a025227ec36d084d13ee05f819e884b10540f9827d084913d6473815311ad06060c082a689e7033c07344f186b6103a271c1eb07a91386059809487af10541eb43dd85ee0f721ddc21107750ea601c8a3e83d307a452d426585220992086c10d1465098620c826087430e841d440d38052034a1dbc3a3076d06be01581ae856300b415842b3805a0aca03fc02700fd01f6013807c81c700e407140e580720392070c03901c1035e01480d6811b00dc046408f806e023a0ddc03b0375036601480d8856b00b415a40d58052035226fc419143d0b0601e82c0857f00f415f43b987460ee223fc51708fd137628b84e0897b147c27144b589ea12d2223c4f5088d113e27a844e896713d425e44ad8a0612ca22bc50308ad125625684948987137c261446d89be11b226dc4fd09e1135627e84fa8997142c28444918a161242255c4ab09b912de25584b6897f12ac26a44b18956132a247c4ab097d11ee26d848e88f3136c23d40078a22001a234c511096111062888468887f143c23c43e189e60f82027c441009d10e621f804e886f10e4027442d886e013a003c42d000d097620c825c84bf106412f42638832098a20ec4150839108e20a842286cf105c1b343ab87420eaa280c0410a010b1602282c489db010427641b383b606ca0dfc031037d28e60188a38944f01d404041c38086070a161c04505850b2602282c88383010c0e04085805e021206ec03101b9024e01f8092812f00fc04b40e9808203a2076c04101d903ae02080ea812b00fc04a4091807e0242041c02f0105021e017808681cf010407341b1806606c20dbc033036d06d601981b4857700d415d48b1882a289a0fcc41514e507d60fc81f5116129e619e89d894ef06e41e289c294eb276c4eb840d138d29ce20b8419102129c64818205137529be4b281331171257e4af893702ba238a27fc41509fd127e1d181b9077110d621a849e94db12241054a6b88120fac20fc415083d120627e8480884310542104a69922a22bc09b896089ff13fc24f4a59883207cc148825c8917122c252443b8a0610ec02741ad809e29640d64a63899a116e287845a94b7044452d445f94c6117a267c4cf08ab144422a4a3f818a038a280c10901cd110e51f84428927142c24944018a16140420044d18a061342533c46f0893143c2244a6583121344531c50308e5298627484a494bf14442214a5d8226296e05e806a94b311dc21c4a5789a2140c264412d816a01aa095c12d003204aa1eec419023a0f72254c4ad095113a627e84e894ab106410d829304b9294e19a8512948b0e8c5224a51857a0eda527c07702510bb6176806a88cf143c233451588ea10f621e804e8933140c24c449d83ce0f5223ec4db093910d621a847c89e313c41f0442f885e1452526c2b90615135e28f84d69497018c033819e89db033c0764425884a0f84289851f09d9120e26184df090513e61b1806a8983008409444a189fa1302246c3e906420bd403d82fe890b0fdc218c5150a2e13e21ddc3e9148e0fdc242851f09ed0c661d184a1094a10bc218848709ca13c410683bb06320f82219c4330919122624484e78a16139a524c1f30415291e0f78211041513be27783e0948b0af41dd426583e6086c1324a4386d6109a245c4fd091506f602181bc887b13d421e42c5855a0b12520c455147f14442384a3d8146061a0d9c1a50365008e02180229477010c0ef806a9473033406e42c783aa09320dfc0cd021a0372011c1bf00460b1a51bc04505ce01aa51ac99b07e62652519c0cd045a0372040c02f010128c614f89cc88ef144423b4a2f83b6010c0d281be945b010c0ee81c08973143c25c44ff886a144c21243dd84c60ffc1b343d985e201aa1ebc3d7084a144c21a849f09fe09741ee840087af0f5c1ec840104ba140428584a2866b147c24f432f865e018c19a4289851210a2515c45f0a061132514c2b90765289e20583ef0502107a512c5170941288e17683d49443112428784c489df145c2774a1f8436098a371c07b02890f3e0f981f10dc50f361e68069079d) (q (ReplayFast.packedGroup 6 0x9e437d4261852a0982599c3bf0d9d0306060833295b30a1c134480b87ca0f1456c441d87ca0ee456a841c90030bc459947f78fee20041bd880a86030cf418642ff85ee0fc403d82ff05aa0c025bac10b147109b6042826c916b0f040dc88b4835722c414081ab172a14620a2c11d16ea0e2c0a24b5183b22d4258dc09f16352e96179847a97472e0c059817c94c329645308b8e831b086c0c68a58974303a400c8092863306e418c45bb80ce2e8213bc2770b752be61488666950304645408af90a212e8602f833294a7294c52c4a8184360a4c5404af5864a0fd252cc21b14b12ac60628ab089f303d457a42b7869a0d2415b84f896b7101c5ad44dd880a137240fc3250652207a3c8c3290f212e7e175834c973b0f145284b6b823a2daa1edc11d07b529ee53d84a69737018402f8256973304ec4574ad784fe07bc10881fe84bb07cc13c807b0422097421a8ad687770f140dc83ba8d77047435d42a9845a0aa25cbc4ff04b92e56248822697270c3c18882e9066d083614b83a30419141e02f82148947146454544938222067a0c6c1b90946124c122418b831601240c64265878a0994530849e841b06e410643a18792141c1d04b9183c207025c7c1b907712e3603a8b3a9717083c12382a68e170fa41f3870a970f117c07242f585ea13ba284c509084122361e4888c961307745844795970e1e525c4c9f313ee10344ee4b878f5a0c843cd4b85806600c411c4b8382fa05e403b809297032664495813d118d2dfe47e816b128d2df601a803307652dee16e843a884b0fb42124b798a3210825bbc44102412dd617b82fe96e706e452343b9878a0ee2578c06f014604cc5784b71818e034a5b7c3c5082110061b383df04c10f6e1b383db080124de566817a83ff01ec1f881fe91c7238c0b5893696db0f141fb4b6b85ee0d9a260c0b9010d007600e84c08963013c258832a89ef02ec51344bd897a13da5b4c041007e05f25b3cb6104dd2b8657083d507592d96031806107aa06c41d74ad787d207fa511c3af14460eca1eec2f707c2136c25484d907b9021603a808482072b5c0758103046929b60dc8a6d16bd2d8e1e0849e96c3006c00f812896bf0efc24f4b5d848e0a825adc24908212c2e07b8b0a947f0b3451f424f81e6093a25ac2d109692d460808b509633057458c4b1b80e22c6a073c0cb01cd2b0e1798ac2962303e45884b1d81422c72459c0a111652c4e07a8b1280ff028403f4b0981662c22559c09b15652d6607a8ac896af0b9c1614b2182262c825aac1e103790e861f183a0875303bc1d4426588320992086c0310219008e01b8022836700cc0d944cf81f6133a25ac0f505560d5415984b506bd2d4e05d808696a310341284a3d8172289a510ca210655110e2218a3c969f02ec1838ab487b302d404941eb83d60f6219cc0bf06712d1605d8b44968302d419843f988620fe258ccb1901922d02000c44908b6023c00080e0957f018c55f4b4d816e289a5a5c12308ce114a581c0c516052c8e16a82ab06262c8a55bc0ef156d093e1278b0d01c128a651483cc8347068c0dd4b49805a0b5421e4af195e201f25a3c2e500d52c760388b1c968b0c140414475887a11d40c44afd81762bf25a1c21d04992d0651580e0967f00640404b3d88be063a59dc0b701052ce605b8080966f0c141984b3580de01f2599c1ed00d52cc607981d901c20944586c47d08c52c0e0778b0d16052cbe04d82fd062e2aca596c17109e52cae036809b011d2ca617282c2832311c40c84b27819e03a2592c1770a012c8e1ab82be898b0cac26484c5095a11241588003011d2c86177839506c928fe01e82ab147d18f60aa863c958f03dc5634b1f845606fa459c31702b2023a046c2090119076e0ed88b2963b0c540474b1b82ba08140464b1982ba2ab224dc029093501fe03682fd00fd2c5e16682ab057e0ac423484ba962b100c20f4b1386aa038a588c0c70446034a580c1cb160110e621c847d04992a6601580f500720b7c54c44cf81aa133c1ae4b0f847e09320d7c1c7034606ba586caa301a92c2e0c48a4101a90f6606083d8961306f400d8092960f00b416b843c960b03bc581c0c501c12c0611e824c893710f422c80d484a710f4206849b04a52bfe05a807315fb0c1c0414afb88c2038a57cc46d094d2bde07a835315eb038c531835c8c6b0f141e4863495e7026c21e44d38206134a578c443031118f607880e28c6f18dc31e83bf0c752bbe05d8330804700e401188d695db042407444d381960372011c03b11de00f4483802309a600f4576890695d3032c07444d380d2019c57444b5896a134a576c0e915d700841614ae9807623bc0de801f01d12b9e239818e8047019c032802295cb032c08180e8916706940d848a19166090c4504ae382160372570c3b303ce0eb23a7c329064a1d3a1d0c40507412a1605f8a8495bf02c428b4add808200fc0bf446b889e11aa528c3a314a12b6e1ad8ad9883a287c2074a3387460f145194ad7820e03aa56ac4bd0a252b4e28d84d507e913761e4840e875713741d5450789ba103a282c40f0a0a0eda215c36b0855108e1f2842287430f241d044dd89ba141a568c27d08452b3e1f2841c959b01cc05780809597123c2284ac9818a035a097c01f003604ba0dbc469056a0e940db4ac7818e04c406a4ac5891e) (ReplayFast.packedGroup 6 0x10c0f0806a801f0844007458d8ef60c843ad443586520c7c30943a78c66180c190860c83f710d426f41b383f60e9c0d9406380c601a410a45818c8e1bfc08d85be8af325944b783f312e90ede13c83b682cf059c0b689348a1b0e2c1c48a12828b11b40a244e793160e9c4c3414580f60fc40a243b783e20fc41ee41b38dee1ccc36f872f03721cc41e683c5171e270c27481df036614345ad86eb14e608cc381827114c10d3e27384cb151a0edc1a7840e824b049413444138492104a1a4cb9f069115de037813b0241117e11f818f08be15522bac153047e03922b8c2a103c608ca2b7c2e31681097e1ff825e8adb2ddc2254509823a14222b5c195032601aa1fbc21107ed15a606e801f0361159605d83328ac70ba4199426184fa0982096c15f01e608fc2aa8b0d058d0026004812c8ac300243d742b780120ada0f5c00903d5157e0048a5c83d300240f4455d801228ea2adc009146d01ae004806a8ab31bf4389827d0b81155e45f81f7134113d627a816902ae24ea2aac0f301c100ce16d803288ff044c23f448588061212282c4050a0906ae20581aa8a97041450f45478816160220ec40308390636148818c8a8b0b345ca403185ca00c20d1c1c70345150e13c8a80874310141d04541880e2a4a29fc02d147d0fbe459838b14ce0fba29dc17101cd000e0b580ef018a0d5c0018afa80670e1c019416f8a7626340b788e68a77056c0ac89028a1309f428442618232098229cc95902ba242a290c14b11a9147e532835c8a3b01cc59d44b38012200223fca4b06c910be0138b46882305240714003889e12cc0478003057d102607c822304990ace15582cd05650fbe0ac818887a7009c04d842c868f2d1457e834687a307bc1088a4708fe07fa1dfc06300c20f521d2c0a3166909461ad84dc847309440fecb0d01c9017610382051371016e47888eb040623fa02cc3e903de08440fe4057923e04f445f403581ea038a019c0fb06a605ac1ae8a63075100c65758aec805f04dc588400d847e2c12005caa909820a92004c00900ae2ea45c2829900b600340de8035074a00c4017803300ba0f4c005821b0a9615dc29d87f7078206e445a899d03ee26b2005c035001215bc5d48b850ad6091c138800b08120fac28f4057801600d420483bf00ae151c29c84850ad9015e02c800b047209ec02b423980ae016411c800a877f0164005803508120fac2ac856f03e60a445cb827b0a81015e02c8035001629ac2898335077e14642658057048e102452c855708210efe2ac8a590add016602c800b14fa00d202cc0310aca15dc2a580350a3613a45b187f680af2ea40044035806200cc01a8057076615d202bc059001600cc01a8057076614fc13d856914b212a428e8597162a002a11cc27d0a41016601980350766155202bc00b006600d41d983ee806308e4004400f83de09e40ff843514b1002e02c8b7d0b4201642ad854300b2166402c855b001208e42bc857103e60a44536859e8013151402c80310066002c1df8057001e00242ad83e50ab224b444089a880af00cc01a83b080130efc006805b037a015c00443bf80b601741ea4057940608244e1400f8016164c2ce83bf0b2d0026004805701262404006805b037a002402b80930a8a00c401988ed11d2232c1018225044623cc47d829911ed002e0058b7d0b2a2ed439a400b80b216845be859507d60034004800b001e009402d805d05860f442cd858d0a8a102c018803314a20af42728923134610bc112841e8a8b15842a2800d00b601740de855f0ac60f5453b855c86cf0cec1b345578782155a579c9c9117207ec4cf420b83e6082a2c9cbb50b25016602c836b15e52ed61e483c10b350f7620b83dc8a8708442a14bb3826e25925d8c329142508e60188033050e08e229dc2870a752ebe18d8ab2975b04cc098889e844f092410b82268b270f142c9488188060894111888080b30164018803500ba0d941a548cf82c2233a579c031006a0d321f7c3eb07de14fa56dc40315b517de013803715e517ce2f983730bed2eae1ab80e2962f0d5c58b4b5d8216067a025c25b0bc50126024804b16ba038a5cac2ab057d2d7623084b3057d062e563845508e2062a223c0a3158e111c59a419185a610f206cc0d908aa0642515ca2b16092d1e21b8a5f166b04cc59a488586f6221252bc2db0656295c1ae4ab1819213e253fc0ef156129ee0828b2c9493044c0cf4a45816e067a50fc171033d11ae23581228a93090c2a449a5821e0bbc1b248b181760c1c04341bb839609040dd489b87820efc39a489787ee10c4245451f883e287c28f4881972a1042243c0a301ee04f40c3412d85de04b223fc47f090d21de4cc838b142921a64ea89a503ee230a42ac3bd075d205e1f68403078a2b4c287480b92120c6c50547e98806202a2c0c283091500962c1858100491ebe0228b468f1309e403d8a7b04f229fa28bc51704d51cd644b87890fd2215443b81b9148a13942758a25085e10cc24a8245102e0a24539889b0f5e22c439a42458522086c5248a59048a083c1388b5c90a32204428837b10d113fe27f826284c307cc130448b87ca107a105c29114b206e4245820a975300cc01882368f9b1efc1bf87cc8a0b0af42824ba7939e0e9c4cf4adf82e62b7a5caca1f162912161e48211090914161e085048df7))) (q (q (ReplayFast.packedGroup 6 0xd241578abd02560d2427186fd07421c4c1d786cb03c6149c15b414986660e6a02dc05b08f6016c06c835903ee25dc19e814911e2025c1d68880845324ec0b588e683ef016c06c8359054a0a9c08a834906ca0e6c199850300c22e6c14382290256288c446405b859203641ac8b21154a11fc1c8836111da12745d2842707aa07842c6805b0e260e043d788690de1016e02d89d9118e269c0fb86d68b1b016c474866b0fd219922bcc2ef018114161cd83610181052647885ad114622ac0a4892f0af1101635786ad0fd21aa21d5c0a5014e275206cc0d907560a9420282a308f62e8c4bb8115164e16321d5c0d90852044c0cc836506de0d2202bc057130903661d5847b080a25dc2c68907170605f45d1806101322afc2cb85ad11e2228c1c28505043a03622c6c14702f205ec08480e90032030c0498099157e02cc1c285ad11e22c2c4514405869210144838b83116e05f2202c17902f6249c20243ab85920d640898b21053a0a6c0cc836511d624cc2d6881f05d60d241d681c106de180409b857902e22b7c14685ad0dfa16341d582230f2123c647888a2929b29a45d6894d1225249e1cd88c3816a0cca45bc0b50c1f0e6c55f43a18dfa1c4c36586150742183a37ec8b712aa230c4938a0b0dfa24221cac391072a0c3a44fc141027e227a4bbc38f065d18de47181550c6d24b616c82d3140923ce1c888ec8d9725cc4958137118d0fae1f586cb1192266c09e892c91e324cc09e85ac88f70bcc271847a919f228c46788f307e623c24bacb03123525be09e88b891e323c44ca484b9332231c50a884b125510d615c843492db0ae429c48e585e60f540f38a28911b1dec35384348b6304c409f896880bb228c2bc805d026223921f5c88d0b620fac2dc495f83ea168a4adc137027222fa4a6c13d11510c061808b929293256c4a083f312a9250e1f98a028f2b02fc05b8794927f090c12089e2919b253c49f823d12891e563ca8a848a7324f429c89728e9f08cc06e4149914615e40a4874f119a0fcc4ad4925924a258449d815f131924f63658a1c926722e446483f3118524c619f88ec924b24944b58153126924960a68a5a8b5b16b448d447b88f60a9a2d6c92d07e6249a2d5c5a90b5a0dec2d5490f958623b650a89d907e62872472c91b07e624b2466c8ed12c920ce4b689250262264a301c8cd1301148641986030a42257a353c92b133204c44b9405d8af2228c098892680b7017402d86a71395233648d813112c9228e51a8980911b16c444683c90b6d22362db85af0b562b6c2dc4881886a18d43664237945e08da300c6350c011b3647286cc8f2b0cf418746a7841226aa34cc6990f2a0c84353484b827a0e9a419c6031265141608a82568757233444083ab0a09207e0348ac0830b06143654637914604f4487405d80ba016a300c3a70ba224c44e94505903e212c40f8321106510d62d985b10b5616a428285b6874f0e9c21a83250c0118d631a863685930b941644185830a223226ec131125d1016084834906c90f8e593817c87570f8c20283ab09b924e619287c891ef007c0e14881910221422c6c8cd0b1a27844e2820711ed24c64fd8203137d24be46a892394822b1a483c109164d22b607c849a89170f94569840b09151276179849c915722ac45647958d321a723c8c795064a1e42472c15b02aa2532455c0a9115522b645580ad014a22b2366c8e5124624e2365c9070d9a0f14365492382d2262a3d7c7af13be252412089b68f5f1ebc4a1823d12791ebe11f824313611dee3d7877a920f0f24599490180c6141c1b2404986ae0324024418781e22e1c0c348ff818e2c2a273c4e712ed23ee02181dd00d522965958aad114923ce4c088f502a22502476c9810292250227ac4f5120626340a8894e84a7076412948cd91da223644688509003010c03547af8f5e20040ab81531199093e064824e916f22dc50b82d3141522de16e82cf142122ae45580a3015622da455c8ab014e25fa34cc329064a1a62478c90902a22552446c3c5111923b644083c9103d036607b80d891d70bcc1b248e98ebe1dd41bf8668912f0f9420188968e9f25bc4ca814912a916363a7858d0ea90b8602282e100d52376064816115ed236600c80e891ab03dc0c348cf92b605444864191807a0642129c2df04a504b6064812c837700140dd457187522a8c55b454582120d92222c2550ae1093e11f824e862b0c5458e8acb0a890c7e053842d087611242228b2b063e01f2465c9b30392271a45ac1d916f522ce077823f001a2c3412648818e6a0ca41928820900324c44ae815111b51ebe0a7877a80070c6c001477b8ef60594467477b91b205ac4974733859e0c4c00146fd86361bf2398ca15118e0bf4503472f91ea0c544e84713862e0c4c483455783a207544cf41f595e607d42ab45d3976622e2173c1b908390b161e682e7058a2b822e8c5d10ba60dc42e744b3822202fc2594703819a2a82004c03f00111bf604d80028def0b6c55846eb860a2d4a36fc0bb05d22cda31ec0c50c791aee34182490e69141e03285068c07037c4af814902a223722fcc96f071625822d0c11d0d25167e37883710de51676108820a8b37166c2d786bb0d21166e2cd85f9023620222cdc119023e18922ccc119030a1e222cbc0b101660a9a2cacadd02fe05e4058806a8b27) (ReplayFast.packedGroup 6 0x47412e837b0f8609943ad425d8ef21f8c27e8291043620d412e872884bf202443f887d10860e8c42885cb09ca106427e87210e1620b40f882f48407097c20041f983f221441018867112621fc447836714e61eb21b3c3a3082a0cec3f285410945080e428820311220f1439687e70efa0d3e5c784bd0619080e428820303f108ee5b7823b069d080e1018a730bfd080e2a3851b0a3213a4265859707be0f145ad41f983f220543f384270efa21444498a61112107e6428840303f209f4409874b04062b3a0fcc851080607e4409874b07ca107c101c51b09d21edc5c787f683f321440fc885108060f9420f851b0a26135426b833506ce18041ff821b023a1d0420087e3040610722cbc5cb10ca0dec42644ff897a0fd21efc7cf07be1f0a101c20316d90f7e5ce87e286cf180408e859709fe1d941ef83668c031dbc52c87d88b2f07cc52c85968bff1e843d4837b0f350fe61fc87fe835709240d545e18142288455645d393e60d4c4a345cb90b621f45ce88428b5b0cec5b5459789fe04743ec458d878a225a1fcc80906f61fd20fcc1f910ce224c409887f080609f41fc833b111e2a345bc4579923e261409889688aeb29bc4c0413f827e27d22b2c9850b62247c29cc33f13e90f8e1f1817a8a4f213c433837b10fd05260a489cc825b28044ac89e913b204b44b941d581362c620a5c14b1565072e0e581d5135d1436033805f066d1416293850d0a09149e28689968a170e244b04505870e2652069c0fb01a5138e0638b4b16e111ee4b088e702c6263221ac23f0aa910be06284f8884f109c142827d0e01109e3968279102909ce2ff85e104e6172a09fc999027e24aa129c10104a5108e14286e4850309ec14085de882326641c48a188813100c2854405849206321fcc21b0fc90fde11f891c87df0f941fc842287d7059447042238446267a103ca710406081c47743d3938e250448d88b313990efe49088c1026e25aa0afc5d3123505760ae83bf02be058c46b43bf91be05a449a415d9206253c0ae896a869301c41a442c185560b3416043a192de246a1cac63d08b611bc243430b81920c2a1a6c0b714910d2605583ee8623077c041430f81e215d2186c3e907ed0c2e078841086030f9457a42b7806e0f4a157c1d108110aa60778ac88467042c5224229814610ba0fbc999029e25ca0c2c8e302b605544a54149928627f206cc15902aa234205cc0bf066d02564e68941047e271a042c31313a1020e517823280bb049456c80dc80b72664463813312e5002e005805d15ca016c04181f7010a1c0c05c82b9155e0cfc0a440858016016c041833f0a0a2402041c05d00160cfc1a0805b16420c2c260405d80ba002c19f834100b6020c18885048107240402d405d80160d0419f8b210592043c5748731142a25645078a0706262c5a02dc05b0106002c381805d0106002c472833f00b62abc073896c80bb002c19f808300ba025447682ef0ac90176041800b067e2c8402e8aa880b7020c0058acd15ca05f4590808300160cfc1a0830b00162b94566805a8107002c19f83410622002c041833f0682043c04282ef164200c4199809500c203620a4c77b12790366073814901b214e20a4c3b102920aa42b44149876208bc2b4408580160d0404289310015036651c8a73025502561798ac3077e0522041c00b067e0d045728085055e05f45c180830c1d02161798ae10799020e188803185de230a005c0310016020c0058031021202dc59f80e881072a24483893680bb2394476400b80620364005805d155e061404a808300620c1c06c8aaf0109061651e877a81730bcc27140958062130402e4083810600c402e800b01b2138451e8520810700c402e8a3d0106036400588e5056d020e02e803101722ad406c800b00ba15e41cd8699106616aa02ec00b01b200c402e809504522abc3bd88cf00ea23941df8082812b0c0417780310016025406c82c9155e0ccc47283050309017618680d900622abc114805d010b0b241ac836d061d0176018808500ba00c2187c0bb080901760438031061a08a400580d9077e01742d5430d8062002c04a8a27060200c4005809505de0ccc47280d9056f0d6415b430180160e6c48742b78d4e10d2114c30712ed002e1148b2101b200c423f839100162394526829d04ce04ac557853880170a7400542298452239459080d911e611fa157cb2111d908a6554803081b300c406c81f7959a05f20c2c92b143a26644ec890b12b2283c49680a9000503660188acd169a05fa05dc713101502b605080ad11e9025655f80bb0735016e05b8ab502fd00c604a8a89012a042407480190062051c02d88e505f60ae406c818506d20e6c196809303ed061602d809502120d9417782eb0619036659083950f2a0c0204ac05b055e036447284fd05720da455f847f012a0fac3668229030a18d2157c0d9055e0c3c15b850307350c3e157805b11ca0ae406c83591702220215bc05b157e2e4a157c05b16420c3a06cc05b01b205f45c18abf016a0a961b4839a83ef2e0431a890d11922ebc50840d980b62c840cc81950601016e06c8a8901b2016c0fb82a5120215e427082c906b20dac1b084e30dfa1c4c27a8404854b07dc02d85790736212a0fbc05b01b2044c05e81f70722067a0fbc05b053a099c05e857901b213841648359069a)) (q (ReplayFast.packedGroup 6 0x2d6241843080cf0e740338281016a0f645c1801902b203a2140c3e302b30da42dd407780ee0f62033c06702b20e7428181f306d20a02141c8170c3907ce2dc85b30b4e16d42db82e70b4903062ed85d70b9e175411d85cc80cf04ac1ce836914e6019c19980c107b9019e0318067054d05660ac839d0a0607cc09582830ef6039c140830712990a062dd828085071b0c369866b0d2e1b4436a851f04ca1a1a140c0eb0ef507ce1b481f282b30e741b485030b7607cc095815883e716ec539826f16ce007451c834b05d2158c5b282ba82b303ac3bd841d09860be40f984030506144c26b837b02b21a3432f869b07fa10920f9c4150e6a0f9436782810cd21a541d184d903e6136a28fc11b023a1a5a287c6ab06f61ad2261c6ab0d521ab4352823b0cf11076358867d07d71af435f823b0d810a0e567850f0d410a0635186950d8216b435b41578502055c32b428185ea0a0a13bc28104ee16fa11dc403159e14642658415078a08ec20e41598d361a345b586b0829b05340ac83eb12b905660a7815911b505460788150828b09e40a2415381e2054a0a5c13302950c7e01b831e88bf03fc28f4145898605120a9c15308bd094e10e8252831f05d4073415182a2063a2cec5570871165e55182a88603100c18044d1919a08fc268447b852e0a543db42c7858e1d34341440d881a265a163c68315f21a4a13fc1fd058d072e0e588ca82af09fc339414d88f6055c0a688de89832aa404384c107b9085605e821485070a0c14286428af30b8c0d84541823a1a52245c9bb127e253a218c579091610c448a406780ce01a412b45098d7619c20d8c30715dd006e00d81b08437142434a4135826a086a13ac27f04ea1c12284c11d0d81139e05b849287e70e1c4f841cd87e6284a0c8c1cd0321134e1c389e489a3090c4d94135826a2e644b04135826a050445444bd9306259c09988ba894702ac5a44483969e120a245c5b102722582241c057113e22bc0a18914827b04f44944431826a244a0d5c1ab0e710fce1f98a1a884f006459c44238e4a08443ba4207840e27344d7820911e907ee13c81fa862b274447a89cf062a2592111c3d30446246a209cacd129910364b88133118908e6206823887ff08fc2068b3087f70bf452b43f9847a0aba11cc23f04710d3e05a83ee8127070c0e0801b00c2024a18cc4d115cd07fe0ff8319069d0fd618b8904842f0f141e4877e83571e2c3a187810dc2085c0d543ef85c60cda1efc37b0f390f6e4c584e7131225ec1da889485eb0bd41ef43b790c20dcc41f432986e6217a17ac3db09fa0fbc1ed828905ea20a442f880310e21c6c1d183b685eb0f6c1f7828906520e14197889d05ea206c41c87f3076e1c3a17ac3ef06e61e7c38a882305ea1d8a194c3f510360ca441e43f5864a2a6a1f7c3df06ee0f6c27e83df07de0d6c1b8881d070a2114197800b17610fbe1b8884687bf00c414483db820e0f7c1ed879706e61e7a180c3c5159e10c418043db820e0ddc08383db07bf0f7c1f7810707ea0dcc43143f587be0fbc083837310be0a0c192848b10c20f1442e43ef908220f441f8283152e1464265883b078a2d6c3df43df820e0ddc1ef810706e221221efc40b020e2a2c28c84cb06e2211c1ad84130f810f6e1b8879886cf08441f7436390321cdc39a878d0fd6167444c434f84fa108a196c3db06c507fe18c81ff0f1d0c6613f827505061c1a111c223138d0a961e2834e824f069c42a410784be00c4539826f024e0c64137812703320a940cc832d07b22e0c1f18507020e0a9a18cc19906320d9c4838ba317060f765cd82a686cf0e741ec834b06ce0f8a1edc283050a1b9a1ebc8a111790d8e3d3827f0e3d0c662698a3900be2e0a101cba3054d00c612f820306d6066427e839907360d8c01883e285eb2b5c241848c8437261445f813312d107fe13a82790dd907ee0f881fb03fd080e101821b100e1ff41bd88108437086c42b83ff10f1086e10d887b10c61db443a82f50fad086e10d831907ae0f6c5ce84e509d62894219849506f61f840dc824487b70dec44343d786f6222a18cc8591092214c3e582f5823a099210dc77706f61d82101c25f0436080c401880508062b3c28d84e90e8e201417a88028407080c42f87350ed2100c0f987d305221422101c3e5001609f40cc839d063a0c6454b851b0a26135426b833507ea0f1442e87670fa20474148820286331dac43983d70fa90bd63fb8b8f0f65086e10d83f90fee0bd41ef8403173a2b5456742f58ff61d1417387b08437097c13e819906321cd420182f50436109c1eb837b0ee50f5e1058b8b0319086e10d827d108a1d7419d829107ad0bd617a87dc863309f400583e507320e7418e83190806107c28d851309aa0cd41fa83c507ba086c52c83db0ee10f763ed837b0f890c661f2827d082a12f4289841f07f6128c1ee888506f60c643ba43dd908e1d7c1b481f307ba208225ec27d066a128c52c877506f61d7a251c7df06f61f2218cc1f305220c6452c442786f6220a200c321102d0ffe1bd888887f31fe41bd880c87b7144c26b8519082a0cec1ed43df86f6203a1b3c05f0ac50bd61bd87c684bf07e412ec60d0c360dec31241f983f20a240fc825d0ffe21941d1885b09fa1c5c1db882484bb0fe40fc825f10a2097444784fd074620dc1db872a84bb) (ReplayFast.packedGroup 6 0x273c05b89db05b206240a381a305ea08740d9896502d6273412789d9067e29d20d9c027011a25040798247007205cc47a8095013610e20d1c14705b2009c046894101e6091c0e2803913b206cc4b2817311ea02540d1809b160610e4061891b043a2b8a0d9c147011a250406481a3848e25044e6809507fe2c0c4eb8197867e246a0c4c065003a13ea05bc065003a13ec0328069017e164c4d7808d1282051c05b80c9018a259448d817316ea23d44e6821d037502de0a3808d1282019403480bf0b2626bc12081e7133e03cc0e280e108c611e423e81a3055e093448d821d01ba00644e6820907b223d2046c01d00820414572891b016e275405f854b09f625940a38175018e008c47a89cd00e2058c03581c502d606244ec88b11172026c19e89cf032e271c07c88ad01aa0b640468452832f041457280b713aa02fc00e854b09f605d401188f50082246c4b280c702c601ac0e2818913b20cf44e788b111720a6c25981e51392276c4cf83b10365062648d8965018e058c4e689d913ae05ac4b280711236031c0a388b11172026c07d80d50936114c16f808d8892276c0468593135d05ae0af8165916227620b1c91b05960bbc17482e313ae273c4e880fb05560c6c1a882bf0976115406a80d7026f087417a412983ce276a05bcae5123604a414d89c701f2273453d896500520414020801d016e067c0a38175004623d40568317155a113424c88b513b604dc0f081e7135e0fe44cf413780d60bb42ad82f3062a27441a889d6816f2b944e68a7b12ca02c405b8195072e23d40af81630b5104a6572891b14f625944e48139018e273412d8aa7028e05d447a80ad00e20c5c2b68aac811f11ac04740cf85e2164a00ec01d13b101d617b8188803b00744a0807513ae0e441c789d5067e246c06788f5164a180c1c2898101560bdc47f8964819f260400e89410212033c5938964819f03dc098834880eb00744a0835900ce0e4c03a835113a22b9400e894114f625944ea82db070a246c07d8129117202dc56688f5062e033a094c029003a250453d896513aa04141d581370252051c0cb8175004623d418b8aad165e11344e7843b038a0b82094c01d154e250203ac01d12820d640338105165a01d400e894106b2019c1c9812911720594073816b02ea23d20b2c965070a275416d891b018e133a094c96506b2019c1c989d5070a2b3447a80ad062e01c40b2808f08a212ac1c14075803a25041ac80670726275416d8385056a02dc56688f5062e01d44b280cf82ca178417d808680eb033c03a817102510ad600e894106b2019c08282b502ea039c279815e856b00744a0835900ce22e447a816b14f6057a0b5c01d12820d64033839313aa0c5c16d838501ce14ec0a3834312ca273c17e85e0803b05ac4ec801d13aa0e3c03341a9867e276200ec01d02d6276419f8066803b05ac4c080ab05ee0e1448d80c5003a0e84585401d923603140b5898101560bdc1c281a913ae00740988b0a803b2b344b2816b056a0d5c4e882e501be05f400e82c2856b05ac4c080ab01e20bdc1c28b3d075106a60b5831d06b20e720b5c38506c227540b58965019227641c889d702c20d4c16d84f882d7276456f88f50352273c1b089d5070a0e441a189d7123605ac1a982db085d0aa60b689cc83530dac48d80ef06c227541a58385074606a456688b9075627641c882c713ad06a61b089d506d6246c07783a306960b540168039070a02b419584b10992131c0e28457095a0aa415a821d035206dc4cf43a395be0e5e18b88f486d70d844ea834b05aa0e1406688f5015a05ac18b84c486970bec17e834a86c30e4c4ec434b971a22e2066c0cd02e6293a199c47108aa2ada18cc0ab013a275400488f485ff0b644ed42f785ee05544a042f9959a22e217bc147029e259406786e30301020656688f480370aa410e801b01010b1e1a98a56852322bc1c488c484ef0f1427f8b8e833706740cd806a823f1fdc08e811f0b6509ce18c835c806f01b401b80a3004e0c7c23a421382d2090c515808c83ff09f413d85a2835707fc0d5420180ce0e620fdc5970751060e3aa85530aa20a243a581f302321b743a083f104f201ec0f881fb0526295425284a1090208040e7878904e6060c054821305fe1dba139c48d0eb509160338396842f20a441587090f761d44152882683e707cc30881f30c520dcc521863083e7085c2f682170bca09141f4827303e607c410b83a30832179c5ce84e509de0be42f44273842e17ba122c5bd042f030410b81f30b9206e42e383b909ca13ac5128433092a091210bc3a303e610640f880c103720a4427e821707e209cc1dd827707c20bdc315427788661254254824484e71cd4108820b04e210a210bc1b90c0a181c1dc848916e507ce14487f70512178c14485fb0b7e17f415280c18ba2290c06085d8837708fc0798b010412125c22d843f037615520dac1b511361e141e48786836b1e0c10b8780835709dc13940d983e6019c19e80d90016143c20e40d986c2106c544826f14e6002c5b3801d0d061cd404b8b2903862b840d583cd036a0a5c06c83da83e7019c1b4812b1512249420d800b083a07cc35087350d26199c163811b07da102215dc38110890a2e1ce85bb07c601dc1ec88d902f10a06145826680cf0dac033411b823616820acc11b0a81)))) (q (q (ReplayFast.packedGroup 6 0x5f2024c38d03f100ee0028117011205ea017c14711a9001604689410002051c00289d7022600bc47a803f016200242b0806b13aa27441758357139e2c8c247846507520592017c02f011a02240bf402f800a275c0b2817311ea00bc4ea80ad000a275c046894100021ccc4e8804505ca15aa017c9cd02e623d400289d7022602344a08001017e0bbc400806b135e08242a44005811a25041a98147000a2594064803508ba110401d89d5005e27340bf829b1392276412d857715fe22e2017c02f138d00ee1a983870ded00be0468941000a064c0a389650192000400e825f139a16541c383ff13aa0bc44ed4005800a00bc08889c7039607642ab803793b600ce0d28b54805f00cc5ba802f138e155c11782a0805f00cc00e810d133e074c0e389db135e010c25989d500570e1c12f4005811a25041a9802f138e0654088803316ea08740868b1f139a05cc47a808d12820d4c07a8039028e00dc07180e5000a090c4d7855d05962d344cf802b117207d404d81ac806f00cc0b988f5003a118412f838713b22754046894101ea00e41a18b4f139e22e404d8b06806727340b988f5011a25041a980011236031401989d5017e058c0358801135e08242a7402f939a02344a080f5028e08fc072846308fa093410e82f516ea25d2000c147038a00ec123802f13ae040400089cd009602344a08353044608e409440018076091c153803b005e275c080800112ca091c0e28147011a2dd44a08095043a0d4c0fe824c805f0194034801d06c900060178981011a000408b8acd02fd00be000802f006e00f618389d8806f007455c825e80470c1c18489d50946273a000c02f05f6045c01d8147117200044c0857501fa110c1d24001804622e4037802f05f6000401d8247038a051c00e808d1282273404a80f3019210d4231845d08fa297c126821d05ea01f41a783aa804722e4017803b038a051c47a8023130202344a080f3019200dc2fb846101ed00de046894101e6026c032806100d200dc4ea82dd13b6164c4d78241062e2c6201bc037139e0c0c4ec4037816e0bfa011c8f5004622e401782fb000200ec0e28061028e007407e814b15e208a419183ef13a900be01d806100d2051c00e802f11ea0124198898101fa045c0e2806113aa00f40438981117215d401b4049805e23d4011811700922aa445c40498076012407089d48093026c03c8027007602344a080f3038a051c01e842d08920c5c452403d85aa00f2017c001007607140a3801d153e15bc45c89d5004e0eac0178981011a25044e6803901e6032421a8461169210f401ec9cf05b6276419e89d6805f000400e856f13aa00ec0e2814707162a7c08b8a6f01fa00742b788b90756009c4ea8af10a5211d419386328003051c4e88049000225940178981007602344a080c9010a1184227803d1172276428e88b111ea2c744ea403d93b200044b28027007627440178981011a2504064808508c203cc01e80e1075500f601e81c5028210f2042c08d128203cc0a38baa805f051c0e2803b13a200044b28085117229bc4ec80a3004e00f407f89db03ce267c0a080a3004e03f423a843d071211644eb802f032d03fe01d80fd007a07140a382d30a2902160248061010d00064ec8085009227440308ab5117203fc4c0800102830b4416689d7067a273a07fc8b9014625041ab803b128203cc12381c5028e273404a830f030e118c17a847d16850216046804b8076091c0c08980809327644e8803d007607140a380491172009c0258981011a2504079808513aa0eac167843d000211844b280c901ef10d44e640858076012c4c0808d1282012445c82fb13a2051c18189cf059a0aac00089650192273421a845d08d20ac2000c03b011a25040798247038a051c0b988f5012a026c15b831b0001012e02488b905f6274401d81c501fa028c02589d5060614fc4e7404b8146009c4e8803d059e02141c584b080930bec4e8803b060e0c244ea89cf0092260407e80ab009501264e882ab0076051c046894101e6021402580ad02e601244b2404b838a14fa01dc0ff00c2021c4e381e503da03fc4ec89db00760c245d3403b938e07b407f814103ca267c015806100d201942ae89af0076012c4c0815f13aa02ac0e280f7086e11dc0a381af043a0bd428a415f81fe01a400e81b113b105064ed801d05ba0b644ea86df139d03fe4e3804b01fe22e44c083a10aea050458f89c881ff271c02589811172028c0f2899f0056018403480650aba26bc01d81ed13b607140a3815f13ae03fc16c8a79139d03fe0a381c5138e018403480650aba26bc01d81e5133e00ac02589811172028c28a898101ef03fc07b89d702cb06a448d415f81fe0b7c1c48474809702344a081e5133e018403480650aba26bc14d8a3104aa272412182f50bba089448d81bf12ca017402540e181c2059445c40e180ca007427d816b011a250407981c500ca01a405f814702be276c0f38593133e26bc120818912ca0324070846308fa0abc48d834313b106260a38247011a25040b988f5139a088c0dd821d16e9057e0a38027048e0714046894102be25940b988f5012a026c0c4891b07a604dc5814189811a250401c834116ea094c4eb415f828e01e40468941139a032408b83ff086a275c22e834108aa246c0af8ab682d7091c0e2808d1282) (q (ReplayFast.packedGroup 6 0x1ae035806f872227d2035c10501d201ac544406d81622922035ca7b12d2109c45f806f0196247c4ad80c3028e05d409288fd01360974021837706e2023a034c12304ba013e1b88042804f03d41aa89ed13ee0b4c013803900d2272403682b3096a12bc25b84b905820ed41e389b500d6013a036c03913ee27b41aa80f500d227241ac82d3004e01b425c84cd06be2e241e5842d01460a7c4c2406d80d22724169802705820ed41e083c3136a2a54035cb09013623f2034c2d3004e02940eb8437085a2a5423484b905660f041604065872627d2030c305155101465898ac506aa0b02024c2ad16ad01161c88a48802f077400b403b801600ea020c199040100f601e8049008a010430d404586ee097a01ec049008a0bec00580c1007a16ac0458201154a067448483930ac60d12024c615008a0f9c060861104ee1792022c3210c160c84304800b05f60e9c18e837d0b56066412240438c3e010c30d800b0bea00ec2d585e70c3204ac54340438c120dcc30c403b833200ec1cc40418c3e0c9431081f30506188a01fc7470e920dec3a2403d83320a2a01dc1990016019a008c0110335009600881ea802f00442af4015802207a2009c06b002300f4032803b0026004400a801700c214c4012857f05ea0a042b3854d0ae614f41088279041500f601d8065008607e401f8041008a00f40398532808b00ec032804303f200fc02080730a6100f6036800b00ca01a429b82bd00a2011401f803d06a60122034c03b008601a40fc4073833205f2021c06d008616441bb85868087010c2c7804306ee1612036c03f008a0144036406180a20182036c0bb0b05014e5698b1480a30194029805100d306645b44055816a04fa028c05100aa0cda032c06506fa0e042be40658af60dfc2c44061808a00fc05d40538a6214d41bd8532809b10540f7820c80970844000404987ea2822021c0430b160c042bd404386b60ddc3f4857e807b011401f804112a20c5c469403b8a5a148c297852b078a014c02a83d5008614940dc89c2806f082c31d402f85ea17b2011ca530841008613e8a5315a100762e285e9054a18a200dc28506cd003e3d583df0f4900360588b5c80130a24002812b0b3613f40c1847b12d5001600286c90d8e16bc327828510a21b142c682110cc5001636385af051213f432786910cfe1a740078662800300040028981011a0aa44a04001800a260404689410012275c07a803900020074006891b021608cc5ae84fb1172026405889d5004e23d416d801b13920a6c4e389cd012a008c5ba80dd12ca008406181d507fe1cbc5ab89da80470874117859c803700144c0801d0002003448d8b5d016223d408584fb13aa026411988b9011a250400489d701ea09c400d813b13b225941a189cf06960e1c1a9831714ad006e00e8001000a2604006891b046622e45ae80b111ea01b400489d7021613ec4ea82db004e02344a080f50b5e257c18f801b045a271c0e581d9006d006e0028981003a00040858a830ad100360028981003a000400489d7011a250400689c9003622e40a185af12be008c10e8221138e124c5188099016223d4036821303b626ba011ca7f06b616da00dc001000a260400e84e7054200360028981011a2504062802900020074541800913ae0a6c4e389cd012a0ffc21a89db08c61174230847d08aa0abc4cf802300be006c00289810536023404a8941018a271c4e6843508c611f4157899f117200344ea803b005e23d201dc005130202344a089cd00da026c1098a2f135d00be0008502801b00144c0829b011a02544e38941018a273421a846308fa0abc4cf84610012275c1ff89db005203d401c82db014e0032011c001000a260400e808d128200244eb80f5007213ec0cf89d501320b6c006c43d0066072a004c01d0002001423f8980800b00144b2806913ae000400485011281002603489d713b20cfc48d800d1172028c00482f706662352006c9d9001200144b282f7000200745a789d5071616ba004c00512ca01a403089d6800b0024051809d000900264ec806913ae0cfc17b84dd1235001604088b88003007401d88f5001a27541a7800113ae00bc4a08353000a26041c480091172028c0a3801d13a20b440fc845e801b00044eb82db000a26041c680091172028c0178941028e00741a9804908bd002600089d7000a260400489d5071a0192004c03b11ea002400089d7005e25041aa89d1003a00f42b74009807623d454f800908ca12fc230800113ae00144c0802f128203c401c89d900460e24026835c801300ec47a80af005e250400289810616289c4b24001800a26040258ab9000a26040178941007623d400081470012043c08a891b138e2734006845b08de121c17c404b807623d4000807313aa002408781151236271c01d88f5000a260403a80a3009501d60178941018a00144c08153139901ce01789410352246c0028981015603c400e81f9066601d2017c02f123606a403c404b917201cc57e89d8805f00ec47a80051302034401780ab0146275445c8073068e00144c0800102120c62017c04b007623d40bb8965000a2604098802e809700144c0803b11ea05dc4918964807701e401d89650096241c4a04079800a26044eb80698712019600e825e80c3276400e833f07422d3c4ea838b03f1012e002808901be) (ReplayFast.packedGroup 6 0xb4027c29f03e608dc0d5401180a200d414e8013053e278c11080f9008e051c008848b14f605d4016896b12060974038804f09c5014614e8266809329ec134404780222a0c10a4039852e0a4c01f4035806a248414f823d123900d648c803500220a7414f804700722482023c0bd020a067c022c08305e900e614e829f046a076c14e8013006a29ec489825b053e24741358231122e087c2ef40359242244414f83f680230a74008842b04ce00ce0d58002805b25ac09c8920805723040a189208053086c0ac8119101d004614e8063088a0042013c275001d001e566800712e500962c0811d02321932003c6cb00b6231c09d8007004a0874115818f053a04b2012c10b01620bd406e801580320242001c003002601d44c240138006004c47e809b117e02844f888b113e9004e566801500d2251c009891f0ba600940a3817312d2256c2b84025800622fc053850313e1000e00a89f3004e0fcc01488fd004e0e1400a89f300d2251c009891f018a03bc00189ef0ba62dfc1c48035130a27d42308465017e15e425f857103f622fc012835f043a17dc12582f509262772001c02911fa00544f98069128e004c48f82d1000500a600a89f3004e00a41c4898500d2174c009891f00d2251c56f8aaf12d2256c0b08570805300544f980690ba6251c009891f018a03bc0a3803508ba11545ac813701a9009e00a80690ba600544f98069128e004c48f80c5004a009c27c4025802a27cc16b82df05a227b44fb804913dd005603489470026247c0628015070a00b44c28075004a2c2c009802d0862015c51e8029000207240eb81cf136a27dc01989a080530054016898500ea0e1403489470026247c0778029007200ac47e804700aa27c4022843b08e60542023c025002a00b44c28075070a01a44a38013123e03bc0148039008e11d2015c0150056011e022807d13e101160128015005a261403a838500d2251c009891f018a0b544f68b0b005a004c19e813e8057009400a802d130a01d41c28069128e004c48f80ef005200e40158474804b0094016c06f002b01a44a38013123e0314077801513e200b44b48161008a00141c58985008e03541a6895a808f00544f88069128e00b44b48161008a00141c589850226004c48f845308b6011c1d4404580d2251c016896902c200544f88013123e01144c2811300a20bd4023857080a3044c0348947005a25a40b08013123e08740fd804786ae27bc1728364805b004c48f8069128e00544f8802d008a26140b988fd01421ccc4f782e5157901160a380c501560e2c0fc8b0a805b00544f88069128e00b44c2815507160012016c06d002a27c403489470026247c06280ef11fa2dfc18b8005071626144fa8113148a011445f8a83017a2cac226844b067a115c52f89ed01ae01fc16a82fd043a06dc0fa402b80262b3402b401585de005455e8984802b00544b489f5116222fc009891f088e0bec197402780d2251c0b689ea804b01e44c24015802600541778abd00a900561778abd13ea097c5a788bf002a005e1b883770c1500564c28069128e05540098395123d004e01589f1000e25a4009801505de005a00ac00712d200ac4f8801300e627cc4fa8b4f117e0d0c05f8069128e0fbc19b89ef05e2009a009c073005601944f8400780d2251c0b08069128e0324039802b13e2001c5908069128e02044f9400780d6118c23e8069128e032408b8073005627c405f810b06b203d400388fd002a27d404385d300ba27ac02182f5043a009400981c504aa2c3c4ee402580d227b401589f1128e0bc417189f713de014404989b4802b27d401589f105d201cc05f839306060cc2003c069128e0324039802b13e201c401680470136027c45f89c9000e01844f64007805627c4039810b004a27dc231847d08ba01a44a38007136a01444f782e3002a27741208b5080a30ed4028400780e600ac4f880bf021601a44a3803911f6077417189ef05560224003402d80e201a44a380f508c211740648073005627c405f810b007202144e4802513ee2a644d081e300260ba417189ed13de00b41558191000e26d4044c1a103790216034894701ea113c039802b13e202fc0858039163626d406789f705be075c58385f713da1bac45f402b8a7200aa040c5d3006900ae4f9838713e60b6c0348947010227d419f89f3005601a44a38073067e27cc07a834313da03341b485d311fa2e3404288be810f0e4c27d408581360e1c18b83fa802f01cc5ba821d021601a44a380bf09f6004c12a814702e627744f582a111fa06ec00b89b4810323744b44073930a01cc29c80690ba627cc4a3898502aa03c44fa808113e20d0c45889ed117e0b5c0518272810301a44a3815513e6174c07880ab05b609ca034c08100d20804043825e8103021c0348985010202145728907123e062c4b4408780d226141c489f3071627c417783850a8902160348985028e053c2808968810301a4483856480fb0e3c4fa407982b627aa03ac0a3013a22fc56688fc80e70e24035c9f5067e27ca034caa714f625a403589f302ea23f4572891f13ea01cc01589f100d222c44ad4069923e031c4f980fb00e2051c06a845308ce048412c806880e727d41c9838512d2247c06389f301f623f40a389f101420c5c556844d08ae01cc17a80d480e70874134803101a5))) (q (q (ReplayFast.packedGroup 6 0x7e0058147005e007c009812a805f01145528066805b00ec016802f0096192a017c02d00020844326837b0c9100b632f866106f6197200bc2bb10bd004e00b826f005e091c00980410332241c101401384de00bc12384ed012e00d4008801316ce070c015802d040e1cfc1bf873a806b09bc04b84ed09ea00d2017c26f002e011c0208199007629cc483802f17062e6c01f404789da025c02384f504ce0a6c4f188f902d22512023c097006a099c0168b67038500d600b809709da29cc13382710b5600d401f82a7011e1a14340820f0b1a1a0a01ac1df05322c7c5cd8207144e024406c8b80805b0044553829b0069007e0a68aa702b9005e12f801f06f2011c00b804d010e17ac2f787e90059013602380170b3e007c028828705ea1a0c026808f0fd21a02028c01f00060a14050837b00fd01361bc8684808f005c00f835b06e21f7a016c017003e0dc43ee4017802e00b400f837906e20faa01fc03f054d005e00f805d002d00fe516802a805b007c016803d808e0dec042402d80ba007c1bc8079011201f403682a50121007e00f802d0e2e00b401f870f0c961bc436c808b052e240c04b826e805b007c12f803d042e0da401f826f16c2070c0268075012e13b4539805100b200b40c240598056081c39e40518022141c51e8a390c6d013601f8051009900fe01d805d0c3d00f600f825f007e013401e80518cbe1acc35b82a50d6900f602e803c809b19ec01d87d2807f0bec01f84c1007a02ac02687d5013e1f4439e87d304221632026c07b009a230414b809b0ece1dac2008756809b0fc40398769107a0134438403f828e0bec143806f02060c4413687cd007e00f601e861e807f0a1403d83d6803f01bc00f803f0e3a1c6438d82e70db1007e037807515560a1428d848109aa02c400f88710ece121402c830d024e21aa00fc0b100de01d4555851b09aa007c1e28301061a1d5a00fc06f016201d455585190922146c27482850fa61da45b1849f10da0ef41d781a7003e01443d140b180de01d4555851b09d2120414287d510e61cd43b5849f00b22d7c1de81a7075e21ba03ac6210c3a179c06082a50c3d01be0378075013e023404d82a500e502be1bb861280af015c29340ad908a0df441e403387020dfc42f4009801200ca027c009009d02ae004832c814f00241b140a380121562050c0090fc1027e00487d6813b002435c409b80121db204cc0090ff9025600486ae81230024335408f80121a1a046c00910f5022600486d4810f00242f840858012185a041c0090d850206004881080ff00243e5407d80121b4203cc0090da501d6004887480e7002443c407180121c9a037c0090e3d01b6004865680d700241b7405d94e60bd2029c00f0e6901162818aa5073d001e0038520807f167c37a86f900761914379837d0de100a61c4813c804f04240be400f8d82105c2d580270daa00a4007840b0a8e14643678685153a0cec35b40298b56009c36a8655050a2aac0018513066a0a1c36a8655050a1a5401481f109be1a1201cc3e500a500be0178682804b0024022836e80132a4452181f304be017400482fb0512009c17a812b004a01ec1ba80390236047408f803f054a19d201cc039065e17e201cc2f5002200b45258a831552229c19c83d512661422012c2f5004e00941ba86530c8e194432082650c89002654881f31486017414482f5001200e43da867d0e7e1bcc14a85988073290c17a8009085209c417a805d0512009c03587f7007e1a3c37f81b900720f44406406b85ea01ac2a1866f0cc2101435e406b8dd21c8c20286da80bb0a2427e81f31522017417a868914861fbc1ba87ec80bb2a44214827105ea009c521800900d601741ba866d0d3e101432d405d905e01740c6875280d71ef41ba8676804f13f40f98289148621440358a91001e0bd4013802900da203c1ba869480db08641e78263094e11b40368511028a1b02036c72506ea1952035ca4310a220c43f8870d04f201ac17a83750d4501ae146800280d308fc079827e80cb06640ba801100ca097c103875880cb064c47b80e880c7039c353402d822200b2024c011000100d6103802b0cb100b601a806301620a6c0328003035601240ae802c80c7018c032829b00d100d614d8267006901a617a81ab005a012428b815c80cb0a6c17a825708562a0a031c29b0005018626989e680bb1e4c3de82491061016e003817a80af015c42283711079015e1bb8328803b00742e0837b0b8501461438002809f17f413d863e808f07cc317401d818218ac00e862c808b01142e2836d0c5e0da412e862d08062a3c28c84cb0c5618642788251077a0ae4313404586d209741b983710c1100961448024806b0bd40954033851e00ca016c2f502ad007e203822680270a841518011805a0a741338013002210a400f402d853a099c009801103e6178c2f8827b0b79007e00f827d0df5007e37782850f710046008810b053a0a7c572802b03ba06f4517801f0e9d00ae268848a802300d414e829f0026004401584d114f600b409c8963047a259a016c29d04ce0a7c14e8235002607cc0d5402b853a004c023802b04ce013a015c29d053e0112008c29d0026011c0c98147006a02f414f89e3044200440ee802d02e2253c0288a7f147a00aa028c35306ae27fc2b089f8805b0044028829d0026) (ReplayFast.packedGroup 5 0x12400d8011001208740a38065006e0b145c8800f0056027c3df83010fa1000e00b80070005003604f80390fa1001e009825f004e001c009825f04fa0082003c00704f20dcc038400786e60202000c013002a003412f8001005a24dc4a64001802a003412f8009000e01ac17d8303060e04d44a6822f134a08ac148840d097a142c0808133131e25e40e8817b069e264429f803d0046000200ac01504be006400580770a090066003825f00d600a419e8018805304bc0e180070012097c0188033169e002c01480db07c500a61e680550052008c473899b12fa000410281b48067097c005850480632b841d983ad093a00ca003c25f007600c4003403b84be104412f8b81134a00b2003c05b000e001201bc035000225240a481cd06a601a2016c505067e21da013c01d01460a1413c8098803f00dc01a401d80260072007c00f12a60d4c506401582560052003c14700c6001a00bc0250026005c423801f06ee009a00bc01710a20dc400f4025802604ac006c01700190056002814d002a00ea00cc3030a0900360168025001a0064073800508260532016c01903ee001200ccaa7001b00b4009800502ba0034566801d0032001201cc3c5007100f605280a9115d00ee4928179000900de4a4816d029200d2016c925000900660b383be800b005c002400f86a2255a002c035000a00b400c800e802b03ac076805f002900d600b805680670bc4282403189ee21da011c01104e2008c5d180310a0e02cc5d04023841e13840b7800500a600b401183770d6a1634359402980520a42018c50707c500b60168017000900b604183710139008e009865d0cf20254016802308061ab2011c68b00460252016c68b03fe0252013c031003b010c00b825d015e007430a837b0c59007601e83e5002e0974201835b003a107c28c84cb081e0f141bb861080430c043fb401d802e09742f9827b0039006e00d8053004e0de400f401b8036108c01d885106e61c4200dc03304b200b4108801710a20fa401a8279014e008449c801a806b09642f7804f006d00ce00b8851003e0ddc00987fa805b005c428875f06e61dd200fc621003e0edc0834027802e214200fc76b0d6e023400f8513066a09840098804803f0234555871c8033006435983010d49006600c867904761aa200cc35b08060dc451986bc802f0e1400b80130062007c0cc820100320e3c16480c1005a18e40dc86130176024c013402d870a00c42f64027937a0c4c4e0401984020e6c00c802707c5006603b83d902f200645764017805a007c00b402d803e143c00f80ad003e00ca00bc0170d7d007e017801f002200b2017c00b0401)) (q (ReplayFast.packedGroup 1 0x12400d8005063a143405c82e3157613ec0e080650056003c006400580020044003800514962a0c55383d5003d001e00180010536002c009825f00c2) (ReplayFast.packedGroup 0 0x7401a8025000200bc0cc80018002000c138800b0536)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15623 : (runProg 6 (evenMask 217) (s15623,get4 s15623 0) p15623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have good : Claims4 f s15623 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5554 u107 107) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1101,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z1101,Z1101⟩,(R (R u57 Z2929 57) u59 59),(R (R Z4838 u78 78) u103 103)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5820 u109 109) u124 124),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1518,Z3531,(R (R Z4961 u91 91) u115 115)⟩,⟨⟨(R u4 Z566 4),(R Z7007 u95 95),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1949 u46 46),Z3837,(R Z5108 u86 86)⟩,⟨⟨Z758,(R (R Z7433 u64 64) u128 128),Z758,Z758⟩,(R u47 Z2419 47),(R (R Z4538 u103 103) u120 120),(R (R Z5299 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5660 u103 103) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1300,(R (R Z3181 u46 46) u64 64),(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨(R u4 Z341 4),Z6754,(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3591,(R Z4998 u120 120)⟩,⟨⟨Z620,(R (R (R Z7144 u64 64) u95 95) u128 128),Z620,Z620⟩,Z2033,(R (R Z3978 u78 78) u86 86),(R (R Z5165 u86 86) u109 109)⟩,⟨⟨Z811,(R (R Z7530 u64 64) u128 128),Z811,Z811⟩,(R u57 (R u53 Z2512 53) 57),(R Z4714 u120 120),(R Z5383 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5723 u103 103) u107 107),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1349,Z3359,(R (R Z4904 u86 86) u87 87)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1789,Z3675,(R (R Z5033 u109 109) u124 124)⟩,⟨⟨Z666,(R (R Z7237 u64 64) u128 128),Z666,Z666⟩,(R u106 Z2177 106),(R (R Z4178 u86 86) u124 124),(R (R Z5215 u87 87) u91 91)⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R Z7622 u64 64) u128 128),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,Z2668,(R (R (R Z4757 u78 78) u86 86) u103 103),(R (R (R Z5456 u91 91) u103 103) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1471,Z3427,(R (R Z4929 u87 87) u109 109)⟩,⟨⟨Z514,(R Z6937 u95 95),Z514,Z514⟩,(R u68 Z1848 68),Z3776,(R (R (R Z5069 u86 86) u87 87) u120 120)⟩,⟨⟨(R u47 Z718 47),(R (R Z7306 u64 64) u128 128),(R u47 Z718 47),(R u47 Z718 47)⟩,(R u106 Z2279 106),(R Z4298 u120 120),(R (R Z5266 u87 87) u103 103)⟩,⟨⟨(R u68 Z1006 68),(R Z7703 u95 95),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R u53 Z2736 53) u55 55),(R Z4797 u78 78),(R (R Z5486 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5559 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z7818,Z1146,Z1146⟩,(R u57 Z2951 57),(R (R (R Z4850 u78 78) u103 103) u107 107)⟩,⟨⟨Z281,(R (R Z5833 u109 109) u120 120),Z281,Z281⟩,(R u96 Z1530 96),Z3539,Z4967⟩,⟨⟨(R u68 Z581 68),(R (R Z7026 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1968,Z3860,(R (R Z5129 u86 86) u107 107)⟩,⟨⟨Z780,(R Z7454 u95 95),Z780,Z780⟩,(R u47 Z2461 47),(R (R Z4592 u107 107) u109 109),(R (R (R Z5307 u87 87) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5676 u107 107) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1325,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),(R (R (R Z4878 u78 78) u109 109) u115 115)⟩,⟨⟨(R u4 Z351 4),(R (R Z6778 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R u96 Z1658 96) u128 128),Z3596,(R (R Z5007 u103 103) u115 115)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z7166 u64 64) u128 128),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z2044,(R Z4023 u78 78),(R (R Z5173 u86 86) u115 115)⟩,⟨⟨Z879,(R (R Z7566 u64 64) u128 128),Z879,Z879⟩,Z2581,(R (R Z4740 u78 78) u103 103),(R Z5390 u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5730 u103 103) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1398,Z3382,(R (R Z4910 u86 86) u103 103)⟩,⟨⟨(R u1 Z398 1),(R (R Z6883 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1816 u103 103) u107 107) u115 115),Z3691,Z5040⟩,⟨⟨Z706,(R Z7259 u95 95),Z706,Z706⟩,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R Z4196 u87 87) u91 91),(R (R Z5227 u87 87) u109 109)⟩,⟨⟨(R u4 Z976 4),(R (R Z7651 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2677,(R (R (R Z4765 u78 78) u86 86) u124 124),(R (R (R Z5461 u91 91) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5799 u107 107) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z3443,(R (R Z4934 u87 87) u124 124)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z6957,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,(R u68 Z1857 68),Z3789,(R (R Z5080 u86 86) u109 109)⟩,⟨⟨Z722,(R (R Z7361 u64 64) u128 128),Z722,Z722⟩,(R u106 Z2385 106),(R Z4346 u91 91),(R (R (R Z5281 u87 87) u107 107) u120 120)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u53 Z2757 53),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R (R Z5503 u91 91) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5564 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R (R Z7832 u64 64) u128 128),Z1186,Z1186⟩,(R (R Z3074 u59 59) u64 64),(R (R (R Z4854 u78 78) u103 103) u115 115)⟩,⟨⟨(R Z329 u103 103),(R Z5845 u115 115),(R Z329 u103 103),(R Z329 u103 103)⟩,Z1564,Z3566,Z4972⟩,⟨⟨(R u68 Z589 68),(R (R Z7052 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R Z1975 u101 101) u118 118),Z3868,(R (R (R Z5145 u86 86) u103 103) u124 124)⟩,⟨⟨(R Z784 u32 32),(R (R Z7473 u64 64) u128 128),(R Z784 u32 32),(R Z784 u32 32)⟩,Z2493,(R Z4616 u107 107),(R Z5352 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5684 u109 109) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1335 u89 89),Z3335,(R (R Z4884 u78 78) u115 115)⟩,⟨⟨(R u68 Z365 68),(R (R Z6805 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R Z1734 u42 42),Z3633,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨Z653,(R Z7179 u95 95),Z653,Z653⟩,(R Z2078 u103 103),(R Z4080 u103 103),(R (R Z5179 u86 86) u120 120)⟩,⟨⟨(R Z911 u86 86),Z7582,(R Z911 u86 86),(R Z911 u86 86)⟩,(R (R Z2610 u113 113) u122 122),(R Z4745 u78 78),(R (R Z5420 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5735 u103 103) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,(R Z1419 u32 32),Z3390,(R (R Z4916 u86 86) u115 115)⟩,⟨⟨Z440,(R Z6908 u95 95),Z440,Z440⟩,(R u4 Z1827 4),Z3727,(R Z5049 u115 115)⟩,⟨⟨Z710,Z7272,Z710,Z710⟩,(R u47 Z2194 47),(R Z4225 u87 87),(R (R Z5249 u87 87) u107 107)⟩,⟨⟨(R u4 Z984 4),(R (R Z7672 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R Z2715 u115 115) u120 120),(R (R (R Z4776 u78 78) u87 87) u109 109),(R (R (R Z5476 u91 91) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5807 u107 107) u115 115) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1500,Z3470,(R Z4948 u120 120)⟩,⟨⟨(R u4 Z551 4),(R Z6978 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1863 68),Z3806,(R (R (R Z5093 u86 86) u91 91) u107 107)⟩,⟨⟨Z732,(R (R Z7391 u64 64) u128 128),Z732,Z732⟩,(R u47 Z2402 47),(R Z4362 u91 91),(R (R (R Z5287 u87 87) u109 109) u115 115)⟩,⟨⟨(R u53 Z1032 53),(R (R Z7758 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u53 Z2763 53),(R (R Z4811 u78 78) u91 91),(R Z5529 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5584 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨⟨Z334,(R (R Z5866 u115 115) u124 124),Z334,Z334⟩,(R u96 Z1643 96),Z3583,(R Z4991 u103 103)⟩,⟨⟨Z602,(R (R Z7106 u64 64) u128 128),Z602,Z602⟩,Z1990,Z3876,(R (R (R Z5160 u86 86) u107 107) u115 115)⟩,⟨⟨(R u96 Z794 96),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u96 Z794 96),(R u96 Z794 96)⟩,(R (R Z2503 u111 111) u128 128),Z4686,(R (R Z5365 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5717 u103 103) u107 107) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R Z1339 u89 89) u122 122),Z3352,(R (R (R Z4894 u78 78) u115 115) u120 120)⟩,⟨⟨(R u68 Z372 68),(R (R Z6828 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u106 Z1755 106),Z3642,(R Z5027 u107 107)⟩,⟨⟨Z658,Z7200,Z658,Z658⟩,(R Z2082 u120 120),(R (R Z4130 u86 86) u91 91),(R (R Z5204 u87 87) u120 120)⟩,⟨⟨Z935,(R (R Z7601 u46 46) u95 95),Z935,Z935⟩,(R (R Z2635 u55 55) u59 59),(R Z4749 u78 78),(R Z5429 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5750 u103 103) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1447,Z3417,(R (R Z4922 u87 87) u91 91)⟩,⟨⟨(R Z466 u42 42),Z6917,(R Z466 u42 42),(R Z466 u42 42)⟩,(R u4 Z1834 4),Z3738,(R (R (R Z5064 u86 86) u87 87) u107 107)⟩,⟨⟨(R u47 Z714 47),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u47 Z714 47),(R u47 Z714 47)⟩,Z2242,(R (R Z4242 u87 87) u124 124),(R (R (R Z5260 u87 87) u103 103) u109 109)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u53 Z2725 53),(R (R (R Z4781 u78 78) u87 87) u124 124),(R (R Z5481 u91 91) u109 109)⟩⟩,⟨⟨⟨Z228,(R (R Z5812 u107 107) u120 120),Z228,Z228⟩,Z1508,Z3498,(R (R Z4955 u91 91) u103 103)⟩,⟨⟨(R u4 Z560 4),(R (R Z6991 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u53 Z1885 53),Z3827,(R (R (R Z5098 u86 86) u91 91) u120 120)⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z7410 u64 64) u128 128),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,(R u47 Z2408 47),Z4414,(R (R Z5293 u87 87) u115 115)⟩,⟨⟨Z1090,(R (R (R Z7781 u64 64) u95 95) u128 128),Z1090,Z1090⟩,(R (R Z2883 u55 55) u64 64),(R Z4819 u78 78),(R (R Z5538 u103 103) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5555 u107 107) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1134,(R (R (R Z7796 u64 64) u95 95) u128 128),Z1134,Z1134⟩,(R u57 Z2947 57),(R Z4842 u78 78)⟩,⟨⟨(R Z277 u86 86),(R (R (R Z5828 u109 109) u115 115) u120 120),(R Z277 u86 86),(R Z277 u86 86)⟩,Z1519,Z3533,(R (R Z4962 u91 91) u120 120)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1961,Z3854,(R Z5109 u86 86)⟩,⟨⟨Z759,(R (R Z7443 u64 64) u128 128),Z759,Z759⟩,(R (R u47 Z2426 47) u63 63),(R (R Z4540 u103 103) u120 120),(R (R Z5300 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5672 u107 107) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1302,(R (R Z3182 u46 46) u64 64),(R (R Z4874 u78 78) u107 107)⟩,⟨⟨(R u4 Z345 4),(R Z6760 u46 46),(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3593,(R Z4999 u124 124)⟩,⟨⟨Z621,Z7156,Z621,Z621⟩,Z2035,(R (R Z3984 u78 78) u87 87),(R (R (R Z5167 u86 86) u109 109) u115 115)⟩,⟨⟨(R u1 Z814 1),Z7550,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4733 u78 78) u86 86),(R (R Z5386 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5725 u103 103) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1358,Z3373,(R Z4905 u86 86)⟩,⟨⟨Z387,(R (R Z6873 u64 64) u128 128),Z387,Z387⟩,(R (R Z1813 u103 103) u107 107),Z3677,(R Z5034 u109 109)⟩,⟨⟨Z669,Z7242,Z669,Z669⟩,(R u106 Z2180 106),(R Z4182 u86 86),(R (R (R Z5218 u87 87) u91 91) u120 120)⟩,⟨⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R (R Z7632 u64 64) u128 128),(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,Z2670,(R (R (R Z4759 u78 78) u86 86) u107 107),(R (R Z5457 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5794 u107 107) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1472,Z3428,(R Z4930 u87 87)⟩,⟨⟨Z515,(R Z6942 u46 46),Z515,Z515⟩,(R u68 Z1851 68),Z3784,(R (R (R Z5070 u86 86) u87 87) u124 124)⟩,⟨⟨Z719,(R (R Z7331 u64 64) u128 128),Z719,Z719⟩,(R u106 Z2281 106),(R Z4302 u124 124),(R (R (R Z5277 u87 87) u107 107) u109 109)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u53 Z2754 53),(R (R Z4799 u78 78) u91 91),(R (R Z5489 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5561 u109 109) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1151 u55 55),(R (R Z7822 u64 64) u128 128),(R Z1151 u55 55),(R Z1151 u55 55)⟩,(R u57 Z2953 57),(R (R (R Z4851 u78 78) u103 103) u109 109)⟩,⟨⟨Z301,(R (R Z5835 u109 109) u124 124),Z301,Z301⟩,Z1533,Z3540,(R Z4968 u103 103)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R Z1971 u101 101) u118 118),Z3861,(R Z5131 u86 86)⟩,⟨⟨(R Z781 u32 32),(R Z7459 u95 95),(R Z781 u32 32),(R Z781 u32 32)⟩,(R u47 Z2463 47),(R (R Z4604 u107 107) u115 115),(R (R Z5308 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5677 u107 107) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1326,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z4879 u78 78) u109 109) u120 120)⟩,⟨⟨(R u4 Z352 4),Z6781,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u1 Z1663 1),Z3613,(R (R Z5008 u103 103) u120 120)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z2052,(R (R Z4032 u78 78) u115 115),(R (R Z5174 u86 86) u120 120)⟩,⟨⟨Z882,(R Z7574 u46 46),Z882,Z882⟩,Z2582,(R (R Z4742 u78 78) u107 107),(R (R Z5394 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5732 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1409,Z3384,(R (R Z4912 u86 86) u107 107)⟩,⟨⟨(R u65 Z415 65),Z6899,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1818,Z3696,(R Z5042 u115 115)⟩,⟨⟨Z707,(R (R Z7261 u46 46) u95 95),Z707,Z707⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z4198 u87 87),(R Z5228 u87 87)⟩,⟨⟨(R u4 Z978 4),(R (R Z7656 u46 46) u95 95),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2681,(R (R Z4766 u78 78) u86 86),(R (R Z5462 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5802 u107 107) u115 115),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R (R Z1497 u85 85) u95 95) u125 125),Z3446,(R Z4935 u87 87)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z6967 u46 46),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R u68 Z1859 68),Z3792,(R Z5082 u86 86)⟩,⟨⟨(R u47 Z723 47),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u47 Z723 47),(R u47 Z723 47)⟩,(R u106 Z2386 106),(R (R Z4350 u91 91) u115 115),(R (R (R Z5282 u87 87) u107 107) u124 124)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u53 Z2758 53),(R (R (R Z4808 u78 78) u91 91) u115 115),(R (R Z5506 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5568 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1207 u32 32),(R (R Z7836 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z3075 u59 59) u64 64),(R (R (R Z4855 u78 78) u103 103) u120 120)⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z5848 u120 120),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,Z1565,Z3575,(R Z4975 u120 120)⟩,⟨⟨(R u68 Z590 68),(R (R Z7067 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u47 Z1982 47),Z3873,(R (R Z5146 u86 86) u103 103)⟩,⟨⟨(R u96 Z790 96),(R Z7475 u46 46),(R u96 Z790 96),(R u96 Z790 96)⟩,Z2495,(R Z4674 u115 115),(R Z5355 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5687,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1336 u89 89) u122 122),Z3339,(R (R Z4885 u78 78) u120 120)⟩,⟨⟨(R u68 Z366 68),Z6808,(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1736 u42 42),Z3635,(R (R Z5024 u107 107) u115 115)⟩,⟨⟨Z654,(R Z7184 u46 46),Z654,Z654⟩,(R (R Z2079 u103 103) u120 120),(R Z4088 u107 107),(R (R Z5180 u86 86) u124 124)⟩,⟨⟨(R Z913 u86 86),(R (R Z7587 u64 64) u128 128),(R Z913 u86 86),(R Z913 u86 86)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R Z4746 u78 78) u115 115),(R (R Z5422 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5745 u103 103) u115 115),(R u68 Z162 68),(R u68 Z162 68)⟩,(R Z1420 u32 32),Z3412,(R (R Z4917 u86 86) u120 120)⟩,⟨⟨Z461,Z6910,Z461,Z461⟩,(R u4 Z1828 4),Z3729,(R Z5052 u120 120)⟩,⟨⟨Z711,(R (R Z7277 u64 64) u128 128),Z711,Z711⟩,(R u47 Z2196 47),(R Z4227 u87 87),(R (R Z5250 u87 87) u109 109)⟩,⟨⟨(R u4 Z986 4),Z7676,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z2716 u115 115) u124 124),(R (R Z4777 u78 78) u87 87),(R (R (R Z5477 u91 91) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5808 u107 107) u115 115) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1505,Z3471,Z4950⟩,⟨⟨(R u4 Z554 4),Z6980,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1864 68),Z3809,(R (R (R Z5094 u86 86) u91 91) u109 109)⟩,⟨⟨Z733,(R (R (R Z7394 u46 46) u64 64) u128 128),Z733,Z733⟩,(R u47 Z2403 47),(R Z4380 u103 103),(R (R (R Z5288 u87 87) u109 109) u120 120)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7762 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2878,(R (R Z4815 u78 78) u103 103),(R (R Z5533 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5654 u103 103) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),(R (R Z7848 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z3158,(R (R Z4869 u78 78) u107 107)⟩,⟨⟨(R u4 Z335 4),(R (R Z5869 u120 120) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u96 Z1644 96),Z3585,(R Z4993 u107 107)⟩,⟨⟨Z603,(R (R Z7117 u64 64) u128 128),Z603,Z603⟩,(R u47 Z1995 47),Z3877,(R (R (R Z5161 u86 86) u107 107) u120 120)⟩,⟨⟨(R u96 Z803 96),(R (R Z7488 u64 64) u128 128),(R u96 Z803 96),(R u96 Z803 96)⟩,(R (R Z2504 u111 111) u128 128),(R (R Z4694 u115 115) u120 120),(R Z5366 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5720 u103 103) u107 107) u115 115),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1343,Z3353,(R (R (R Z4895 u78 78) u115 115) u124 124)⟩,⟨⟨(R u68 Z373 68),(R (R Z6838 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1761,Z3644,(R Z5029 u109 109)⟩,⟨⟨Z660,(R (R Z7201 u64 64) u128 128),Z660,Z660⟩,(R u57 Z2095 57),(R Z4134 u86 86),(R (R (R Z5211 u87 87) u91 91) u103 103)⟩,⟨⟨Z938,(R (R (R Z7604 u64 64) u95 95) u128 128),Z938,Z938⟩,(R (R Z2639 u55 55) u59 59),(R (R Z4752 u78 78) u86 86),(R (R Z5445 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5789 u107 107) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1450,Z3422,(R Z4925 u87 87)⟩,⟨⟨(R u106 Z482 106),(R Z6923 u95 95),(R u106 Z482 106),(R u106 Z482 106)⟩,(R u4 Z1836 4),Z3756,(R (R (R Z5065 u86 86) u87 87) u109 109)⟩,⟨⟨(R u47 Z715 47),(R (R Z7292 u64 64) u128 128),(R u47 Z715 47),(R u47 Z715 47)⟩,Z2248,(R Z4246 u87 87),(R (R Z5261 u87 87) u103 103)⟩,⟨⟨(R u68 Z999 68),(R (R Z7687 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u53 Z2731 53),(R (R Z4782 u78 78) u87 87),(R (R (R Z5483 u91 91) u109 109) u115 115)⟩⟩,⟨⟨⟨Z248,(R (R Z5814 u107 107) u124 124),Z248,Z248⟩,Z1509,Z3505,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R u4 Z561 4),Z6999,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1924,Z3829,(R (R Z5100 u86 86) u91 91)⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R Z7414 u95 95),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,(R u47 Z2412 47),(R (R Z4520 u103 103) u107 107),(R (R Z5294 u87 87) u120 120)⟩,⟨⟨Z1093,(R Z7785 u95 95),Z1093,Z1093⟩,(R u57 Z2916 57),(R (R Z4822 u78 78) u120 120),(R (R Z5539 u103 103) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5556 u107 107) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R (R Z7802 u64 64) u128 128),Z1135,Z1135⟩,(R u57 Z2948 57),(R (R Z4845 u78 78) u120 120)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z5829 u109 109) u115 115) u124 124),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,Z1520,Z3536,(R (R Z4963 u91 91) u124 124)⟩,⟨⟨(R u68 Z577 68),Z7017,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1963,Z3858,(R (R Z5112 u86 86) u124 124)⟩,⟨⟨Z762,(R (R Z7452 u64 64) u128 128),Z762,Z762⟩,Z2454,(R (R Z4544 u103 103) u124 124),(R (R (R Z5303 u87 87) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5673 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1305,(R Z3183 u46 46),(R (R Z4876 u78 78) u109 109)⟩,⟨⟨(R u4 Z346 4),Z6767,(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3594,(R (R Z5003 u103 103) u107 107)⟩,⟨⟨Z637,(R Z7159 u46 46),Z637,Z637⟩,Z2038,(R (R Z3992 u78 78) u91 91),(R (R (R Z5169 u86 86) u109 109) u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z7556 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2560,(R (R Z4734 u78 78) u87 87),(R (R Z5387 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5728 u103 103) u109 109) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1363 u59 59),Z3375,(R (R Z4906 u86 86) u91 91)⟩,⟨⟨(R u1 Z389 1),(R (R Z6877 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1814 u103 103) u115 115),Z3689,(R Z5037 u115 115)⟩,⟨⟨(R Z676 u46 46),(R (R Z7247 u64 64) u128 128),(R Z676 u46 46),(R Z676 u46 46)⟩,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z4190 u87 87),(R (R Z5224 u87 87) u103 103)⟩,⟨⟨Z970,Z7641,Z970,Z970⟩,Z2671,(R (R (R Z4760 u78 78) u86 86) u109 109),(R (R (R Z5459 u91 91) u103 103) u115 115)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5797 u107 107) u115 115),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1473,Z3430,(R (R Z4932 u87 87) u115 115)⟩,⟨⟨Z518,Z6944,Z518,Z518⟩,(R u68 Z1853 68),Z3786,(R Z5074 u86 86)⟩,⟨⟨(R u47 Z720 47),(R (R Z7342 u64 64) u128 128),(R u47 Z720 47),(R u47 Z720 47)⟩,(R (R Z2293 u107 107) u124 124),(R Z4314 u91 91),(R (R Z5278 u87 87) u107 107)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7722 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u53 Z2755 53),(R (R (R Z4802 u78 78) u91 91) u103 103),(R (R Z5490 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5562 u109 109) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1155 u55 55),(R (R Z7826 u64 64) u128 128),(R Z1155 u55 55),(R Z1155 u55 55)⟩,Z3072,(R (R Z4852 u78 78) u103 103)⟩,⟨⟨Z302,(R Z5838 u115 115),Z302,Z302⟩,(R u96 Z1539 96),Z3543,(R Z4970 u107 107)⟩,⟨⟨(R u68 Z586 68),(R (R Z7036 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R Z1973 u101 101) u118 118),Z3862,(R (R Z5135 u86 86) u124 124)⟩,⟨⟨(R Z782 u32 32),(R (R (R Z7460 u64 64) u95 95) u128 128),(R Z782 u32 32),(R Z782 u32 32)⟩,Z2472,(R (R Z4606 u107 107) u120 120),(R (R Z5310 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5680 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1328,Z3319,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨(R u4 Z353 4),Z6787,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u65 Z1689 65),Z3620,(R (R Z5009 u103 103) u124 124)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z7172 u64 64) u128 128),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z2071,(R (R Z4036 u78 78) u120 120),(R Z5176 u86 86)⟩,⟨⟨Z885,Z7576,Z885,Z885⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R Z4743 u78 78) u109 109),(R Z5399 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5733 u103 103) u115 115),(R u4 Z157 4),(R u4 Z157 4)⟩,(R Z1415 u32 32),Z3385,(R (R Z4913 u86 86) u109 109)⟩,⟨⟨(R u65 Z418 65),Z6901,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u4 Z1822 4),Z3725,(R Z5044 u124 124)⟩,⟨⟨Z708,(R Z7263 u95 95),Z708,Z708⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R Z4212 u87 87) u103 103),(R (R Z5231 u87 87) u120 120)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z4769 u78 78) u87 87) u91 91),(R (R (R Z5473 u91 91) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5803 u107 107) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R (R Z1498 u85 85) u89 89) u125 125),Z3456,Z4940⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z6969,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u68 Z1860 68),Z3801,(R Z5086 u86 86)⟩,⟨⟨(R u47 Z724 47),(R Z7384 u46 46),(R u47 Z724 47),(R u47 Z724 47)⟩,(R u106 Z2391 106),(R (R Z4354 u91 91) u120 120),(R (R Z5283 u87 87) u107 107)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7747 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u53 Z2761 53),(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z5524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z5853 u115 115) u120 120),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,Z1567,Z3579,(R Z4976 u124 124)⟩,⟨⟨(R u68 Z592 68),(R (R Z7081 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1984,Z3874,(R (R (R Z5157 u86 86) u107 107) u109 109)⟩,⟨⟨(R u96 Z792 96),(R (R Z7478 u64 64) u128 128),(R u96 Z792 96),(R u96 Z792 96)⟩,Z2498,(R Z4678 u120 120),Z5356⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5688 u115 115),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1337 u89 89) u122 122),Z3341,(R (R Z4889 u78 78) u115 115)⟩,⟨⟨(R u68 Z367 68),Z6816,(R u68 Z367 68),(R u68 Z367 68)⟩,(R Z1738 u42 42),Z3637,(R (R Z5025 u107 107) u120 120)⟩,⟨⟨Z655,(R (R Z7187 u64 64) u128 128),Z655,Z655⟩,(R (R Z2080 u103 103) u120 120),(R Z4092 u109 109),(R (R (R Z5187 u86 86) u120 120) u124 124)⟩,⟨⟨(R Z915 u86 86),(R (R Z7596 u64 64) u128 128),(R Z915 u86 86),(R Z915 u86 86)⟩,Z2623,(R (R Z4747 u78 78) u120 120),(R (R Z5423 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5747 u103 103) u120 120) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u96 Z1431 96),Z3413,(R (R Z4918 u86 86) u124 124)⟩,⟨⟨(R Z462 u42 42),(R Z6913 u46 46),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u4 Z1831 4),Z3732,(R Z5054 u124 124)⟩,⟨⟨(R u47 Z712 47),(R (R Z7282 u64 64) u128 128),(R u47 Z712 47),(R u47 Z712 47)⟩,Z2198,(R Z4230 u87 87),(R Z5251 u87 87)⟩,⟨⟨(R u4 Z987 4),(R (R Z7677 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z4779 u78 78) u87 87) u115 115),(R (R (R Z5478 u91 91) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5809 u107 107) u115 115),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1506,Z3472,(R Z4952 u91 91)⟩,⟨⟨(R u4 Z555 4),(R (R Z6981 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u53 Z1874 53),Z3823,(R (R Z5095 u86 86) u91 91)⟩,⟨⟨Z736,(R (R Z7397 u64 64) u128 128),Z736,Z736⟩,(R u47 Z2405 47),Z4398,(R (R (R Z5289 u87 87) u109 109) u124 124)⟩,⟨⟨Z1087,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1087,Z1087⟩,(R (R Z2880 u55 55) u64 64),(R (R Z4817 u78 78) u107 107),(R Z5535 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5655 u103 103) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1288,Z1288⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z4871 u78 78) u107 107) u115 115)⟩,⟨⟨(R u4 Z339 4),(R (R Z6669 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u96 Z1646 96),Z3586,Z4995⟩,⟨⟨Z609,(R (R Z7127 u64 64) u128 128),Z609,Z609⟩,Z2030,Z3879,(R (R (R Z5162 u86 86) u107 107) u124 124)⟩,⟨⟨(R u96 Z804 96),Z7499,(R u96 Z804 96),(R u96 Z804 96)⟩,(R (R Z2505 u111 111) u128 128),(R (R Z4698 u115 115) u124 124),(R (R Z5370 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5721 u103 103) u107 107) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1346,Z3355,(R (R (R Z4898 u78 78) u120 120) u124 124)⟩,⟨⟨(R u68 Z377 68),(R Z6839 u95 95),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1782,Z3647,(R (R Z5031 u109 109) u115 115)⟩,⟨⟨Z663,Z7221,Z663,Z663⟩,(R u106 Z2173 106),(R (R Z4148 u86 86) u103 103),(R (R (R Z5213 u87 87) u91 91) u107 107)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z7617 u64 64) u128 128),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2666,(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z5446 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5791 u107 107) u109 109) u115 115),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1469,Z3424,(R (R Z4926 u87 87) u103 103)⟩,⟨⟨(R Z487 u78 78),(R Z6928 u46 46),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u4 Z1837 4),Z3757,(R (R Z5066 u86 86) u87 87)⟩,⟨⟨Z716,(R Z7298 u95 95),Z716,Z716⟩,(R Z2264 u42 42),(R Z4254 u91 91),(R (R (R Z5264 u87 87) u103 103) u120 120)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7696 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u53 Z2732 53),(R (R Z4784 u78 78) u91 91),(R (R (R Z5484 u91 91) u109 109) u120 120)⟩⟩,⟨⟨⟨Z250,(R (R Z5818 u109 109) u115 115),Z250,Z250⟩,Z1510,Z3527,(R (R Z4958 u91 91) u109 109)⟩,⟨⟨(R u4 Z563 4),(R (R Z7000 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1937,Z3830,(R (R Z5104 u86 86) u103 103)⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R (R Z7422 u64 64) u128 128),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,(R u47 Z2414 47),(R (R Z4524 u103 103) u109 109),(R Z5296 u87 87)⟩,⟨⟨Z1098,(R (R (R Z7786 u64 64) u95 95) u128 128),Z1098,Z1098⟩,(R u57 Z2926 57),(R (R Z4823 u78 78) u124 124),(R Z5540 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5557 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1137,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1137,Z1137⟩,(R u57 Z2950 57),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z5830 u109 109) u115 115),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,(R u96 Z1527 96),Z3538,(R Z4964 u91 91)⟩,⟨⟨(R u68 Z580 68),(R (R Z7021 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1965,Z3859,(R Z5113 u86 86)⟩,⟨⟨(R Z779 u32 32),(R Z7453 u95 95),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u47 Z2459 47),(R Z4548 u103 103),(R (R (R Z5304 u87 87) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5675 u107 107) u115 115),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1310,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R (R Z4877 u78 78) u109 109)⟩,⟨⟨(R u4 Z347 4),Z6768,(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3595,(R Z5005 u103 103)⟩,⟨⟨Z639,(R (R Z7162 u64 64) u128 128),Z639,Z639⟩,Z2042,(R (R Z4008 u78 78) u103 103),(R (R Z5170 u86 86) u109 109)⟩,⟨⟨Z864,(R (R (R Z7563 u46 46) u64 64) u128 128),Z864,Z864⟩,Z2576,(R (R Z4736 u78 78) u91 91),(R Z5388 u107 107)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z5729 u103 103) u109 109) u124 124),(R u4 Z148 4),(R u4 Z148 4)⟩,Z1394,Z3376,(R Z4907 u86 86)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1815 u107 107) u115 115),Z3690,(R Z5038 u120 120)⟩,⟨⟨Z705,(R (R Z7256 u64 64) u128 128),Z705,Z705⟩,(R u106 (R Z2184 u105 105) 106),(R (R Z4194 u87 87) u91 91),(R (R Z5226 u87 87) u107 107)⟩,⟨⟨(R u4 Z973 4),(R (R Z7642 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2675,(R (R (R Z4764 u78 78) u86 86) u120 120),(R (R (R Z5460 u91 91) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5798 u107 107) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3441,(R (R Z4933 u87 87) u120 120)⟩,⟨⟨(R Z540 u91 91),(R (R Z6945 u64 64) u128 128),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u68 Z1854 68),Z3787,(R (R Z5079 u86 86) u107 107)⟩,⟨⟨(R u47 Z721 47),(R (R Z7352 u64 64) u128 128),(R u47 Z721 47),(R u47 Z721 47)⟩,(R Z2320 u46 46),(R (R Z4328 u91 91) u103 103),(R (R (R Z5280 u87 87) u107 107) u115 115)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7726 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u53 Z2756 53),(R (R (R Z4804 u78 78) u91 91) u107 107),(R Z5492 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5563 u109 109) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R (R (R Z7829 u46 46) u64 64) u128 128),Z1182,Z1182⟩,(R (R Z3073 u59 59) u64 64),(R (R Z4853 u78 78) u103 103)⟩,⟨⟨Z303,(R (R Z5843 u115 115) u120 120),Z303,Z303⟩,(R (R Z1551 u78 78) u86 86),Z3550,(R Z4971 u109 109)⟩,⟨⟨(R u68 Z587 68),(R Z7049 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R Z1974 u101 101) u118 118),Z3866,(R (R (R Z5139 u86 86) u103 103) u107 107)⟩,⟨⟨(R Z783 u32 32),(R (R Z7467 u64 64) u128 128),(R Z783 u32 32),(R Z783 u32 32)⟩,Z2491,(R (R Z4612 u107 107) u124 124),Z5338⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5682 u109 109) u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1331,Z3331,(R (R Z4881 u78 78) u109 109)⟩,⟨⟨(R u68 Z361 68),(R (R Z6792 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1712,Z3632,(R Z5010 u103 103)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z7173,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R (R Z2077 u103 103) u120 120),(R (R Z4040 u78 78) u124 124),(R (R Z5178 u86 86) u115 115)⟩,⟨⟨Z888,(R (R Z7577 u64 64) u128 128),Z888,Z888⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z4744 u78 78),(R (R Z5412 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5734 u103 103) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1418,Z3386,(R Z4914 u86 86)⟩,⟨⟨(R u65 Z424 65),Z6902,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u4 Z1825 4),Z3726,(R (R Z5048 u115 115) u124 124)⟩,⟨⟨(R u47 Z709 47),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u47 Z709 47),(R u47 Z709 47)⟩,Z2191,(R (R Z4220 u87 87) u107 107),(R (R Z5247 u87 87) u103 103)⟩,⟨⟨(R u4 Z982 4),(R (R Z7666 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z4775 u78 78) u87 87) u107 107),(R (R Z5474 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5804 u107 107) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z3469,(R Z4944 u109 109)⟩,⟨⟨(R u4 Z548 4),(R (R Z6970 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1862 68),Z3803,(R (R Z5088 u86 86) u91 91)⟩,⟨⟨(R u47 Z725 47),(R (R Z7387 u64 64) u128 128),(R u47 Z725 47),(R u47 Z725 47)⟩,(R (R Z2398 u78 78) u109 109),(R (R Z4358 u91 91) u124 124),(R (R Z5285 u87 87) u109 109)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7753 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u53 Z2762 53),(R (R (R Z4810 u78 78) u91 91) u124 124),Z5525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5581 u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),(R (R Z7842 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R (R Z5863 u115 115) u120 120) u124 124),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,Z1570,Z3581,Z4977⟩,⟨⟨Z599,(R (R Z7094 u64 64) u128 128),Z599,Z599⟩,(R u47 Z1986 47),Z3875,(R (R Z5158 u86 86) u107 107)⟩,⟨⟨Z793,(R (R Z7482 u64 64) u128 128),Z793,Z793⟩,(R Z2502 u111 111),(R Z4682 u124 124),(R (R Z5364 u103 103) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5689 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1338 u89 89) u122 122),Z3351,(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R u68 Z371 68),Z6823,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u106 Z1752 106),Z3641,(R (R Z5026 u107 107) u124 124)⟩,⟨⟨Z657,(R Z7198 u46 46),Z657,Z657⟩,(R (R Z2081 u103 103) u120 120),(R Z4104 u115 115),(R (R Z5190 u86 86) u124 124)⟩,⟨⟨(R Z916 u86 86),(R Z7599 u95 95),(R Z916 u86 86),(R Z916 u86 86)⟩,(R (R Z2634 u55 55) u59 59),(R (R Z4748 u78 78) u124 124),(R Z5424 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5748 u103 103) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1444 u91 91) u124 124),Z3415,(R Z4919 u86 86)⟩,⟨⟨(R Z464 u42 42),(R (R Z6916 u64 64) u128 128),(R Z464 u42 42),(R Z464 u42 42)⟩,(R u4 Z1833 4),Z3733,(R (R (R Z5062 u86 86) u87 87) u103 103)⟩,⟨⟨Z713,(R (R Z7286 u64 64) u128 128),Z713,Z713⟩,(R u47 Z2207 47),(R (R Z4234 u87 87) u115 115),(R (R (R Z5259 u87 87) u103 103) u107 107)⟩,⟨⟨(R u4 Z989 4),(R (R Z7681 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u53 Z2722 53),(R (R (R Z4780 u78 78) u87 87) u120 120),(R (R Z5479 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5811 u107 107) u120 120) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1507,Z3489,(R Z4954 u91 91)⟩,⟨⟨(R u4 Z557 4),Z6990,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u53 Z1879 53),Z3826,(R (R Z5096 u86 86) u91 91)⟩,⟨⟨Z742,(R Z7402 u95 95),Z742,Z742⟩,(R u47 Z2406 47),(R Z4410 u124 124),(R (R Z5290 u87 87) u109 109)⟩,⟨⟨Z1088,(R (R Z7768 u64 64) u128 128),Z1088,Z1088⟩,(R (R Z2881 u55 55) u64 64),(R (R Z4818 u78 78) u109 109),(R (R Z5537 u103 103) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5657 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1299,(R Z3180 u64 64),(R (R (R Z4872 u78 78) u107 107) u120 120)⟩,⟨⟨(R u4 Z340 4),(R (R Z6747 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u96 Z1649 96),Z3589,(R Z4997 u115 115)⟩,⟨⟨Z615,(R (R Z7136 u64 64) u128 128),Z615,Z615⟩,Z2032,Z3881,(R (R Z5163 u86 86) u107 107)⟩,⟨⟨(R Z806 u78 78),(R (R Z7511 u64 64) u128 128),(R Z806 u78 78),(R Z806 u78 78)⟩,(R Z2506 u128 128),(R Z4702 u115 115),(R (R Z5382 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5722 u103 103) u107 107) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1347,Z3357,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨(R u68 Z378 68),(R (R Z6847 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1787,Z3651,(R (R Z5032 u109 109) u120 120)⟩,⟨⟨Z664,(R (R Z7226 u64 64) u128 128),Z664,Z664⟩,(R u106 Z2175 106),(R Z4166 u86 86),(R (R (R Z5214 u87 87) u91 91) u109 109)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7621,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2667,(R (R Z4754 u78 78) u86 86),(R (R (R Z5455 u91 91) u103 103) u107 107)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5792 u107 107) u109 109) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1470,Z3425,(R (R Z4928 u87 87) u107 107)⟩,⟨⟨Z493,(R (R Z6931 u64 64) u128 128),Z493,Z493⟩,(R u4 Z1838 4),Z3763,(R (R Z5067 u86 86) u87 87)⟩,⟨⟨Z717,(R Z7303 u46 46),Z717,Z717⟩,(R Z2266 u42 42),(R Z4294 u115 115),(R (R (R Z5265 u87 87) u103 103) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R Z7699 u95 95),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u53 Z2735 53),(R Z4785 u78 78),(R (R (R Z5485 u91 91) u109 109) u124 124)⟩⟩,⟨⟨⟨Z251,(R (R Z5819 u109 109) u120 120),Z251,Z251⟩,Z1517,Z3528,(R Z4959 u91 91)⟩,⟨⟨(R u4 Z564 4),(R (R Z7005 u46 46) u95 95),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1948 u46 46),Z3833,(R (R Z5107 u86 86) u109 109)⟩,⟨⟨(R (R Z757 u95 95) u111 111),Z7428,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,(R u47 Z2416 47),(R (R Z4536 u103 103) u115 115),(R (R Z5298 u87 87) u115 115)⟩,⟨⟨Z1100,(R (R (R Z7790 u64 64) u95 95) u128 128),Z1100,Z1100⟩,(R u57 Z2928 57),(R Z4824 u78 78),(R Z5552 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15623 ok15623)
