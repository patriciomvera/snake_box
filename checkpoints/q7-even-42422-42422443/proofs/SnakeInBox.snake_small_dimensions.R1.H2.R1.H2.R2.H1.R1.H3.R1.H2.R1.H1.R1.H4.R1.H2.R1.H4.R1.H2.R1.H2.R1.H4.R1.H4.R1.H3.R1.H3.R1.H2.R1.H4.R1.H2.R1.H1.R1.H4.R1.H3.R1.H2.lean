import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s14475 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125352782200932) (lf 155653) (lf 155653)) (lf 3691421747) (lf 108807751456828358694338600) (lf 119855827910746)) (node (node (lf 3154255887) (lf 6789077440436839301140) (lf 3154255887) (lf 3154255887)) (lf 8523341871) (lf 2007267) (lf 1035922480349102124)) (node (node (lf 10738679948) (lf 8191093047033168429088) (lf 10738679948) (lf 10738679948)) (lf 1062963875027697804) (lf 3424565) (lf 1026919679543509044)) (node (node (lf 7046897705) (lf 8191327243009885143088) (lf 7046897705) (lf 7046897705)) (lf 122060489244874) (lf 783720902088310828) (lf 102263038017594))) (node (node (node (lf 106501) (lf 7010483400919983849484) (lf 106501) (lf 106501)) (lf 93091568025198314593337364) (lf 614443) (lf 125353252028516)) (node (node (lf 14026940559) (lf 7674674278363839266836) (lf 14026940559) (lf 14026940559)) (lf 918844288368394372) (lf 2007269) (lf 837765196256067630)) (node (node (lf 6375530511) (lf 7231979448788838760480) (lf 6375530511) (lf 6375530511)) (lf 62128917192781) (lf 3424599) (lf 112158642372662)) (node (node (lf 11745468587) (lf 8191327254005001420868) (lf 11745468587) (lf 11745468587)) (lf 69825364451415) (lf 810743599364210734) (lf 112158642536524))) (node (node (node (lf 598033) (lf 7231952416195958210572) (lf 598033) (lf 598033)) (lf 93696104730989123407855638) (lf 7315693645) (lf 810742497369554988)) (node (node (lf 84023517546404981246148614) (lf 6789122477532624715798) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7047028807) (lf 13872496543863466164312) (lf 95665968250926)) (node (node (lf 1351717) (lf 792723698397610020) (lf 1351717) (lf 1351717)) (lf 729171) (lf 3457383) (lf 126451354222646)) (node (lf 130304007577741) (lf 1892579) (lf 98964972765236) (lf 117655798022230))) (node (node (node (lf 1646745) (lf 7231817309306648477710) (lf 1646745) (lf 1646745)) (lf 104466155454634) (lf 16040911023) (lf 8043744281021662281772)) (node (node (lf 12416393365) (lf 7969849206241004863510) (lf 12416393365) (lf 12416393365)) (lf 14698520779) (lf 3383707) (lf 918833288083767348)) (node (node (lf 88859811084653856798556166) (lf 7969930278730879074340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076770979996205891734) (lf 3252619) (lf 981886980865081402)) (node (lf 105015105904807) (lf 108203214782563847118798918) (lf 102263507845178) (lf 1035947769116541018)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452293894246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12148170915) (lf 1049465172316979368) (lf 119855828107354)) (node (node (lf 783705509597364358) (lf 720657308266528788) (lf 783705509597364358) (lf 783705509597364358)) (lf 1564849) (lf 2023603) (lf 6862999539014284247086)) (node (node (lf 2214813711) (lf 7231916398394055458848) (lf 2214813711) (lf 2214813711)) (lf 14027382927) (lf 3391803) (lf 98964503134260)) (node (node (lf 15637749927) (lf 7674701319752812838968) (lf 15637749927) (lf 15637749927)) (lf 999919527894007962) (lf 918828890909671468) (lf 8412679180088710447180))) (node (node (node (lf 1155205) (lf 8191075021639542636556) (lf 1155205) (lf 1155205)) (lf 134702591025301) (lf 1941707) (lf 126452763656294)) (node (node (lf 7674638256168252850316) (lf 936830091722719252) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1630279) (lf 8523817079) (lf 918829989951537198)) (node (node (lf 1318945) (lf 8191210140623480274976) (lf 1318945) (lf 1318945)) (lf 114912656949392) (lf 3539291) (lf 119853210615862)) (node (node (lf 11745452195) (lf 8560289168072744091736) (lf 11745452195) (lf 11745452195)) (lf 14967062742) (lf 1026916381478387758) (lf 1026932873683042380))) (node (node (node (lf 1187975) (lf 8191327223218675843084) (lf 1187975) (lf 1187975)) (lf 66524279136309) (lf 15906676909) (lf 981879282806997036)) (node (node (lf 1253401) (lf 7674566193072293806102) (lf 1253401) (lf 1253401)) (lf 7047094345) (lf 1007707) (lf 1026919677798301748)) (node (node (lf 99517413499043) (lf 8560081973902582349860) (lf 99517413499043) (lf 99517413499043)) (lf 5570600981) (lf 3285391) (lf 8456699958)) (node (lf 1062944631225090188) (lf 57731139018789) (lf 98964972961844) (lf 117655798153302))) (node (node (node (lf 9597722763) (lf 7231844330904412749838) (lf 9597722763) (lf 9597722763)) (lf 33539064504365) (lf 13577312605488510992432) (lf 8412697176895033917484)) (node (node (lf 6107389979) (lf 6493974574551758274586) (lf 6107389979) (lf 6107389979)) (lf 1663115) (lf 3326217) (lf 963869284357554228)) (node (node (lf 783718705347707014) (lf 7674674288259443916838) (lf 783718705347707014) (lf 783718705347707014)) (lf 66526963769431) (lf 3449251) (lf 1035930175722487866)) (node (lf 8781505959783715651750) (lf 9076870068535266394310) (lf 112159246516300) (lf 1035953265466703968)))) (node (node (node (node (lf 1335431) (lf 828759095103651888) (lf 1335431) (lf 1335431)) (lf 837768498751226002) (lf 909421) (lf 8053850117)) (node (node (lf 5435957263) (lf 8560009907512451268628) (lf 5435957263) (lf 5435957263)) (lf 104465954111648) (lf 1108019663920054450) (lf 837765192095285294)) (node (node (lf 6375612439) (lf 8560081971703559094304) (lf 6375612439) (lf 6375612439)) (lf 14966939791) (lf 3350935) (lf 102262098051126)) (node (node (lf 15637815465) (lf 972881979022753852) (lf 15637815465) (lf 15637815465)) (lf 794701) (lf 1026915281966759980) (lf 981896875395989580))) (node (node (node (lf 122887) (lf 7305649320498383061004) (lf 122887) (lf 122887)) (lf 1098977826827436180) (lf 1859787) (lf 9060679792)) (node (node (lf 10403094675) (lf 8191327227616722354196) (lf 10403094675) (lf 10403094675)) (lf 14430036163) (lf 8523800679) (lf 981880384734838830)) (node (node (lf 2617548835) (lf 8560172043696106668064) (lf 2617548835) (lf 2617548835)) (lf 680003) (lf 3514795) (lf 119855223881782)) (node (lf 6862972516324592599178) (lf 6510288977) (lf 95666438127662) (lf 112158642667596))) (node (node (node (lf 1187973) (lf 6493929531958414721038) (lf 1187973) (lf 1187973)) (lf 12416622761) (lf 1957999) (lf 8412553061706957799468)) (node (node (lf 5972893719) (lf 7969732112650693017622) (lf 5972893719) (lf 5972893719)) (lf 15638012103) (lf 14093884496544902529086) (lf 8412553066105004310580)) (node (node (lf 8412490009117514285188) (lf 7674674287159932289060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1761367) (lf 3457393) (lf 918836586081779770)) (node (lf 91277957943850287122169894) (lf 128108474179749) (lf 126452897726518) (lf 1035947767908532314))) (node (node (node (lf 11476787339) (lf 7969732108252646506510) (lf 11476787339) (lf 11476787339)) (lf 4228341815) (lf 958515) (lf 1026915279752134700)) (node (node (lf 14698111115) (lf 8191075029336124031002) (lf 14698111115) (lf 14698111115)) (lf 5436448837) (lf 3277077) (lf 981883682330198068)) (node (node (lf 1384489) (lf 7969849215037097885734) (lf 1384489) (lf 1384489)) (lf 119311374549144) (lf 3219847) (lf 8486529196882861523002)) (node (lf 8781505959233624260750) (lf 9076870067985174806694) (lf 112159246762060) (lf 126451354222688)))) (node (node (node (node (lf 1335443) (lf 6493893502061884063756) (lf 1335443) (lf 1335443)) (lf 33538930286629) (lf 909387) (lf 8926511200)) (node (node (lf 5436088337) (lf 7674584206371291693076) (lf 5436088337) (lf 5436088337)) (lf 8338874188302428700867) (lf 8121131061) (lf 95665565122606)) (node (node (lf 1812127759) (lf 7969822190140798730272) (lf 1812127759) (lf 1812127759)) (lf 1071978771065159822) (lf 3342663) (lf 112156629106742)) (node (node (lf 3959791659) (lf 7969876249829001691198) (lf 3959791659) (lf 3959791659)) (lf 6510338139) (lf 94565516541959) (lf 981896877409255500))) (node (node (node (lf 1171591) (lf 6789194529629104635916) (lf 1171591) (lf 1171591)) (lf 34638441930775) (lf 1941613) (lf 9060728952)) (node (node (lf 12147925139) (lf 7674539171474529533974) (lf 12147925139) (lf 12147925139)) (lf 1646665) (lf 7986667575) (lf 95665968119854)) (node (node (lf 11476983971) (lf 8560226086891635212320) (lf 11476983971) (lf 11476983971)) (lf 14430134467) (lf 3457381) (lf 8456503350)) (node (lf 33538393350157) (lf 12986944728738332016672) (lf 918833289090400308) (lf 981902374564741206))) (node (node (node (lf 1253521) (lf 7674521152677973508110) (lf 1253521) (lf 1253521)) (lf 94905178124558541550665754) (lf 8523735143) (lf 8412634126500250615852)) (node (node (lf 5973155865) (lf 7969822184643240591382) (lf 5973155865) (lf 5973155865)) (lf 15638077641) (lf 3227907) (lf 8043699249423435006004)) (node (node (lf 1368103) (lf 972867685371576356) (lf 1368103) (lf 1368103)) (lf 122610110882003) (lf 3424627) (lf 963872582892437562)) (node (lf 97318524510351) (lf 9003056068993060733092) (lf 918836587625283642) (lf 1026940569324912730))) (node (node (node (lf 13758505101) (lf 7969822180245194080270) (lf 13758505101) (lf 13758505101)) (lf 8523341883) (lf 811059) (lf 1026915280557473836)) (node (node (lf 10403094669) (lf 738678303845810208) (lf 10403094669) (lf 10403094669)) (lf 130306155323589) (lf 3309861) (lf 98963563479092)) (node (node (lf 7046766631) (lf 8560118009296671146032) (lf 7046766631) (lf 7046766631)) (lf 6107586635) (lf 3408255) (lf 1035930176393625658)) (node (lf 11879702697) (lf 66528037642343) (lf 117656804786262) (lf 8456634464))))) (node (node (node (node (node (lf 548869) (lf 125352782266468) (lf 548869) (lf 548869)) (lf 3959857203) (lf 108807751488355205487591464) (lf 1026940570734198874)) (node (node (lf 3154239499) (lf 6051252713483388846100) (lf 3154239499) (lf 3154239499)) (lf 12819325103) (lf 2007251) (lf 94566456623148)) (node (node (lf 10335977612) (lf 7010510433512864399392) (lf 10335977612) (lf 10335977612)) (lf 1062962225558880396) (lf 3424567) (lf 1035926877858742324)) (node (node (lf 11342766245) (lf 936849882932019256) (lf 11342766245) (lf 11342766245)) (lf 122060489244826) (lf 810742499852582956) (lf 102263038083130))) (node (node (node (lf 172037) (lf 7231844329804901122060) (lf 172037) (lf 172037)) (lf 101716973740181) (lf 109412288176133264657432618) (lf 125353386246244)) (node (node (lf 11879456909) (lf 7969822183543728963604) (lf 11879456909) (lf 11879456909)) (lf 1026930679425286276) (lf 2007221) (lf 837765196658720814)) (node (node (lf 6375858199) (lf 7305766425083811184672) (lf 6375858199) (lf 6375858199)) (lf 12396644407632368042000) (lf 3490135) (lf 1035945568885194806)) (node (node (lf 11611234467) (lf 8191327255104513048646) (lf 11611234467) (lf 11611234467)) (lf 8523604059) (lf 95666437537838) (lf 8486529206778466173004))) (node (node (node (lf 598041) (lf 1044912086343712780) (lf 598041) (lf 598041)) (lf 93696104730988573316399126) (lf 7315693613) (lf 8412526040109193527340)) (node (node (lf 83573018345606) (lf 7010483406417541988374) (lf 83573018345606) (lf 83573018345606)) (lf 5973286981) (lf 13872496543863466164280) (lf 95665968316462)) (node (node (lf 55528894341157) (lf 7010555471708161441828) (lf 55528894341157) (lf 55528894341157)) (lf 5973368901) (lf 3309929) (lf 126451891093558)) (node (lf 792728653582860428) (lf 1859779) (lf 1026919677798285317) (lf 117656200675414))) (node (node (node (lf 1646761) (lf 7674539167076483022862) (lf 1646761) (lf 1646761)) (lf 104466155454618) (lf 1958063) (lf 963864886311043116)) (node (node (lf 14563877013) (lf 7969930271034297679894) (lf 14563877013) (lf 14563877013)) (lf 13758980235) (lf 3211529) (lf 918833288486420532)) (node (node (lf 88859811120682653817520134) (lf 8191327236412815376420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076798001593970114710) (lf 3375481) (lf 981886981401952314)) (node (lf 96218744414351) (lf 108203214782563847118798886) (lf 102263507894330) (lf 119854821408858)))) (node (node (node (node (lf 1335429) (lf 8456700016) (lf 1335429) (lf 1335429)) (lf 12148170899) (lf 1049465172316979368) (lf 119855828156506)) (node (node (lf 1140973581) (lf 7010483405318030360596) (lf 1140973581) (lf 1140973581)) (lf 1564833) (lf 1859795) (lf 810743596881182766)) (node (node (lf 4228128795) (lf 7674638256163890004000) (lf 4228128795) (lf 4228128795)) (lf 16040845521) (lf 3440955) (lf 98964503199796)) (node (node (lf 11879653541) (lf 7969876246530466807864) (lf 11879653541) (lf 11879653541)) (lf 794715) (lf 963864884028997637) (lf 963882477960216652))) (node (node (node (lf 1220741) (lf 8560009903114404757516) (lf 1220741) (lf 1220741)) (lf 828761849185206420) (lf 1941675) (lf 126452897874022)) (node (node (lf 1204243) (lf 972858889278554132) (lf 1204243) (lf 1204243)) (lf 12027664485213765386246) (lf 8121147495) (lf 963865985822670894)) (node (node (lf 1319065) (lf 8560145022098342395936) (lf 1319065) (lf 1319065)) (lf 1728595) (lf 3318163) (lf 1026940568519524406)) (node (lf 12550791339) (lf 6510338137) (lf 95666438012974) (lf 1035940071998275660))) (node (node (node (lf 1253511) (lf 5682272792713718054926) (lf 1253511) (lf 1253511)) (lf 11511025036863824265240) (lf 1941709) (lf 1026915279751790636)) (node (node (lf 1677910037) (lf 7969714098252183502870) (lf 1677910037) (lf 1677910037)) (lf 7047159881) (lf 1007675) (lf 98963563135028)) (node (node (lf 125906229436579) (lf 828752495416639524) (lf 125906229436579) (lf 125906229436579)) (lf 729157) (lf 3375473) (lf 7896125300132025040954)) (node (lf 1062946280693858444) (lf 107598678076773038304280644) (lf 98965107179572) (lf 117656200806486))) (node (node (node (lf 10403029131) (lf 7674566188674247294990) (lf 10403029131) (lf 10403029131)) (lf 173726931255340) (lf 13577312605488510795824) (lf 981879284283686956)) (node (node (lf 12550627475) (lf 7010483408616565243930) (lf 12550627475) (lf 12550627475)) (lf 14698504387) (lf 3195149) (lf 963869284760207412)) (node (node (lf 1035920284480454790) (lf 8560118003799113007142) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8120967257) (lf 3473785) (lf 102262098362426)) (node (lf 8781442908838841073806) (lf 9076870068535266394278) (lf 1026932874152804428) (lf 125351842578528)))) (node (node (node (node (lf 1597575) (lf 104460248924220) (lf 1597575) (lf 1597575)) (lf 1482805) (lf 893003) (lf 8926462048)) (node (node (lf 2214731789) (lf 6493992585651732906004) (lf 2214731789) (lf 2214731789)) (lf 13356277955) (lf 2007157) (lf 918829986595913774)) (node (node (lf 4228128783) (lf 828750296393383968) (lf 4228128783) (lf 4228128783)) (lf 14966907023) (lf 3547567) (lf 102262634922038)) (node (node (lf 15637881001) (lf 972885277557686332) (lf 15637881001) (lf 15637881001)) (lf 1826911) (lf 1026915282100977708) (lf 8412697194487219961932))) (node (node (node (lf 188423) (lf 7674584201973245181964) (lf 188423) (lf 188423)) (lf 1098979476296204436) (lf 1859755) (lf 8926511216)) (node (node (lf 14161191059) (lf 5903651740395191353366) (lf 14161191059) (lf 14161191059)) (lf 15503777987) (lf 8523800663) (lf 1026916379263762478)) (node (node (lf 2885984291) (lf 8560181050895361425440) (lf 2885984291) (lf 2885984291)) (lf 679955) (lf 3375461) (lf 125351037239350)) (node (lf 1417261) (lf 6510288929) (lf 98965106638900) (lf 112158642733132))) (node (node (node (lf 1253509) (lf 7010438366023221690382) (lf 1253509) (lf 1253509)) (lf 101716906541208) (lf 7584211047) (lf 837764096207568940)) (node (node (lf 2214797333) (lf 7674593214670058078230) (lf 2214797333) (lf 2214797333)) (lf 14027399365) (lf 14093884496544902398014) (lf 837768494254080052)) (node (node (lf 8412526037914533249156) (lf 7969822192339821985828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48934106488855) (lf 3482023) (lf 918836587021303866)) (node (lf 91277957943850287122169870) (lf 9003074085041039229124) (lf 8926396470) (lf 119854284406874))) (node (node (node (lf 11476885643) (lf 7010555459613533536270) (lf 11476885643) (lf 11476885643)) (lf 69823216705591) (lf 974947) (lf 94565516967980)) (node (node (lf 14698373275) (lf 8191327230915257237530) (lf 14698373275) (lf 14698373275)) (lf 5436448781) (lf 3277079) (lf 981883682867068980)) (node (node (lf 2751782949) (lf 8191327237512327004198) (lf 2751782949) (lf 2751782949)) (lf 14564262040) (lf 3416479) (lf 1026922977138868282)) (node (lf 1450033) (lf 1908841) (lf 981902375571374166) (lf 126451891093600)))) (node (node (node (node (lf 1597587) (lf 6051207673089068548108) (lf 1597587) (lf 1597587)) (lf 33538930286613) (lf 909355) (lf 9060728928)) (node (node (lf 5436219409) (lf 7969732111551181389844) (lf 5436219409) (lf 5436219409)) (lf 1613893) (lf 958565) (lf 95665967775790)) (node (node (lf 4228079639) (lf 936836688792485920) (lf 4228079639) (lf 4228079639)) (lf 1071978771065127054) (lf 3260753) (lf 1026932871938015286)) (node (node (lf 3959808043) (lf 7969930293024530235454) (lf 3959808043) (lf 3959808043)) (lf 69825498701911) (lf 94566926450732) (lf 1026932871938179148))) (node (node (node (lf 1237127) (lf 7969786150348663422988) (lf 1237127) (lf 1237127)) (lf 31339772698647) (lf 7584194661) (lf 783720896786710572)) (node (node (lf 12147957909) (lf 6051252714582900473878) (lf 12147957909) (lf 12147957909)) (lf 4899528773) (lf 16577781975) (lf 1026916380605972526)) (node (node (lf 12013854883) (lf 8191327234213792120864) (lf 12013854883) (lf 12013854883)) (lf 14430134419) (lf 3359079) (lf 125351842578486)) (node (lf 33538124849165) (lf 827491) (lf 963869282075574277) (lf 981902374967394390))) (node (node (node (lf 1384593) (lf 7969669057857863204878) (lf 1384593) (lf 1384593)) (lf 94905178124558541550600218) (lf 7449927727) (lf 918828889500385324)) (node (node (lf 10268893333) (lf 8191183113528157863958) (lf 10268893333) (lf 10268893333)) (lf 1663051) (lf 3293443) (lf 918833286473154612)) (node (node (lf 30239724216359) (lf 7969849213937586257956) (lf 30239724216359) (lf 30239724216359)) (lf 122610110881991) (lf 3473779) (lf 963872583295090746)) (node (lf 97318524477583) (lf 9003074083391570215076) (lf 963872580610506757) (lf 1026940569861783642))) (node (node (node (lf 13758734477) (lf 7969849201842958352398) (lf 13758734477) (lf 13758734477)) (lf 4228309039) (lf 679987) (lf 1026915281094344748)) (node (node (lf 87971266199692) (lf 7010501426313609642016) (lf 87971266199692) (lf 87971266199692)) (lf 114912724033677) (lf 3227943) (lf 98964100350004)) (node (node (lf 7046766629) (lf 1044931877553012784) (lf 7046766629) (lf 7046766629)) (lf 104576584825607806998102042) (lf 3441023) (lf 1035930176930496570)) (node (lf 11879702673) (lf 66528037642341) (lf 117656670634070) (lf 8456700000))))) (node (node (node (node (node (lf 548883) (lf 126451891175526) (lf 548883) (lf 548883)) (lf 3959873587) (lf 128108541542600) (lf 1026940570868416602)) (node (node (lf 9961448974183116652550) (lf 6493974571253223391252) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12819316910) (lf 2007219) (lf 94566456688684)) (node (node (lf 10738630796) (lf 792721499374354464) (lf 10738630796) (lf 10738630796)) (lf 14027415695) (lf 3277113) (lf 1035926878798266420)) (node (node (lf 11879653543) (lf 972878680487854136) (lf 11879653543) (lf 11879653543)) (lf 122060489179290) (lf 94566925910060) (lf 8043744298613848326220))) (node (node (node (lf 303109) (lf 7674566187574735667212) (lf 303109) (lf 303109)) (lf 99517816152213) (lf 1958125) (lf 125353252077668)) (node (node (lf 14026940557) (lf 8560117993903508357140) (lf 14026940557) (lf 14026940557)) (lf 1026932878448541828) (lf 16443547829) (lf 918829987938271278)) (node (node (lf 10551960982613844508694) (lf 7674701306558673305632) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 14027432137) (lf 3391835) (lf 117655797940278)) (node (node (lf 12550774955) (lf 8191327260602071187536) (lf 12550774955) (lf 12550774955)) (lf 8523604055) (lf 837765197128482862) (lf 1026932872743518284))) (node (node (node (lf 598057) (lf 7969849200743446724620) (lf 598057) (lf 598057)) (lf 1515577) (lf 1941733) (lf 810742498443296812)) (node (node (lf 963853893275631750) (lf 7231844335302459260950) (lf 963853893275631750) (lf 963853893275631750)) (lf 7047028805) (lf 13872496543863466033208) (lf 981883680853508148)) (node (node (lf 88253503491431971867082756) (lf 7969786163542802956324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5973368853) (lf 3391851) (lf 8053981238)) (node (lf 1062946280693907620) (lf 1859747) (lf 1026919680013271092) (lf 1026938371241181270))) (node (node (node (lf 7379454317793767374980) (lf 6493974567954688507918) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 104466155389082) (lf 62129454063665) (lf 963864886713696300)) (node (node (lf 14564139161) (lf 8191327228716233981974) (lf 14564139161) (lf 14564139161)) (lf 1663171) (lf 3260681) (lf 8043744285419708792884)) (node (node (lf 96218610196643) (lf 6789194543922755797030) (lf 96218610196643) (lf 96218610196643)) (lf 6510288983) (lf 3408249) (lf 981886981804605498)) (node (lf 105015105904783) (lf 135805324288167) (lf 963882479503720524) (lf 119855224062042)))) (node (node (node (node (lf 1138823) (lf 972859989528608790) (lf 1138823) (lf 1138823)) (lf 12550824099) (lf 128108541313192) (lf 125353386082400)) (node (node (lf 2214731791) (lf 7674566191972782178324) (lf 2214731791) (lf 2214731791)) (lf 1515697) (lf 1859763) (lf 810743597954924590)) (node (node (lf 2214780943) (lf 7969786161343779700768) (lf 2214780943) (lf 2214780943)) (lf 14966988943) (lf 3522875) (lf 102261024309302)) (node (node (lf 12416524453) (lf 8191327247407931654200) (lf 12416524453) (lf 12416524453)) (lf 6510305357) (lf 981879285692973100) (lf 963882478497087564))) (node (node (node (lf 1351813) (lf 6789140486433576091660) (lf 1351813) (lf 1351813)) (lf 1098979476296319140) (lf 1958091) (lf 126452897923174)) (node (node (lf 1543675923) (lf 1044916484390223892) (lf 1543675923) (lf 1543675923)) (lf 12027736550504384708614) (lf 8121147479) (lf 981880382721572910)) (node (node (lf 1319057) (lf 7674728328156437577760) (lf 1319057) (lf 1319057)) (lf 712787) (lf 3375457) (lf 119854284357686)) (node (lf 12550758563) (lf 6510338129) (lf 95666572230702) (lf 1035940072535146572))) (node (node (node (lf 1384583) (lf 5903633721598635327502) (lf 1384583) (lf 1384583)) (lf 11511308765289750265880) (lf 1941677) (lf 94566053494828)) (node (node (lf 2214797335) (lf 8191075027137100775446) (lf 2214797335) (lf 2214797335)) (lf 13490512069) (lf 1999084) (lf 98964502659124)) (node (node (lf 99517413531813) (lf 7010591500505180471332) (lf 99517413531813) (lf 99517413531813)) (lf 729109) (lf 3408241) (lf 8043699252721969889338)) (node (lf 1433647) (lf 107598678076773038304280612) (lf 98964973010996) (lf 117656200872022))) (node (node (node (lf 13624254603) (lf 7969714093854136991758) (lf 13624254603) (lf 13624254603)) (lf 1564735) (lf 13577312605488242360368) (lf 981879284820557868)) (node (node (lf 14698111123) (lf 7231844337501482516506) (lf 14698111123) (lf 14698111123)) (lf 14698504331) (lf 3211535) (lf 981883681256456244)) (node (node (lf 1035923583082487942) (lf 972868784883204134) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14564376776) (lf 3506553) (lf 102262635233338)) (node (lf 8781505959783715651726) (lf 8781695141208057757862) (lf 1035940073541779532) (lf 125352379449440)))) (node (node (node (node (lf 1204363) (lf 972881979761164350) (lf 1204363) (lf 1204363)) (lf 31339638579237) (lf 892971) (lf 8053850119)) (node (node (lf 3288473613) (lf 738671706776043540) (lf 3288473613) (lf 3288473613)) (lf 13624713411) (lf 8121131109) (lf 981880382318624814)) (node (node (lf 6375612431) (lf 7010591498306157215776) (lf 6375612431) (lf 6375612431)) (lf 999913480043151502) (lf 3162439) (lf 102263037575222)) (node (node (lf 1400875) (lf 972891874627551292) (lf 1400875) (lf 1400875)) (lf 53332690034775) (lf 94565516541957) (lf 981896876469731404))) (node (node (node (lf 319495) (lf 7969732107153134878732) (lf 319495) (lf 319495)) (lf 31339772796967) (lf 1663147) (lf 9060728944)) (node (node (lf 10403111059) (lf 7010456384819777716246) (lf 10403111059) (lf 10403111059)) (lf 15503909063) (lf 8523800631) (lf 95665028595758)) (node (node (lf 11208532131) (lf 7969930276531855818784) (lf 11208532131) (lf 11208532131)) (lf 5839151171) (lf 3391845) (lf 7516979254)) (node (lf 33538393350181) (lf 6510223393) (lf 837768495663366196) (lf 981902372954128470))) (node (node (node (lf 1384581) (lf 7231799294908138962958) (lf 1384581) (lf 1384581)) (lf 33539064487963) (lf 8523751535) (lf 837764096744439852)) (node (node (lf 3825410069) (lf 7010555464011580047382) (lf 3825410069) (lf 3825410069)) (lf 15638012101) (lf 14093884496544365527102) (lf 837768494790950964)) (node (node (lf 8412526040113556504708) (lf 882795691481989156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103367511432038939215151126) (lf 3359091) (lf 963872581281824826)) (node (lf 91277957943849737030778894) (lf 9003074085041039229092) (lf 8926462006) (lf 119854821277786))) (node (node (node (lf 81000834017446539126980612) (lf 7674638246268285353998) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4228341807) (lf 974931) (lf 94566053838892)) (node (node (lf 981886983751221386) (lf 6493992592248802672672) (lf 981886983751221386) (lf 981886983751221386)) (lf 5167947789) (lf 3490079) (lf 981883683269722164)) (node (node (lf 3288670247) (lf 828759092486406192) (lf 3288670247) (lf 3288670247)) (lf 1794139) (lf 3359103) (lf 1026922977675739194)) (node (lf 62125695688749) (lf 62129454243941) (lf 117656804655190) (lf 126452293746784)))) (node (node (node (node (lf 1597603) (lf 6051252709085342334988) (lf 1597603) (lf 1597603)) (lf 31339638464533) (lf 811083) (lf 125353251962980)) (node (node (lf 9731956877) (lf 8560027921910960783380) (lf 9731956877) (lf 9731956877)) (lf 6778626117) (lf 7852564533) (lf 8412553062806469427246)) (node (node (lf 4228079631) (lf 972865486348320800) (lf 4228079631) (lf 4228079631)) (lf 1071978770662473870) (lf 3359063) (lf 112157702848566)) (node (node (lf 3959775267) (lf 8191327250706466537534) (lf 3959775267) (lf 3959775267)) (lf 6510338135) (lf 94567060668460) (lf 112157703012428))) (node (node (node (lf 1368199) (lf 8191147079233580695564) (lf 1368199) (lf 1368199)) (lf 34638307581975) (lf 7584194637) (lf 6862972516317008347180)) (node (node (lf 810731505810817156) (lf 6125039690877872898070) (lf 810731505810817156) (lf 810731505810817156)) (lf 5436416071) (lf 16577773782) (lf 1026916381008625710)) (node (node (lf 12013887651) (lf 8560262115688654241824) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 3408231) (lf 125352379449398)) (node (lf 97318390292621) (lf 843875) (lf 981883683739484212) (lf 1026938369496318038))) (node (node (node (lf 1646737) (lf 5903651735997144842254) (lf 1646737) (lf 1646737)) (lf 94905178124557991190806554) (lf 8523735087) (lf 918828890037256236)) (node (node (lf 12416393367) (lf 972859988790181910) (lf 12416393367) (lf 12416393367)) (lf 1679563) (lf 3416479) (lf 8412634130898297126964)) (node (node (lf 30239724199971) (lf 8191210142822503530532) (lf 30239724199971) (lf 30239724199971)) (lf 135804653084887) (lf 3506547) (lf 981886979791339578)) (node (lf 105015240155279) (lf 1892455) (lf 1026922978548154426) (lf 1026940570264436826))) (node (node (node (lf 7527046280383705464964) (lf 8191327224318187470862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 69823216672815) (lf 111830139851395718072385586) (lf 1026915281496997932)) (node (node (lf 87971266199692) (lf 7231862355198526914592) (lf 87971266199692) (lf 87971266199692)) (lf 130306155323533) (lf 3309863) (lf 98964503003188)) (node (node (lf 3825606697) (lf 7969849220534656024624) (lf 3825606697) (lf 3825606697)) (lf 122610245066907) (lf 3473791) (lf 1035930177333149754)) (node (lf 797232803100295312) (lf 66527500738601) (lf 117656804851798) (lf 1035953266137808996))))) (node (node (node (node (node (lf 548899) (lf 126452293828710) (lf 548899) (lf 548899)) (lf 12550840499) (lf 128108541542568) (lf 119855828041818)) (node (node (lf 11745239183) (lf 6789122476433113088020) (lf 11745239183) (lf 11745239183)) (lf 1564857) (lf 2023635) (lf 810743594062610478)) (node (node (lf 2214813719) (lf 7010555469509138186272) (lf 2214813719) (lf 2214813719)) (lf 14966988999) (lf 3359035) (lf 98964100481076)) (node (node (lf 12416524455) (lf 1044936275599523896) (lf 12416524455) (lf 12416524455)) (lf 120410617757850) (lf 837764097616855084) (lf 963882476886474828))) (node (node (node (lf 565253) (lf 7969714092754625363980) (lf 565253) (lf 565253)) (lf 101716973625493) (lf 1941731) (lf 125353386295396)) (node (node (lf 14027202705) (lf 882786895388966932) (lf 14027202705) (lf 14027202705)) (lf 1026932878649892996) (lf 2023543) (lf 918829989548884014)) (node (node (lf 10551960982613844508686) (lf 7969849211738563002400) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 14027432081) (lf 3440987) (lf 117656200593462)) (node (node (lf 11611234443) (lf 8560262142076933308496) (lf 11611234443) (lf 11611234443)) (lf 14967070935) (lf 95666572099630) (lf 1026932873280389196))) (node (node (node (lf 79791760605869320014184452) (lf 7969930265536739541004) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 31339772813337) (lf 15906676941) (lf 810742499382820908)) (node (node (lf 117657878806662) (lf 7305631311597431685142) (lf 117657878806662) (lf 117657878806662)) (lf 5973352521) (lf 1040507) (lf 98962489393204)) (node (node (lf 88255274414891845003001860) (lf 8191147092427720228900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 680005) (lf 3457387) (lf 8456634422)) (node (lf 1062946280693907596) (lf 1876069) (lf 98964972896308) (lf 1035945570093285462))) (node (node (node (lf 1006739467) (lf 7010483402019495477262) (lf 1006739467) (lf 1006739467)) (lf 102816283967642) (lf 13577312605488510992464) (lf 981879283209945132)) (node (node (lf 1269787) (lf 8560262110191096102934) (lf 1269787) (lf 1269787)) (lf 1794251) (lf 3293449) (lf 963869282746941492)) (node (node (lf 127005338427555) (lf 8560081975002093977638) (lf 127005338427555) (lf 127005338427555)) (lf 8120901719) (lf 3424633) (lf 1026922976333529146)) (node (lf 105015105872015) (lf 128108608413863) (lf 981896878013235276) (lf 119855224127578)))) (node (node (node (node (lf 1204359) (lf 972868785621631014) (lf 1204359) (lf 1204359)) (lf 12550824083) (lf 128108407095464) (lf 126452897726560)) (node (node (lf 3288473615) (lf 8191075026037589147668) (lf 3288473615) (lf 3288473615)) (lf 1515681) (lf 1728691) (lf 810743598894448686)) (node (node (lf 4228128791) (lf 8191147090228696973344) (lf 4228128791) (lf 4228128791)) (lf 16040730767) (lf 3244349) (lf 1026922976333217846)) (node (node (lf 15637749925) (lf 882809985133166652) (lf 15637749925) (lf 15637749925)) (lf 745549) (lf 1026915279751708677) (lf 963882478899740748))) (node (node (node (lf 1613957) (lf 738667308729532428) (lf 1613957) (lf 1613957)) (lf 1098979476296319124) (lf 1958059) (lf 8926462064)) (node (node (lf 10134659219) (lf 7969849205141493235732) (lf 10134659219) (lf 10134659219)) (lf 15503794375) (lf 8121147447) (lf 981880384332185646)) (node (node (lf 1335331) (lf 8191237162221244547104) (lf 1335331) (lf 1335331)) (lf 745555) (lf 3490145) (lf 119854821228598)) (node (lf 12550758539) (lf 6510338081) (lf 95666438078510) (lf 112158240014412))) (node (node (node (lf 1646727) (lf 6124994650483552600078) (lf 1646727) (lf 1646727)) (lf 11511308765289616048152) (lf 15906480301) (lf 94566456148012)) (node (node (lf 3825410071) (lf 8560009908611962896406) (lf 3825410071) (lf 3825410071)) (lf 14027399367) (lf 14093884496544902529118) (lf 837768493180338228)) (node (node (lf 125906229502117) (lf 7231952429390097743908) (lf 125906229502117) (lf 125906229502117)) (lf 565269) (lf 3441009) (lf 918836585008037946)) (node (lf 26941189316623) (lf 107598678076771388835266596) (lf 125353251864630) (lf 1026940568519573594))) (node (node (node (lf 10403045515) (lf 8191075022739054264334) (lf 10403045515) (lf 10403045515)) (lf 34638576148527) (lf 13577312604388730732592) (lf 981879285223211052)) (node (node (lf 12550627467) (lf 7674566195271317061658) (lf 12550627467) (lf 12550627467)) (lf 1679437) (lf 3178773) (lf 8412697181293080428596)) (node (node (lf 1035923583015338118) (lf 7674701309857208188966) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14564376728) (lf 3187075) (lf 102263037886522)) (node (lf 8781505959783715618958) (lf 9076843046387410583718) (lf 112159112495180) (lf 125352782102624)))) (node (node (node (node (lf 1335435) (lf 5903597691702104670220) (lf 1335435) (lf 1335435)) (lf 31339638579221) (lf 909411) (lf 9060679776)) (node (node (lf 3288604689) (lf 7231862348601457147924) (lf 3288604689) (lf 3288604689)) (lf 14161584323) (lf 991349) (lf 1026916379263418414)) (node (node (lf 6375858209) (lf 7305739403486046912544) (lf 6375858209) (lf 6375858209)) (lf 1071971074081079438) (lf 3260743) (lf 981896874993221686)) (node (node (lf 3154485291) (lf 999917870841004092) (lf 3154485291) (lf 3154485291)) (lf 69825498701915) (lf 94566926385196) (lf 981896877006602316))) (node (node (node (lf 581639) (lf 8191093036038052151308) (lf 581639) (lf 581639)) (lf 34638441930791) (lf 1071986468854513834) (lf 8926511224)) (node (node (lf 10182836929063844724740) (lf 7231817313704694988822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8486466154191170060422) (lf 7986798647) (lf 95665565466670)) (node (node (lf 11476967587) (lf 8191291205416773091360) (lf 11476967587) (lf 11476967587)) (lf 14698602707) (lf 3424613) (lf 8053850166)) (node (lf 26941055082509) (lf 53332287299617) (lf 918833288956182580) (lf 8412697199984778100822))) (node (node (node (lf 1646725) (lf 7305586271203111387150) (lf 1646725) (lf 1646725)) (lf 94905178124558541550665770) (lf 7584210991) (lf 837764097147093036)) (node (node (lf 3825475609) (lf 7674674279463350894614) (lf 3825475609) (lf 3825475609)) (lf 14564335817) (lf 115457101795695841518534718) (lf 837768495193604148)) (node (node (lf 8412526040113757855876) (lf 936838887815741476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103367511432038389123694614) (lf 3391859) (lf 963872582355566650)) (node (lf 97318524510375) (lf 8707908163813707907236) (lf 8926511158) (lf 119855223930970))) (node (node (node (lf 9887797121270329483268) (lf 7674674275065304383502) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69823216705583) (lf 974899) (lf 94566456492076)) (node (node (lf 10805797005) (lf 6789140497428692369440) (lf 10805797005) (lf 10805797005)) (lf 114912724082829) (lf 3260709) (lf 1026919677798645812)) (node (node (lf 3825541159) (lf 7231952435987167510576) (lf 3825541159) (lf 3825541159)) (lf 6376087627) (lf 3383707) (lf 1026922978078392378)) (node (lf 11879702701) (lf 66527500755045) (lf 1026938371845161046) (lf 8053981280)))) (node (node (node (node (lf 7158066364012550996100) (lf 6493974566855176880140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 33538661720085) (lf 811051) (lf 125353386180708)) (node (node (lf 11879456911) (lf 7231952420594004721684) (lf 11879456911) (lf 11879456911)) (lf 125907840311491) (lf 958517) (lf 837765195719196718)) (node (node (lf 4228046863) (lf 999887084515196960) (lf 4228046863) (lf 4228046863)) (lf 1712209) (lf 3408215) (lf 112158239719478)) (node (node (lf 3959775243) (lf 8560262132181328658494) (lf 3959775243) (lf 3959775243)) (lf 8523620447) (lf 94566926499884) (lf 112158239883340))) (node (node (node (lf 1630343) (lf 8560081960708442816524) (lf 1630343) (lf 1630343)) (lf 93696104730989123407855654) (lf 7584194605) (lf 783720901618548780)) (node (node (lf 5838921751) (lf 6493974572352735019030) (lf 5838921751) (lf 5838921751)) (lf 5973286983) (lf 66527500640313) (lf 1035923579323858990)) (node (node (lf 8338730055520019054755) (lf 6789194542823244169252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698569875) (lf 3424615) (lf 125352782102582)) (node (lf 97318390243469) (lf 1876195) (lf 981883683873701940) (lf 117655261151318))) (node (node (node (lf 1384601) (lf 7010456380421731205134) (lf 1384601) (lf 1384601)) (lf 105015911211163) (lf 1958119) (lf 918828890439909420)) (node (node (lf 14563877015) (lf 7674701301061115166742) (lf 14563877015) (lf 14563877015)) (lf 13758980291) (lf 3514795) (lf 918833287546896436)) (node (node (lf 56628540203047) (lf 8560172045895129923620) (lf 56628540203047) (lf 56628540203047)) (lf 9076798002144061571270) (lf 3539315) (lf 8412697184591615311930)) (node (lf 131403519221903) (lf 57731273252903) (lf 102263507779642) (lf 1035947768579670106))) (node (node (node (lf 1171471) (lf 5903633724897170210836) (lf 1171471) (lf 1171471)) (lf 8523341879) (lf 2023669) (lf 1035922479812231212)) (node (node (lf 10738679956) (lf 7969732118148251156512) (lf 10738679956) (lf 10738679956)) (lf 1062963875027697860) (lf 3457327) (lf 1026919678603984948)) (node (node (lf 7046832169) (lf 7969930285327948841008) (lf 7046832169) (lf 7046832169)) (lf 122610245001371) (lf 3506559) (lf 102262635364410)) (node (lf 1466419) (lf 66528037642281) (lf 119855693693018) (lf 125352379547748))))))
set_option maxRecDepth 524288 in
private def p14475 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xba6174835487df0fa41f7842508c2273c291816893a311841f449bf81e6101a291c13507a913a629184e891db06240b445318a62158a26bc4c704f2080c26b85570af1239e122822c911301bc0444741834a099a0f7c565098905ae0f681ef035205aa2bbc93d11ce043c4cf457387ee158622085608ad306ac13041fb83f607e40324567892e0dac2604561853a0f2a2afc19b04b90c5621683148abb0d9c2604319898e0c6203bc02100ed1436265850c8ab7132c3a0455584e626fa2a9c4c711d9116e263845a8aa3115c4eb4549889e274a2a1c26f13a114be263852e8a7703dc44443cb87760f2a05bc023016d051e0128146828b00940a24075804201d2060c03301810216018808482c300d40b04163806a058a155c03705550ab601b82ac89a7131c26943e3877a0f8a29ac5730a69136e2bb84da8a6315dc29d451d8aee147227bc54909ed146e2a4851a8a2f152428b447b8ac211ea27dc56109f5148e298852289eb14c427a44238aa6108a29bc5530aa114ae2b485668a0315a428045198ad214da288c5110a311496295854289fb14ac27e44f98a5613e223ec55f08f913a62ae847c89cf156c23e44db8aaa11f2023c4e9008d136627380468013136c004447b89b2002223bc453077a277212dc3a304f203a412c847b098e096c21084770836135c2bc85730a4a0dea12bc4cb04ad0976265825c84b3132c12c44d7898e135a1bdc4c906f50f361dd83cc879f0eec1e740c38076030a4efc44f13dd273e1df89e489cb00ac27249cb834a277a4e1c03b13d507860c189ca80e701cc0f04169807a05a20b5c03d02d505be01e816e856f00fc15b416d807a05b20a8c02d02a104fe1e2813e85330f0c14c43f187820fc2062c03b0189031e01d80c6811300e4044407d805201f205ec02b01790f561df83d487b30efc1ec43ef87820fba1f6c3c107d90fae1e083ea87d30f041f44157805a055a0a9c02d02a505560168154854300bc15042a5805e0a92151c02f05450a9e01782a687af0efc1eb43db877e0f6a008c02d002123b614083a508b510ce21981af035a124419dc3390676007a462c10501fe01ac03e41d5939e075222dc45b0962135a008c04d0022054a434c869118a046447647b7935a14ca25bc3bd08b612dc0af83e28ae300ac016880687c315a419583e089c7270c23e4077808e138c03b45398aa614e22abc5730aae11f2271c4eb09c5030e06f80c28a0715a428145598ad20f862ac847c863312c422c8319062e0e4c15484d70a7e0f82275c57109d518161cb87b68c07181430180648a1b096c286837a9407122c1c38437067e0cf40d38a018346007a289c20f041a0b8a286c50d0a2614a24ffc4cb04e614ba290c5690a4127f6289850c8a83154c2a049fb88961b841c886fa93f312c422c84ce891710c4245838693ef0b9c21b49f588c610da379c6f307161bea4f0c2dd05fd102e16a8064880f101c13389ab041a083c4f042338466011a203c435035a06bc20343e787ce102a2a3c455099d108e2a3842293e706ac141826493e306ac21b42e985d214824f6c44f13d927be0d289ed80f6071a26ac4c709a914be25a84d289bf137c29749eb816a031a1b7c36506a90db61b6806106dd134622e84c7096a09f426842e98ad215ea172c2e905ca007a4f4c4c70962116426849e78782117c15a84bb07e127960c4818307a9278e2b9852493c30bb4175801e85c70b8c16f801e93bf11340e249dd87ea0f8a29fc53f0af525361e183c5003d05ee0c0817b1299152e4d6854a93b711544ecc4c709a114fe2b4853e93af065c0fa81d093ab15ec26749d380f607224e8c19b040a0972267c4c7099d13fe2a984fe939f13fc2a9857c89cb02bc05e42338a921392115c22b090a08ca1aec20704c10d661ac835d0921273601580e100c9272e09a815084bf248c160892a83c3078412f89c9827206c24e3c45f05ba10da444c0f9111115be02e805b009205ac00e82b68a2b15bc28a49c5898e12d413f84d6938715642b4850a9383118c18e45078aee141a4dfc4c7040a12d412e850909a126ce22681c689bb0eec24e844309b9201e103823087a70efc1e9480584c6099424287fd885613323efc2e1070d1eae22582e1099a120c1c3474181d20972381c9ad0a59095612a8804824b02fc0924575866e0e9c173838087130cdc1d382e7071114262bc84e18ae6142212ac497100e26cc12a877909c21c0c10384a3099a10ac133838b0f551386403839f0952131c269857509c2158c1b584c504921d023d5c0f30fbd13760a183ce84ab201c1cf84a9098e09e4269857909ba142412a87ab01ce1ff24dcc44d136f128c26647ab900e0e7c25484c704f2134c2bc84dd0a121eac3fec9b904b11eae07487df137a1eaa12ac807073e12a4263827909a615e426e8557136e039c12a80e90fbe26f42668429088a0e1c3fe832b077611f24dec48313770b9c1c349b9840a1d024dbc807073e12a4263827909a615e426e85570a1215d427085630a6626dc3d5c4cd08960e443d549b78946128438187fd04060eec1b5847d04ba13141a3841504320f3a4dac129077126ce13f87409363069413249af893209241b584c48a8b131c22e819709a2108c2bc85730a8926b62bb857493570e1c2478266880f0e1c19e833f003d10162028063080d) (q (ReplayFast.packedGroup 6 0x28fe22b84689467041405188c4946312b41b384c483970b240e54a2d87a2288a298c4ab08a60fe41f1853109852856264832f0aad103623f840c870714e429b83cd036a11a219fc33d07ce0e0c1c2833f05da007a19ec33d05d60e02506c2e100f6280e22783028293052409f4a01840e1d020e2c1a5038927ae1fd88e786b60b42286c45508760b441fd82b888eb0e8c07484d509a6106c20c84750a19102e24e83fb09d9071e2278a0d0816071a44bc8e708d11c46221849d07f613b41638a228a870fec27e453588760fd429a84b689fb09f427684f3946e0b4225bc3f5096d13be101826909dd13b612484af09850c661de8318857f12144f54001857e00020b1c17902c508a6070822889cb112c518435589720d52001c0d9000504961d2812488e7105c2394173897228b2044c173011112fe1cf8a2081b7111c51f40af81b602ba18ac43b0629038e07080e28133062c519409181220262013c09b004d129626585428307060c27642cd859a1392126c4a50e21078601681e08417082c27e423185c6144c0758266834f01ec1df82e114060c0c21b80ed01e20a7c500414f894a053c2a48a15034e068c00f820b017208c20c8c46107d9030616c80058322103a001c4bf0499000601b8353000a000c00084f301811ff623183168e07109421781c48a2f029c0c881fc89fb082400f44d988ae074a1efc445147d0d764f5844d090a133217bc35d09461ff2160c89b0696225a15dc43b05750aae2a387030771072e52084008387070c21581ca85270a4c16682a08327064c03240af815e0312114c0bd044608a424842a588be0faa14bc305061e10da0efc297054907660ec81df086d01b605282f700da01f20b1c03505820f7c26c84fd02c5006e02f80630546006c05e40c3803a00641518061017902d605a80c28007145c1198003055514f625184a102a514d61e685350a7928d622684818902133204ec3f50f59022610f8a3480d302740348088948700b401481c8849f08cc25f8505049d219e4338468839f10ec0e74a418a4a136217dc2d3014a0bec1944a3f894213321f3c0f101da007a168c4550952276212ac4a504a90626168818883db109421581ec831306241f344e585260a8a106c0db09c906b610681ad04c123b61f888ed07d12856223829f07b5283622781c8862b125418a49c7941a15ea495c18d02ad248e00c8152922b219c233435f856a12ec1af490387f613021e0c3c1138d140616383cc868b0b1c260425793b2106c12b42218a0214ac2ac8221068a1312473c4c310cf14ac2a744e78846139a10bc21709b5153616a82a68a97080426d451588aa10f4190846689df066412b44ed826a05a20e7c45509520fec0e789d8824b09fc09244eb8afa15ec29c852b079a130c0a088e6881b122411642b9857215f21e8c5350a990d6e51f857a86370fec1e682c709850c561fd83ca858f14d42b242bd841602e411742bb87ea0f2a15cc53708d10ab62a584ce84bf039c12e4255889228520e7c54b08cd051e12a87f081cb08340d6826681c7089c05e40df894a0f6a042c315063501d6053832880cf0dac1b28662808f10a421a81c4808b0bdc17e843680870b741804041813a2902003c041124e001c15c837280830afc491803f058624841638925059624ac00380410612219c02282ef05f60c9c410804700ce06240c78191120623ec48381cf036e02140218074808b0afc49182c312420ae414982a0800f001c49382c7124a0afc4918307061224a44338a43000e249c06d834d1115001e003836c808713ac276400781be230c071888b015a039448a805f0576248415e8925000e097c1ad830912520484433400786a2010c02282b9148a1034207892307ba0f1c1e888fb043a02dc27784f10a2a13dc1568007028d0af602f82b9057a0b2452342bb80be0ae416282bb148f24ac4918a45856a1032042c0670109290e09088c288e711cc23c851193b2142412b440b8316054a023c02f08150016119804709e61444060800505552906034807c947f14ac2614a3d87360e843e74a3b89b6158a04cc08f011a242a013c09901222192011c023004e009444b4a39892e127c3854a378a5615ea51ac131028928ce0df81509463128415182fe8c0b1f1430287bc945f04644334a2d865a0d5250cc441143128ae25484d294530d941b587c8944f02d40624a2588be12ec15a83e89447050c24e83cc944309fc2974a1f8402156250ec57909c2156a50dc1a1086d286614e83ce886710cc13346bf88ba1afa508c2831421285e25a84af10150d5605f836706a928560a783d4936326c414489de8a7f14fc25b4a1387e60faa508c1ab06b9283e1248a0d8a561312505c07b089e06840fb81c6941313a41aa436f817e12e4196836e84b3081412c49dd830e05b220ac4150e3a0e4439a4415882a112c4ee82e10702120c2664a0780b20ca24f7c8e5021a21f2388c14f08920f6a365c2e10a4510564ee83930e6a27bc2498747098e1d1425484a309421b2c39d836b07760e4438e87ab01ce03cc38882790406134c2be857b0af214e4295855909c213141a3825904ba086420a83ce93df27bc39a4a05889a13324f7c39113ae1c724f5c1a504c12796103849093bb1cb41c5873493af112c26649d385c20e024e7c2830ad1148e227807b0601) (ReplayFast.packedGroup 6 0x1cca132c04b01790986403825102a102d6130835d016909861bb867707c61bf412480b5095e125c130848509121fe421f89d70f42106435c845703ea104c132842b0a62093444b87f50fde0fcc149441386ee104c05a4419816a275c3d089f3082703cc1c787d684c30ddc33b80b50ad2098435c842b145a13321f7c05903f90dde1f783e306ed0dee1c786da86ef02d419784c7095e125c1ae880507be039c13f83a309a615ec2bc89e306f610842098419083a0ddc4c581ff0df21bdc2b4851a87df0f8c05a835d100a0f7c07987cf0dda1f4c388866687c70bdc05a42b1871e1a92131c2b10531092e05a80f304c6123c12543d384fa2932125c0f3120e099205ac24b016a1ce2125c3df04950a4e1e9829307dd092e05a87ef04960f8c05a8479865e081424b84cb095e0eec26d8533142a15943fc855d0f4214a420586fc849702d43fc87d707c609c412543db865a0f6a125c0b50fde0f8c10284af0996125c2ba847904961f0c3d0832d148a1572125c36d016a0f8c2658473072613a43e140b587c609e405a873507c6092c23e414f829e199a05ac3df0169053e35686010976117c512814f07e613f437645738952125c07444e3887e1ab40fa8a30816b0f8c10284e304e60b441a180b50952125c07487ce89c7125c1f184a9016a03a43e9434194ba0b4205ac0b5068211f61ef873288e70b844eb848307010d0605a873507c6297c12bc3fb087612a424b8343042a07fc36384a309d502d61ef80b48443092413982050952132c12b8473044102d623e824907c609cc24b8641016a1b3c2be857b0a7214ac3aa821513ee1fa205ac3e3040a09cc23e84e304d215cc22684cd0906092425484cb092e02d4168857b0af214ac27084c514c60d0205ac249040a12a426584970fd60eec05a88a30f7d138e1248273040a12a426584e28c8312a453086b488fb0f7c1f18273040a11f432047558fd61e741b187f08e1b128c1398205095226e42668573085206641af46cf85a227a43f846418df2156c37b447d87c609cc102847d137215ca23ec4a307c609cc10284a90996125c0cc84cd08520d7c195833708f211f42ab89fd0af2097432089fe86bf09cc1028381070e0e4c073835f09a515ce33986710ab70d0c168447986da0eec40a83670f790f8e38682358ede09fc3b7870d092e1dac168857d0af6150429584790ed227dc1f182350ae511e62ad875d065e0b442638497071e1d3c23c857386860f7c3b344798af611e42948a1a8ab70b442bd85210e1a0e9c05a8754874f0e940b943418682156205ac337074e02d41c444e384ae204c1104347868e0d161fd834506290d8e24b857286bf142412e40b589760ad41af80b506c503a61d180e88893057c1f140e984e20814265832f01d211241bd8421083a138c2ad44e9840a0d9c19684af092e09c41aa881509d11126138820501d21122345c4a90a8d190607383930709149e16682fe8a2309dc22e819b0a21146e1fd843b08aa15f410a85370c821a2c0fa8468842b0fec21d84a9092e0852273c1f50a190c8e1fd875d06461d3c2ae85390aea15ac293875486470fec21d84550952125c294844b0d9e133424189d30726133c10ac57d0af60d0c29c852b079a085426142c387be1faa125c3fb0952125c16889eb0a1a073c2be857b068605f404d85390a56080c18a855d09820b0c06c824b0a0a146c1914377898e139c2ac837713a9298e20f825d01ce26ea530c20307be1154254844b0f561334073848313a60e4c26785790686138413c825d09de066c3388a0b0d651ad6101844b05c21eac26680e709060e0413c839309a615e427084ef04ba19cc0cd8a0b0d690d0e1fd83bb0952131c24b857d0af614e429583430ab1297e13c82d087b712b424b83da945b128c25086fd0fde110c3fc81f508ae0fec51684688a0f141c29943db87760fec1ed4a5d8af213842774a5b87ee149a52cc29f0531295e21789ec83ab07544ec4a558f360fec3ce4a5381e61d02528c1a110cd293e2bd852e920f10d41c348d5856a23b2439c90711aa04344394433897610ca525c4c71495293622e89d884af142c12b4a4b88e611f42ac89fd04af15ec12b4473883e11ca524c0f30f55286e367898b0e19279616982a692ff0ed44bf467f8cf20fdc33f41c983920c0a2a5c4af0a950f6e51d8526877f113451a8a1a86b307cc237433986b20db20a5c02f005a0f6a06fc3bf13ca081c19c843301be03bc0a5833a948f07cc0a089ca946311a41f98a2486030b841804a138416124207ec029005603f21a1c4c106860c52110c4af040208821f1c45307f212ac1f149f787f212ac26148a3865a28ec44f4527892e149a44fc4971461219e23189f68abb0a7418a4529889626da293c4ad0ab90f4618a825587a2119a126c43b07f6219c205414f849a09540a781a3052623b20e8c4ff0a6e07442348159142513e627c8008829308240a444498996149c294855913fa107c12e4221892e088212ac14f04a90a56451889e8293068c0a441c9885210d40e44255877e1124126829504a9287e0d48167027d0f5601680290385037e06f8a1f07a909561268255143f0b54150498b895e287a051c0a300f90486465812110d9228e1a6834f1315227e44f834b114514c60af8530863710ec18d4a4589b614ca14ac295086d))) (q (ReplayFast.packedGroup 6 0x127419883cf05ca0ea414d833b04c5107e20389ad08390cc61098407078219d43f68155066110762978736883709ec39b44078ff609fc39b43c187820f7c3f642e38a720b8a1e0c3c10faa03cc1e087d50c2e184c20343c18782105e1c7879e8783113c20b81a50a92050437d849d14161cdc3fb86b70a6a0f043f944178946105c103838f14a61f5220cc4a3071e105e4eb879e840b0f7c3f6849b0fee115426383bb13b215ec2ac82050e6d0af619687c1065e15d43ea426187a21fec1b287cc8173128c15e80b904c1104e455834f13250ffe436811f1195097e0cd825e87fb0c1c14c43eb859a1ff20d8c13703610f8e1c580b487c31e04006874687b712a4279826487a7149c3fe43d186d602d21d3c4a90d1628dc1324383865a1f021bdc69904e61a821bbc7b9144a1f821b1c45509a90d7e196836506b7132c10280bf097228221aac27f0e250d1e254835b0d150d0e39f800d0eed03d607a87688673085434540f58efa1dec254877906d603d4345857b0a5609941ef877081eb1df41cf876880df01bc07a419385b2064a19bc39b0966151a0ebc201093e155a0c2c45f08fe0fac1e081850272075c0b4433182862572195c1ab13e9095e13c82568007060400142e389362862158c49b0ac109ae2218a22839303cc1338485066226aa0b9c1db07d903ee07380fa801b05cc15880c7095e081426581c906ce00341c8832a83931e3c1c880b482e70cdc1588497018e12bc10284cb001a0f7c1b5838b039211cc1c982e3065a09ac124889f0aca158c2ab851d077605ca171c7cb05c61f1219bc0c7095e0814265800d06d60e44294832b87be0cac3d84333873a0d52158c5750561052e222814a834f0f540d342c787ee0d8c1638566866310a4266432b85c61ea2161c45307f20b0a191c26f0d1d0b8e24b834704b90b0e48a8566856300341b580c7095e0ac40e4c7e5092e0f7c3ee83fb0876099419183450ad61e6414d8539089614a41e686f50282050c337807b03910ac61c5800c84d71c24380825d877628ec132425b88aa119a12cc30b086d093616e8302833f0b9c433838701da25320b0c4cb08ba066c21140c78ae6031c006816107be09cc168857b0a5608141c8855b095e26bc377819d8a521e4a0b0c3df001a031c257819d092a0dac1268161033d09361c8800c833f1bc42948794833b031c3ec4161849213142b189ad04b504ce24c84ec818f0f7c06387ab01ce04cc0b0800c8267031c239839313fe15ec29584af0f560df4170835f0332066c4eb84930a5200341b584c504921914505868c818f0f7c099800d02c2039c245827305a215ec295800d095e0814265849706d6156c26282450492067425189b9136e0af42148387070a0cac24783370ab20ce411680c7101a078411d880e833b0e4436e4161840a09cc168857909c209740cc819d033e107c12c84a50af614ac28184af0996125c1b5855b0ab21304262833306620ffc1fc824904d6143c27d8161048600cc23d858f1372170a099c00d07be12bc10284cb0266039c1268429070e0e14195839313fe0ac42bd424d937a1332099c36b092e09cc257820509960934214844d0586106c0cc89d90b32196c33c85950af6283c09942c384e60814265825d0aaa0d7c285841707c109361b5849704e612bc4db84cd0906093420d89d90af614ac262824907221b7a158c4970ab20eec1c887a484cb1254481424b892a092a12dc39f13fd095e12d850908e90936173835e846b014c05d8a32828b016c02c825282670eec24b857d0af615e429c855909c2158450c8333066209741fe8133028a067c27c422184fe0dda0a7c44705c6053c00f417382e61f120a7c29f05fd02d60068739001a02d4136873505a2095c23e40e988c60efa06fc20504b9003605a80e9001a186c30c89bf0fae1fe41c182830d72115c29489d705121bf425089df0fde19dc0fa824c801b03a405a8283001a037c1c782b1029e0f7c3cd414f87760cbc26384af092e0f4c2bd898b0ab20dec0ff84a3071e0f1c3ce8a55087613aa06fc00d065e131c07480b5050612bc13684970a52275c14382890942277c1d184d30af6037c16186b30dee19c4124898b03ea204206fc57b098e125c1dd851b13161be2006c0e9016a0a0c1368221001a17fc30086ad0fa61e44168857d0af614e42a085210aba11241d387cf0fa21ed42508445029e12ec06f82010dd90036145800c844302d41368a490a52275c3e986ed09420b4410a87ce81fb12ec46a400d81e603f42038221020200340248a0100f9088607980fd01fe101c007826481d3088411a80e90fae11e41ef87ee82a702f402f8152829f02d413684970bfe1f4c356845505a20d0c2be87cf0a8214dc22487d109c6053a074c221046a12bc24b80e9040a02d413687d305a20d0c1ef87ce87070e3c3d04323892e0a741a24221844202d42268a3514a20a12110c323099608142ba822107061f0c1ef83db0fdd0e0e05a826d05a20d0c2bd852107be0e9c3de42218aea081426584af092e1fe411087bf06560e9c161851f0776155a110c7f90ce60f7c38686f904d20882191c3750ede1dac1ef83230ecd0dde1d383a50a42293a149c3fb07a1069e52b81a684970fec1c140b5816a092c3948739074602d439c84a904961ca439a8455099e0e3c12b871901b6) (q (ReplayFast.packedGroup 6 0x85e028821300aa07f401784d10af614ac029825304fa12a428685c70b2e092410b4257848e031c017827d01f611341ea8a4303e60694147850d0525091e1238257089a0a5212bc25700aa015c0a5840f095203ec017845d042601440fe85d304ce00a4016849508760fec4a48897107e25ec10c82a084af174c0f983d5005e07d42c2424780aa015c0a5840f095203ec017802b005a0a3c12b81f303ea0f5412385870b0612541fd82770592239c10c821b11390a3e254802f005600a42ef85c704ee080c526857909c2157c073810284af03ec133805500ae052c20784a9005e1174015849508760fec2868469112e09dc2a785b50a3208fc1e640fb805e1174015802d054a095c115824501f612a414785d304ce161424a843b07f607d444b428f805e09f406385df0b0e139c14940fb805a00ac1158257054a00bc22e80290b3617542f081970aaa0a3c07d42c984061442163c2811285085e24a802d059224fc1e484c2805f085c01742a5805600b41ea828d0455085e2518213005600b440385a30b4a031c2d7402f842616ac10985a10426052c2d4843b08aa12740158029005a015402b82170b02070c0f985af081e00bc25483fb112e08fe10c823e842f084c0a585a9028600be109814b0b5210ec24e83bb098e00ac016802f00aa015c2d7840f09520fec18d83cd113a257c2998349042d0a560d28a4284af128c2b8424782961642120c45508d1084e10982c704260b5c12085890482091c1f1858c848f112c014802f05c20c0a109c2d70426052c31085eb06460a52109c2ed04260cc41c982570b6e11cc1234257892a095c2548443029600ac014802d00aa015c11582a5081e091422a83fb0636225c0da81b710850cc6176821304ae0f441d385c7054b284415242138286084c176805300aa094c029802b005a015c1b983d11136256410d895285db17bc29485c9028614a42e482ed04d21784191c9d7090a273a176c02b005a00bc4aa834f11290b5e1c8815e859300a4016802f129e21040db8976858f09042cd42c5872e1a2a15ec1b9128d0aa647b821f1225098e4758a2f1185095e1318256854b177c00685d2854306ec2c1429584ce0034149c14b0bb9099e0a585ce84c7175c31b8a110b9a092402a805304a600ac017805706e60a5212bc5d70c6e00342f142478b9a17041cb85bc84870a7426e414b8942052a120c1a1089a290a11fc21d1159075e04f81d6840b10ec14941dd85ae0dc20ebc1dd111107561fb83f50155074e19186d683971c843d9800d0ea506be135850709dd063e1e283c3031d066e2138480831f0f9c2454187872a1f720b8c70b0e020fdc382415f816a00220aec3d10989056e4eb82a081fb12ac16340f384fe0a0434c40e587320e7c3f340ab81ca1dfc05587e30c6218bc4df40e581ca02ac2ba87e281cb1f24196880b0966132c1ef87ff0776126c0798707040615642bd80e481e7002429483910f5d039640580090f920e6c07240dd81ba289a072c9ff0e8902ae004880b072e132407283df0ffe0eec0798707065e02ac2bc8745142e075a079c0090a520e343d740e584fe1d12055c52f0e89020e251843105da284a004c40700121db404187d5057a1fec10284b3015502e619684b31495020e3fb841701ca020c3fd845500121db429486fb040609a433a8a0b0d6e106c05c8a1d09a9020e004876d0336066404186b681cb00243b682570ff502e61d187fa815715d43e04083941619d2004c7fb01e61cdc4f986b700121fcc0af845d078219d420382630afa13fc2a887f6801303cc39b84b513e61adc22e84c7078219d40cb80e50c2e184c00487ed0776110c131857d0af614e4211850305b6020c37d84a3040e10cc13387c1085e02ac07e88ed07da121c05c40fd8946060c0b48187045902e60798737017e081c13381af09460f0433a87ed0886039420386170c260fcc07e822d048a090423883cb05360a6405c801e81fb063c0a840ab81e61cdc04186fb040e184c30b84a308661f0405f83a513e61adc22e82630af6148425a81ca810703cc4f986b708ba098c2be85390af60f0433a80090fda0eec39b84b5098e080424e826b0ab20fcc04182a509760e0a041c0090fda12741e08675088603cc4f986b708ba098c2be853902860f3c13582c50e6e08042bd850309fe0f7425a80e5080e1854308815902d207542a88243047e05c40408403019e2902004c3c707ba03cc39b84b513e61adc22e83c10cea065c07284070c2e184c30a861104c615f42bd84ff0a6e148407e86fb0946081c21982670f8210bc0d783a5017e1fdc21f81f50aa211ac23481d302b205740ad82c907e6100404183ed05661494154801f06ae02ac19a800883970aa4196835681fb03cc39b820113e61adc22e82630af6140c2be853709fe0f1c1ee84b5078219d40cb80e5080e185430887f7087e07d42a881d302b6020422f80fd0f8202fc120824708d6072c23441d581e61cdc25a89f30d6e11741e08675032e101c0ac81d484c703cc39b89c5074a0e8c3e083890fa903ce13180f30fa9098e13187fa853f0a7c181426387460f7c3f680eb01de098c20c86fb093a101c20e857b078219d422183bb09920a0c39b86b7096a08042a283790ab1098e1ba841f0a66185c30981ad003e0f0433a83df05ee1fb437d84430286) (ReplayFast.packedGroup 6 0x6b405f435f916a23ac086885e823b0d7c08e810b023621321afc2630212041c429435b8532082a1acc2d306510146246805086af14fc268435385a601d21a4c05f07dd0b66196835a856b0ad416c4345925a0bd4412433f80c60ca219dc33b072e0e6c330433b8cde0e543324335896a12c4259872284ef09bc13b872085b30b6432b419985ba117c18b40df8332037a199c333072e0e6c37243338dda0e8437343318dfa1bd41ca86ea865f126c24f8700857b0af40da81bb10790af615e8836864706ec1e4815c83fb017403181fc8637105413f8271016e1e02176c39f073a0e643dd42c784fe0a0434342b5856a0b1a13dc27b05d709d4140871485d31a8c13f869085cb0fd40d742d9850218f2164c2810d110b1e327826f0c7d0ad613b82730c750a861cf836282bb19f42c9864b0ce219e433d8455018e19441478669054215ec295815d071e19620aec67d096a14a4321824902b9081e104815081070bac041418f87ea09aa05bc18f056a1cc43a4818f016e128c4eb8721071a02d205bc18f016e1b320c7c0b7058e063c37187b31422081c25783df136e26e421c82c8831f0e3c16380b7056a1f9c3cc86f50fca12bc5088207087a1ac41ef89b90fba063c33742c98f521ec4354865f031f0fec164854f031d057624b815c858f02dc4eb82c70a520f7c24286470e161c0438489cf087e0f44257826507f61a3c2b58537031d0b2624a85190a560f342618141048a00ba0f7c249095e131205bc3df056a02dc3ee81ef05921ea20f7c2c703dd02de0f780b7058e1ecc15a838f0fcd056e072815e816f0eec0f782b502be0b1c16c80b70f321ec4264832f07f6056a05bc0b7071a1f9205bc441095e09241fd840b016e0c842b581410a6e0d644e542d987161cc2163c9df05120d720f7c1ef0cfa0ad433784c907761a1434183fb065e056c32741ef83de0b1a164c38d0fdd0b1e15a87dd05870e2c0af42bb863e0a6c4f041ef858607bc100c38b001107be16182bb093a0eec3a38201049212bc50a83d103dd0aee1fd826b0a7215ac28c854f0886066c2058739071a1c8422582dd06560aea161c2b50fca1f9c1fd826b0a7215ac20587308577063c34d425583aa095415d42b582be0e4452485f1051d02e624f820301710ac60308a06854b116422a86be81670e1c05980bc83a7074c139827d0d1105a6017820902d10a862548397099d092e16c8328831f07d451f4025804a00840c7882f0b16176c13485ba831f00840128831106a0d4c40d40bf841e092a056c3a5017e0ba41d289c48113022410f84f709e202b2005c00b031d020e0058082833f002c0cf414f8016053a14ac00b14650a4e005833e8463002c118420b8016082a147c00b137d099e00583e683f7002c0fd425780162312125c00b05c9007e005801e80cb002c0324247837206d4419423f86f609f413b871282b704cc0ad8562845f0e741af42278886092a056c0cb0159006e251801a8427128c11741d989560b0a0d3c447034d07261968332832712541a2415b8932152a05bc495063500060688000815b02b405b4085807200fc04283930326084c1d482e7062e1ff422f815b0b5a17e40a3828108b615ec29583df0c62296c30f415b8326084c01f8039010a0ea4173831708be1ff40c6822702b6169c30785f50aa615f429c81c907be18320e4c3f505760a6c17f82b10bd1056e01f8039010a084c1d482e7031a056c01c803f031a064c042821307520b9c18b842f08a2089c0ec839309620ef41c885e5039226dc19685d909ae16e20ecc03f0072021410983a905ce0c5c22f818d0026013c1c881d90bd9089e01f8039031a124c2664213844e084c11f85750722179a11fc38b044d08b64fc8a210ba1089e10985e90aea0e3c30042178d161edc18a4213807200fc0c68013009e0b740ecc4e5099906ae1c5860a8327064c2168039007e06340d585f102b70bfc009804f09ca056a0d5c3910c35064e01c803f062e0b7417385f1071e182a0c6c42508520c5a0a5c113023e232207dc47f09060d8204fc3b1126d015e005819280ab027c44482dd03b1014e0c682271246038a028c00b0a2627c2017c4a3045900b61e8815f06ca1d62015c1ab03d100a6089811f117d002e0a5800b0c4a18dc24a863307f610ec10985b108ae015402b840f005600a42e6802d0b3e0f540f9828d08d2153c28c83cd047e261c10f88a4805b084c028802d00aa06cc0fa814303fa2522014c14b0016189431b84950c660fec21d82130b62115c015802d054a08ac2cf82450bae07d425788968017052c017845d0052014c22683d5148602ac31081f3034a10ec2f08277001618a41fa82b913d1002e029802901f617242268a43034a1784101802f04ee052c310849d077602ac21d842f032a0f540f9845d098e002c4ed857d0af607442ac84bb065a17ea005c05300521134521842f0426002c25384b311da0ad42fd40538052166c0178053005207d4055405381f600a42e480290b3600bc014805300a2084c02a81fd005600b40a188931282086c49f8287058d014e0a58620805303ec0a5802f0426014c0288029005a0154123825304ae07f410b861d0b2217140fa824912ea24fc0dd8838842f00bc24a821704ce07d42a1858284cf01540298253005200b42e38597028609244a581b91059)))) (q (q (ReplayFast.packedGroup 6 0x92c4448483090e06a41f488670872038c0f9811706f2048c130824f026b09fc20a41239276043c47240e383520d6c15880c503d204d41ec83bf0786038c08bc39f03a6098408b81231195038e15e8067072d033601082b101da033403a8353051a018c0eb80e3077a03441048463035200bc09a81f081c70b9c0fb81a301c604d40b480bd020a070421b845f02d9038e0d182e7029202f408281bf038204fc21b848f06160e02066c021056203b406282e7051e0a4406683bd078604141ef89b70446038c4f28425085607b40eb813f036e05bc18e818903cd05be4db81ed052210ac07683c3020a038c11183df13ca075c09f816f09460a3c183800b07ca079a0dbc26100ce0f040148281068e06da0f3c3df03ce098c1c8827684c70e441b041e7871a21144cc899f0646256a0ebc2e70526099c1be83fc819b0b9c0668381090628120e9c3ab075e249a0c3c8b1069e2682066c0ed00420a44066812f820a038c0e140cd86160c1c1be82e705f60a6413381a3089a10da049c2c703a61b32044c8e112e22644457808912b5008615880ed018a0a3c19f82850786061c18680a10612075c0f3829306b2092c143812f00420e7c1ce875b0e4e00343e6402180420ecc1c140219276263442489a911ca268c4b980cd012600841314187851e0a1423182e7030e0cf4149831d051206a416783a3056d061e183828f067e0a1423180ed077a128c143828907be26dc4f2842b0016061c0f543c586ca1c9a1e1c0a5006d0f061b583650d550ef61588371017a05f4082433f85ce0b2e074823284a70cd42694233851e0a120b1c2a509a904c61588145067e094a068c1fd00e9000e0b8800301a2043406cc919043223fa068c871043221e2001c8d904322342000c3b3000624cc00088ce8007000c45e88c7118222ec09880d902c5000e16580d1000208cc48b850500050bce3b980ab05e61bfa041c02f081a123c0418386875b0a1c04643a593360ed4493416b82d612f402082288747059c0f543a183220c4c15981eb02ce099a1ccc28505210e5e42489a112c60c8c4d4431781c2273412880bc82cb0b9c18b82af0566019413381a902c90e5635e86970d3a031c35d438d93220d2c4c743898776132c1018a4509b90e0e1d5837b869624ba1bcc929076626721b8c05d00c202f412b409f86f6027a1adc37106b50d7e1af83b3076a2652114c0ed045204121a3c3b3068d027e1bc809f12750dee1d583af075a24d21bcc3b3076a26921b8c3ab075e24721afc91d0762246a1adc91f0766265a1a2c86f023e2332199c74d018e1c5a16fc27905bd09de35482770ea50bd61c583910f2d0bce27785091455025e05283708127025c049883c82cb05940f542498952126425f8249138d0bc61c583910f2905360a6806485d307ac14242df85021a7a13ac78104ea1b0216ec921069e222a13ec27104fa0ba20f1ca1f04cd05be4ee816e80e301c40f1426f85be29620e8c45703a1097624a825c846310d4118402990e600a4428810f10c9093643b810d11ad01de225824c800f20840038076836f20840db88fa83c7078c4e4423f847e0b743c1826f0e910b7611f86c2832327440c8818783c21032065c605147a061c3f7409d8196027206bc0c70e55033606b80cd11b50b56212842b03d1025604a8344855b06d40dc881c82df060c0b78209005d062e0c58206849f115419a82ad08d5084621d843f02b9081e1038156813b02743d3413d92620bd44154119903e23d4484890506462442047c24f02b9022e047808a812b0bcc1788822811f025c04a4027804e023a084c119027a0424199413d90c6041c42c413b8276084409e81ea823b21a408e8109020e215211ec23d10c90466464886b023223ba11ec8bf023223a2109c31303b60fc201bc06b00f9002e005837f006d081e10982070455082e1058212847312b425784ab0e4500de078837d06b61242019c033006d00d601a834f12622424232892c846f08dc387421f85ba280a065c3fb07f21e8a048c0910195087621d8181892a140413240cf8302033c454821d12ad0606067821b04322262067c9511142087c4c14037806e0602065c0cb10fe033c443423787ea0fec3a1413b82760842069c0d31312237c11d896e81a7034c46b823711a5034e11c823d12d1023604680d28553095c02d8156813703e404d42638476058a018c03300610476430810d116d009e04b802681a7098c08e885d023e22ca01ac0351119023e047802681370aa416a409181a60242047c09b011d00d64428465112100c601a8031109d0aa6154821b043a23e216ac53b110e086444140d585aa103a065c0d501a6032c460408d823a0d7c089810f1095022e04688650116207a0a5c86b02962492048c0d7019a2202013c091004e21d21bac3b312fd0236049808d10310c46237841108d909361268328815300e4188831306b5021e04380a8811f023c4354333821a22e2198c3b50766269a127c3fb07ea1a020c0c03110ad02560478095102d05fe165824e82fb0294194417986660cc20bbc1bf014505d60bb817902fe05d44b5417982ee25940bc897882ef05dc0c0817d12cd0dc6022807c815b0cb425980ac86c30a0413f8692868f21ec08688e0826704cc2b386f881e703cc1638499068d0cae1b1868b01e502fe14189cf0656) (q (ReplayFast.packedGroup 6 0xdf4002828700420a341bf828f0016118c0748057006a26dc128816b03da0b5402081e104520f94013805d02ba0fec326868504e61952005c28700420a3406e809f01da0e4c1af828f005e002c15a802304c200cc0208024806b051403e803504ad008e11f832b04fa11542be82270111002e12289b9025e01a4012823f04fa03cc1fd8088800b0f7c011800b0002027c1bf828f000a112c02a83d2800b0a2401086cb06be00bc0fe852913ae112c0028027047e0ad4049818507f209a407a40238016000404f837d01e203b414782910046111c0a782850352067a011c2910002002c04f837d06fe03c4011844b033e0bfc0f283ea805b05c4134878307f203d2005c3df0002002c1448021013e0dfc078828f008a118c0fb81f9052a028c05780570422016411a81fb005a098403f805b055e084c0c884a7081a03541f9814101021ea40c087b281030c8404a810f11c501fe202802700e70e4404e402d8422118c0f9809f06fe0e4c22a802d00b60abc1098191094e0fcc15c854680b307dc14a80af05120d7c04f828f00e61014016802700b2023c04e817103b60c8413480d30e2901ce0fb846306fe03b41b8800500b60c4c0b9405b88c61ff415982670352059c0f8402d83e6027c1c98405004e0274190802c80af04d43c0827108290116010809f06fe03c4076802f008a26e40fe805680b3008404e80070642052a022c021005e011405e806100af0014013823f07f609ec1ca4045805e041414a8177038206f421b845f080a009c04e80450642033c0b84045813a09e419080cf059100be16f827480430e941d883b31249002e1ef802101f20a441368001013e0dfc07680e707260d7c147802308c6021c0748035136e02ec215843900e6002c01783f3080a059403f803304c20d8c2be857f0a6e13d412d83b7024d00ce01981b9008900ce42383b5104d00be251809f06fe03a423180f906fa0d7c1d084bd09220894019805700b602741ba83211215002e251809f06fe03a4231837d01e20e4c0ae806701020fcc2a6840502ca0c4c054800b005e129c0a0805903020a7432e4081813e0dfc07484630742000a039c0ab082a01cc1f08a2b018e05042be875105c61dca01ac35f06e202f4153805f081e055c03980810246016c01a4081813e0e4c0ae80670776126c04083a707f6197c198813c8103198c32a82d90c9901ce055841507c2031c329875706ca048a02ec12300b60dd41d8890a80b7091c1db82ac80b3057402c86650d0a0da40c9405989a615f429c8537062a145432e405786620ec449c404586ea2432001c067000500d61ba81188067048c001c08f000500c64d981c31372068c0a94027866224e41d8893c804708cc1484021804208ac4dc820700b6095a010c001013e0414148826d06fe03b414780330082095c1548059144e0a1423187fd0276008415981e28043017415380230122016c2078027013e0e4c1af856f004200c40ba803506620dd40478465049a06d4067817f12c10086010814701560c641fb82f30cfd00ce0008291013e0dfc1654021828e02ac3d880fd1001000e198893c800300843d5802100020c34239400180020a340108473008a008400182e1064a00741ef844b05460c0a001c28f00420004022830706fa099c13781d705360be40014025800e0ffc1e282710049001e1d980cc80070b841858437032a0c1c18f80c1020a02bc019839303e603b4144852913ae02f40a9847f01920fa4003807300ae000a039c39301020cd4129857b0a5600b403940078a52041405782ef0366282c003808b000709842bb80cd00062472045c23f06360a9413e820501130bac1ca4007800e02061308347124d001e1c9833502c615f42bd84ff0a6e14ac039824f062210ec0bd8395068e1364040800680e7051c0558415001a04cc0ea8772808b000407880ed00420a3c17d80f903ae0074105847305fa01ec17d831f06160c1c02281a9026e04e428b834907ae0fb4062807b072603e40f9828901c6024c04d805704c2033202bc31b005b08441274001804211cc010805705c20004225830280030c1c185839300420c9c192805701420b8418f82f9086e04140768317051e0a440398000804b0d943ad4001852209b414d8105015e039c1ef852913ae030c23f8493003614f41f88409004a0224130806704a615e4270800101be00b2000c1750066022c0004089811204fc091815d0776045c331822f0ca9045e11c81168247048c41d81bb128904fe4c2896d04762372091c1b9036a20d208bc15d032600343294089882a084404487430e7a044e2298254811308e40c9815d0e1e1cfc1a086c880af008402b847280f30ecc1a6888e80af008407c82fb014203c418f828f07260c2c183832503ae01140d481b10272015c02f8399048a037414383df13ae103c24983ed0111015e03c80f905f603b4062831f051e0e64122828700ae0fb44eb84930113022413083c10502038e1a382dc8113022411f8239098a15b426f83b9019b043c089885a811325f44ad8089036a2642050c0ed13da283403d81a703460b4c08281c3064e054c05d814c80430b9c158802101fe04041c280b302fa02941868063020203fc4dc807d002e02bc1d6808307be0542010c021056203b406282e7063e0334186830f01420c24149838106b2) (ReplayFast.packedGroup 6 0xc2268279054215f42bc84e107221e5c03d80db13ae282c3ed86af077610ec2af816101ce0b6c08081030a460c0c095812d05a6006c007401f940a007402e84a10926120c23f800302be009c1dd843b003e282c23982e1141a1b2c2ba829b059a002c18f830b0226068c476874301ea08bc3e3401f82be0e4400f402788aa1dd413c839f040613542bc84e1004e0e443d3402794161f7c12f86ba803b057c1c884a9003a057c1e8801f000611cc365857507260c7c00081290555007601382c30006057c1e880310d160ce41c8857b0a5600a400e80db0e2d00c61cf815e804f0b0c0af83d1073e000c1c883a70db2036c377400382be0e2c0138529002e02ac02086cb08e60c7c2ba83931452000409483b90a5a105400189ad1441009e1c583910f621e5400fc57500b100160028026802f001400f4001800a0002009c00500a10046002828e801f00140324007887e016a002c15f000a001c007838b0c11003e02b839b00960124026804f0716018c2df83df0c0e0ce4301400780620e2c2f940058062057c0308057006e0e4c00285fd07be17e41d385f6800b021401b805700620c2c1c9815f00960774024803f007a004c026804f07be0ca403182a3081e283400883ed045a15f42bd85390a4214ac00280ab0c56005c311818f0b390016007804b017a227c0e48005000e16ca01bc03102be0184025808503ba015c01c803b073e00dc472887d0516047c4ce4031809600fc01d804f06e603ec4eb80310109018e04285290061015e04280310c3606ac2398085009200fc01e804d009e015c316832906160fb406d840e80af18e430d8085063e18d41ef80570c4d01861e883650bf9017e03d821e808f0684023405d802e1bca013c283004e15a200bc0ab0b960a3c36a89fb0e160024266805f0906274c1c9801704f226b41b1401780120b9c29689fb0b9615d41c3805d002e017e1c886e0802f010c18f8017136a000202ec5cb01ee000200fc01f13be0a240d6401f80f6113c02e81a5038e08c44d880ef053e007a02ec20f01d61d0202dc19703ea074202cc0590966016c38f836707be1c6c38e8265146e017202dc05900b60884055405d866e02d202dc05900b60d940af405b80b2115405640598f1601641ef878880b31e3c02d874b04f21e343c3839f07f6016202dc7870bca0a3c1c5878480b312a45158a370acd015e21d81d8808b0a04022405584f20d52029c6a3001a1a6a00ec01d0ebd00ae14184630055002e0cd800a80a3066c05f40478336219a022c27f0d2901063f2872d018e1d8201bc03702420454088885a806f27bc49d4035893a0e22019c39d06dd00c60278049065100061b68000805f281414582be804b00943b2402d895212d42588742805312640f7402189660082013c46100a1008625a8020804b1f9c006873080470fec10e402189521c9200ec0d70fb500661fd826a802f0dac1b286e88003066c000815e802b1d3c3d080c70e31002e17c8258800f086c10c82c0800b104c1a5834d114d0006003800b0002040417680ff013e005c144800500320054294820d005d006607f844d037a014c14b808c802f03fc04f82fb06b60f7c0148017002a14a4106801d017a00640aa802111e624ec08388e4803b00a4030805f081e055c00e80218766019c0da8900803b0074012815c802b01b405282b102fa010403e82cf063a005421289b70179005e07f809f00f628144dc82b102fa02f403182cf003214f4023870301d201a418e40078016000401081050162027c1ad83df000e008c0188027002d008e0588289014e00b405e8529137226dc17b807501a210a4011402d80c201dc1584027875e0eac19d882703722432011c2cf00de270200ec9a113520f244b14007820a02c404f835b07be0b4c15382a30a52007405e80e102a6001c1d783ab01b205e2003c529020a0834058844b002e0a2402a8006802f005c1ad83df005206e4018806702ba0e2c01b402180160f7c00080f9004e0a34022822b051a027c17d80f90046008404d8178804f002c000802701f2027c17d83df006614a403d8021125600b401a80cb02f2050c19d4027813e0bec052806b0522270c0138889060a0c3c0f280e9012d009e1768027005a0ecc08688e480a726dc1064045837e062a01bc66b0cda0e9c337403591060d3c47e4033814a00dc4dc8130805f00bc478811b119900be08583b311e500b61bd893a805326041d9890e804f21bc1d9887c804b26040da8962804701e40c34021875e0ecc0c3401790520ecc4244007800a001c1a2400b80020ea2002c1d306f1000e1f080aa8003000c07f81010f5600041468287000a0104057808c800b03841ef89b900a6011c059400180061eac1ef810101fe000414880050082028c00b8099010608340464005937a2812000c003020203fc000828f05121eac1ef89bb090628142668041084a10ac0c68005004e062417440059376077c057828906be0a140f581e1001600140ae81b506ea08f2005c10907620ed447f400587920472001c00106be027c14780f106fe0df400280dd051a0a1c010800b0d960f7c29489d7089611fc18082ff059a008c231819f0ffa01c41f8840500ae009c001802d04fe09e411b4023804200bc0348199080a009c014800708ca052a005c3df0002027c1af80ed01e2))) (q (q (ReplayFast.packedGroup 5 0x1425680b70a521b5c3b783690046064c0a1829b00be195a000c0b700020b0c0124001800a000400685750e4d000605b80010a52072a000c005095a132c1e8832d00021ec4371820304b900061a88001065a001400684ad0006112c17087ab01ee0c0c366864f053600d2002c009000a02dc3c183df10060eec00b87cd00321ecc2948a39045e1d22002c0050aea000c00d800b0caa198c1ef815d0776002424d822f0c99006e00d800b00aa02ac00b802113b615fc27a857909c2001429487ab00ba039c00084ef02521d6409287128037005c02c80198722002200bc575000b005c00c820104f2001200bc01700330b0c3f340178156006410080050f2e000c294866d07be01743ed826905ca06bc05c801680330e3c0558009000a000c336815b06c615e427084ef00360172002c0050ec5005e1f9837680270ccc3cb40118e76003e39f800f00161c3c13c86c9000605741a0873c801f14a438d83910e65002e0088004800f0034369400582be005c05b801907be00141e8838b000e273c0ff800b0d8a1bbc13f855a80170f44005839f074d002e124872a800f0f7c00b80b7008a003c00582490ddd00161c580b7002e1154072801d099e15f429b85410a72006402e83df0fb6001c00287e107ea063c0098a0b0cd90016001866d048600143cb400787be1f6c05b801708aa039400e84cf0af614842be85410d5e1cbc14084b700661f843dc84bb000e000c336400788be001a00ec01d016d00162258004803b12d41c5872e8033006400dc52905e900661ef8a11016e005c25483d1003215ec295826507220e2c0ce40198952276c1628044802f057c1c5841502be02ac1b580b704921bc429482f0802710ec004802d0a2a090438f87ad03e60d5c23b86a702b200aa007c0b7008a0f441ed400b85a215f429c83df0d8a1cac24c843b00320fec2868649148e0f32001c44d136e002c1ef844d02be003c00b801100062814017835d09260004009826d0512071400d81410306279c22a802d13b215f42bd85390a6e14ac0398515079a159c3d3401b887a10ec00d838b0f35006e21e843b0f25003e05b800b80161284502400b801e0b0c0128003001e002c0af801d08ae006c1c881ca8037283400d86ca8017000c00e81cd001e0b0c197815f0fce200c502843b08fe0e443d9847305c22834365829b059a0c7c005830b0226068c4768808803b003c161844d003a1f9c02386c2803b057c007801d0d460e445058752803b003c00683910e420f7c001844d001e01ec505805308ae017c021801b85360c7c1028342801f007c00e800f05861d8a007c01d00ba007c161815f0406) (ReplayFast.packedGroup 2 0xf440034003816a000c0084009800a002c16b80090029001e20a8249000d00360058005016a0e442948009800201641c585750025000e1e8824880030b5c05b81cb0002000c00289d709422004006800e8007000405b877701b61d4a000c0b700021d4c05b800305861d92001c0b70f02000c2ba875a8007)) (q (ReplayFast.packedGroup 1 0x3400280010952002422589d7016a12841cf80070a8e000c06382790022085c15d81ce800712a42bd852b00061b441e88264800708540014007816a) (ReplayFast.packedGroup 0 0x16)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14475 : (runProg 6 (evenMask 217) (s14475,get4 s14475 0) p14475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h91 h94 h96 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s14475 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5859 u120 120) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1239 57),Z2690,(R Z4624 u112 112)⟩,⟨⟨(R u15 Z289 15),Z7042,(R u15 Z289 15),(R u15 Z289 15)⟩,(R u15 Z1573 15),(R u121 Z2932 121),(R Z5184 u124 124)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z7408,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,(R Z1974 u110 110),Z3566,(R Z5407 u127 127)⟩,⟨⟨(R u4 Z990 4),Z7679,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2342 u110 110) u125 125),Z4122,(R (R Z5583 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1311,(R u53 Z2735 53),(R Z4682 u124 124)⟩,⟨⟨(R u68 Z367 68),Z7122,(R u68 Z367 68),(R u68 Z367 68)⟩,(R Z1760 u106 106),(R u126 (R u121 Z2977 121) 126),(R Z5232 u124 124)⟩,⟨⟨(R u15 Z723 15),Z7453,(R u15 Z723 15),(R u15 Z723 15)⟩,Z2044,Z3719,(R (R Z5453 u91 91) u127 127)⟩,⟨⟨(R u117 Z1053 117),Z7809,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2413,Z4190,(R (R Z5692 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6831,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1364,(R u53 Z2759 53),(R Z5081 u112 112)⟩,⟨⟨Z517,Z7191,Z517,Z517⟩,(R u4 Z1828 4),(R Z3073 u64 64),(R (R Z5309 u120 120) u127 127)⟩,⟨⟨Z864,(R Z7502 u94 94),Z864,Z864⟩,(R u46 (R u42 Z2137 42) 46),Z3789,(R (R Z5499 u91 91) u120 120)⟩,⟨Z1118,(R u121 (R u117 Z2544 117) 121),(R Z4286 u112 112),(R (R Z5799 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6924,(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R Z1495 u94 94) u125 125),(R u117 Z2845 117),Z5157⟩,⟨⟨(R u68 Z586 68),Z7260,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u117 Z1905 117),Z3341,(R Z5360 u124 124)⟩,⟨⟨Z940,Z7552,Z940,Z940⟩,Z2239,Z3854,(R Z5562 u120 120)⟩,⟨Z1166,Z2634,(R Z4410 u124 124),(R Z5829 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5867 u124 124) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 Z1270 121),(R Z2715 u120 120),(R Z4640 u124 124)⟩,⟨⟨(R Z328 u79 79),(R Z7072 u94 94),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u128 (R u96 Z1641 96) 128),(R u121 Z2938 121),Z5194⟩,⟨⟨(R u15 Z707 15),Z7426,(R u15 Z707 15),(R u15 Z707 15)⟩,(R u103 Z2010 103),Z3591,(R (R Z5414 u120 120) u127 127)⟩,⟨⟨(R u68 Z1006 68),Z7699,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2347 u125 125),Z4142,Z5674⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6790,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1330,(R u117 Z2740 117),(R Z4698 u124 124)⟩,⟨⟨Z384,(R Z7131 u94 94),Z384,Z384⟩,Z1765,(R u57 Z3000 57),(R Z5257 u127 127)⟩,⟨⟨Z758,Z7458,Z758,Z758⟩,(R (R Z2082 u112 112) u120 120),Z3741,(R (R Z5481 u91 91) u112 112)⟩,⟨⟨(R u117 Z1062 117),Z7846,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),Z4230,(R Z5697 u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6875,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1398,(R u117 Z2786 117),(R Z5094 u91 91)⟩,⟨⟨Z546,Z7196,Z546,Z546⟩,(R u4 Z1837 4),(R u57 (R u53 Z3122 53) 57),(R Z5321 u91 91)⟩,⟨⟨Z895,Z7510,Z895,Z895⟩,(R u42 Z2145 42),Z3823,(R (R (R Z5507 u91 91) u124 124) u127 127)⟩,⟨(R Z1127 u94 94),Z2576,(R Z4302 u124 124),(R (R Z5811 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6938,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1505,(R Z2881 u64 64),Z5166⟩,⟨⟨(R u15 Z615 15),Z7295,(R u15 Z615 15),(R u15 Z615 15)⟩,(R u117 (R u103 Z1913 103) 117),Z3359,(R Z5387 u124 124)⟩,⟨⟨(R Z964 u91 91),Z7582,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2248,Z3861,(R Z5567 u112 112)⟩,⟨Z1177,Z2660,(R Z4488 u112 112),(R Z5838 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6449,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1282 u91 91),(R u53 Z2721 53),(R (R Z4661 u112 112) u124 124)⟩,⟨⟨(R u4 Z341 4),Z7080,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u96 (R Z1653 u94 94) 96),(R (R u121 Z2945 121) u125 125),(R Z5208 u91 91)⟩,⟨⟨(R u15 Z712 15),Z7432,(R u15 Z712 15),(R u15 Z712 15)⟩,(R u103 Z2018 103),Z3613,(R (R Z5427 u91 91) u120 120)⟩,⟨⟨(R u68 Z1015 68),(R Z7736 u94 94),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u46 (R u42 Z2359 42) 46),Z4166,(R Z5680 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1339 u94 94),(R u117 Z2747 117),(R (R Z4712 u120 120) u124 124)⟩,⟨⟨(R u65 Z418 65),Z7164,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u103 Z1802 103),(R u57 Z3010 57),(R Z5291 u127 127)⟩,⟨⟨(R u1 Z814 1),Z7466,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 (R u42 Z2091 42) 57),Z3763,(R (R Z5487 u91 91) u127 127)⟩,⟨Z1070,(R u46 Z2465 46),(R Z4250 u127 127),(R (R Z5704 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6905,(R u68 Z164 68),(R u68 Z164 68)⟩,(R u96 Z1431 96),Z2806,Z5109⟩,⟨⟨(R u4 Z555 4),Z7210,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1854 68),(R Z3233 u64 64),Z5334⟩,⟨⟨Z913,Z7516,Z913,Z913⟩,Z2189,Z3829,(R Z5528 u120 120)⟩,⟨Z1151,Z2602,(R Z4352 u91 91),(R Z5818 u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6954,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u15 Z1565 15),(R u57 Z2918 57),(R Z5172 u112 112)⟩,⟨⟨(R u78 Z634 78),Z7304,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u46 Z1935 46),Z3417,(R Z5393 u120 120)⟩,⟨⟨Z970,Z7600,Z970,Z970⟩,(R (R Z2293 u112 112) u124 124),Z3868,Z5572⟩,⟨Z1181,Z2665,(R Z4512 u127 127),(R (R Z5843 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6719,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1299,(R u53 Z2728 53),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u4 Z352 4),Z7089,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1706,(R u57 Z2950 57),(R (R Z5219 u91 91) u124 124)⟩,⟨⟨(R u15 Z716 15),Z7439,(R u15 Z716 15),(R u15 Z716 15)⟩,(R u103 Z2027 103),Z3651,(R (R Z5447 u91 91) u112 112)⟩,⟨⟨(R u53 Z1032 53),Z7771,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u15 Z2405 15),(R Z4175 u120 120),(R Z5686 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6818,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1347,Z2753,(R (R Z4728 u124 124) u127 127)⟩,⟨⟨(R u78 Z472 78),Z7182,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1818,(R u57 Z3015 57),(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u65 Z849 65),Z7477,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2123 121),Z3780,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩,⟨Z1090,(R Z2479 u64 64),Z4268,(R Z5793 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6911,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1470,(R u53 Z2817 53),Z5132⟩,⟨⟨(R u4 Z566 4),Z7243,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1863 68),Z3321,Z5355⟩,⟨⟨Z917,(R Z7526 u94 94),Z917,Z917⟩,Z2216,Z3837,(R Z5556 u124 124)⟩,⟨Z1158,Z2610,Z4376,(R Z5824 u120 120)⟩⟩,⟨⟨⟨(R u78 Z269 78),Z6987,(R u78 Z269 78),(R u78 Z269 78)⟩,(R u15 Z1569 15),(R u57 Z2927 57),(R Z5179 u120 120)⟩,⟨⟨(R u78 Z683 78),(R Z7401 u94 94),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1962,Z3495,(R (R Z5399 u112 112) u120 120)⟩,⟨⟨(R u4 Z980 4),Z7641,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u46 Z2300 46),Z3882,(R Z5577 u120 120)⟩,⟨(R u96 Z1213 96),Z2671,(R Z4608 u120 120),(R (R (R Z5849 u112 112) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5861 u124 124) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1242 57),Z2691,Z4626⟩,⟨⟨(R u15 Z295 15),Z7068,(R u15 Z295 15),(R u15 Z295 15)⟩,(R u96 Z1581 96),(R u121 Z2933 121),(R (R Z5189 u120 120) u127 127)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z7414,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,(R Z1975 u110 110),Z3575,(R Z5408 u120 120)⟩,⟨⟨(R u68 Z999 68),(R Z7691 u94 94),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2344 u110 110) u125 125),Z4126,(R (R Z5585 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6785,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1317,(R u53 Z2736 53),(R Z4684 u124 124)⟩,⟨⟨(R u68 Z372 68),Z7123,(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1762 u106 106),(R u126 (R u121 Z2979 121) 126),(R Z5234 u127 127)⟩,⟨⟨(R u15 Z724 15),Z7454,(R u15 Z724 15),(R u15 Z724 15)⟩,(R Z2052 u39 39),Z3722,(R Z5476 u91 91)⟩,⟨⟨(R u117 Z1056 117),Z7824,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u15 Z2417 15),(R Z4194 u91 91),Z5693⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z6846 u94 94),(R u4 Z156 4),(R u4 Z156 4)⟩,Z1367,(R u53 Z2760 53),Z5082⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z7193,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u4 Z1833 4),(R Z3074 u64 64),(R (R Z5311 u124 124) u127 127)⟩,⟨⟨Z882,Z7503,Z882,Z882⟩,(R u42 Z2138 42),Z3799,(R (R Z5500 u91 91) u124 124)⟩,⟨(R Z1123 u94 94),(R u121 (R u117 Z2550 117) 121),Z4289,(R (R Z5801 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6926,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R Z1496 u94 94) u125 125),(R u117 (R u103 Z2848 103) 117),(R Z5162 u124 124)⟩,⟨⟨(R u68 Z587 68),Z7278,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u117 Z1907 117),Z3352,(R Z5362 u127 127)⟩,⟨⟨Z941,Z7558,Z941,Z941⟩,Z2241,Z3858,(R Z5563 u124 124)⟩,⟨Z1167,Z2635,(R Z4418 u127 127),(R (R Z5832 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1271 121),(R Z2716 u124 124),(R Z4648 u127 127)⟩,⟨⟨(R u4 Z335 4),Z7073,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u128 (R u96 Z1642 96) 128),(R u121 Z2942 121),(R Z5201 u112 112)⟩,⟨⟨(R u15 Z708 15),Z7428,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u103 Z2011 103),Z3593,(R (R Z5416 u124 124) u127 127)⟩,⟨⟨(R u68 Z1008 68),Z7707,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u46 (R u42 Z2349 42) 46),Z4153,(R Z5676 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6791,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1335 u94 94),(R u117 Z2741 117),(R Z4700 u124 124)⟩,⟨⟨Z387,(R Z7132 u94 94),Z387,Z387⟩,(R Z1787 u39 39),(R u57 Z3001 57),(R Z5282 u124 124)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z7459,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,Z2083,Z3756,(R Z5482 u91 91)⟩,⟨(R u117 Z1064 117),(R u46 Z2455 46),(R Z4238 u120 120),(R Z5698 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6901,(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1415 u32 32),(R u126 (R u117 Z2787 117) 126),(R Z5096 u91 91)⟩,⟨⟨(R u4 Z548 4),Z7197,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1838 4),(R u57 (R u53 Z3123 53) 57),(R (R Z5323 u91 91) u120 120)⟩,⟨⟨Z899,(R Z7512 u94 94),Z899,Z899⟩,(R u46 (R u42 Z2147 42) 46),Z3826,Z5523⟩,⟨(R Z1128 u94 94),Z2581,(R Z4304 u124 124),(R (R Z5813 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6940,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z2883 u64 64),(R Z5168 u120 120)⟩,⟨⟨(R u78 Z631 78),Z7298,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u117 Z1914 117),Z3373,(R Z5389 u127 127)⟩,⟨⟨(R Z967 u91 91),Z7586,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u42 Z2254 42),Z3862,(R (R Z5568 u112 112) u120 120)⟩,⟨Z1178,Z2661,Z4490,(R (R Z5839 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6533 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1288,(R u53 Z2724 53),(R (R Z4662 u112 112) u124 124)⟩,⟨⟨(R u4 Z345 4),Z7083,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u65 Z1689 65),Z2946,(R Z5210 u91 91)⟩,⟨⟨(R u15 Z713 15),(R Z7434 u94 94),(R u15 Z713 15),(R u15 Z713 15)⟩,(R u103 Z2021 103),Z3620,(R (R Z5428 u91 91) u124 124)⟩,⟨⟨(R u68 Z1016 68),(R Z7743 u94 94),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2401,Z4168,Z5681⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6800,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1340 u94 94),(R u117 Z2748 117),(R (R Z4718 u120 120) u127 127)⟩,⟨⟨(R u65 Z422 65),Z7173,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u103 Z1803 103),(R u57 Z3011 57),(R Z5292 u112 112)⟩,⟨⟨(R u1 Z817 1),Z7472,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 (R u42 Z2093 42) 57),Z3775,(R (R Z5488 u91 91) u112 112)⟩,⟨Z1076,(R u46 Z2467 46),(R Z4256 u91 91),(R (R Z5706 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6908,(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1444 u91 91) u124 124),(R u53 Z2807 53),(R Z5111 u120 120)⟩,⟨⟨(R u4 Z557 4),Z7221,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1857 68),(R Z3234 u64 64),(R Z5336 u120 120)⟩,⟨⟨Z914,Z7517,Z914,Z914⟩,Z2198,Z3830,(R Z5531 u127 127)⟩,⟨Z1153,Z2607,(R (R Z4354 u91 91) u120 120),(R (R Z5819 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6973,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1566,(R u57 Z2920 57),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨(R u78 Z635 78),Z7389,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u46 Z1939 46),Z3427,(R Z5394 u124 124)⟩,⟨⟨(R u4 Z973 4),Z7624,(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3875,(R Z5573 u120 120)⟩,⟨Z1182,Z2666,Z4592,(R (R Z5844 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6750,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1300,(R u53 Z2729 53),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u4 Z353 4),Z7090,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1712,(R u57 (R u42 Z2954 42) 57),(R (R Z5221 u91 91) u127 127)⟩,⟨⟨(R u15 Z717 15),(R Z7447 u94 94),(R u15 Z717 15),(R u15 Z717 15)⟩,(R u103 Z2028 103),Z3692,(R Z5448 u91 91)⟩,⟨⟨(R u53 Z1038 53),Z7782,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2407,(R Z4178 u124 124),(R Z5687 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6824,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1349,(R u53 Z2754 53),(R Z5058 u91 91)⟩,⟨⟨(R u78 Z478 78),Z7188,(R u78 Z478 78),(R u78 Z478 78)⟩,(R u4 Z1822 4),(R u121 Z3039 121),(R Z5300 u124 124)⟩,⟨⟨(R u65 Z851 65),Z7480,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2125 121),Z3784,(R (R Z5495 u91 91) u120 120)⟩,⟨Z1093,(R u57 (R u53 Z2512 53) 57),Z4277,(R Z5795 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6912,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1471,(R u53 Z2819 53),(R Z5134 u120 120)⟩,⟨⟨(R u68 Z574 68),Z7245,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1871,Z3325,(R Z5356 u112 112)⟩,⟨⟨Z922,Z7534,Z922,Z922⟩,Z2220,Z3839,(R Z5558 u127 127)⟩,⟨Z1161,Z2611,Z4385,(R Z5825 u124 124)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z7004,(R u78 Z274 78),(R u78 Z274 78)⟩,(R u15 Z1570 15),(R u57 Z2928 57),(R Z5180 u124 124)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z7402,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1963,Z3501,(R (R Z5400 u112 112) u124 124)⟩,⟨⟨(R u4 Z986 4),(R Z7650 u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2321,Z3883,(R Z5578 u124 124)⟩,⟨(R u96 Z1216 96),Z2677,(R Z4610 u124 124),(R (R (R Z5851 u112 112) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5863 u120 120) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1248 57),(R (R Z2713 u120 120) u124 124),Z4628⟩,⟨⟨(R Z304 u39 39),Z7070,(R Z304 u39 39),(R Z304 u39 39)⟩,(R (R (R Z1605 u79 79) u91 91) u127 127),(R u121 Z2934 121),(R (R Z5191 u124 124) u127 127)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z7424 u94 94),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,(R u103 Z2007 103),Z3585,(R Z5411 u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z7692 u94 94),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2345 u110 110) u125 125),(R Z4130 u91 91),Z5672⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1322,(R u117 Z2737 117),(R Z4690 u127 127)⟩,⟨⟨(R u68 Z373 68),Z7126,(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1763 u106 106),(R u121 Z2981 121),(R Z5251 u112 112)⟩,⟨⟨(R u15 Z728 15),Z7455,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u103 Z2057 103),Z3735,(R (R Z5478 u91 91) u124 124)⟩,⟨⟨(R u117 Z1058 117),Z7834,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u15 Z2420 15),Z4198,(R Z5694 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6851,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1394,(R u126 (R u117 Z2784 117) 126),(R Z5084 u120 120)⟩,⟨⟨(R Z543 u91 91),Z7194,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u4 Z1834 4),(R Z3075 u64 64),(R Z5319 u91 91)⟩,⟨⟨Z885,Z7507,Z885,Z885⟩,(R u42 Z2140 42),Z3803,(R (R (R Z5503 u91 91) u120 120) u124 124)⟩,⟨(R Z1124 u94 94),(R u121 (R u117 Z2551 117) 121),Z4290,(R Z5806 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6934,(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1497 u94 94) u125 125),Z2878,(R Z5164 u127 127)⟩,⟨⟨(R u68 Z592 68),Z7284,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u117 (R u103 Z1909 103) 117),Z3355,Z5382⟩,⟨⟨Z944,Z7567,Z944,Z944⟩,(R u42 Z2243 42),Z3859,(R Z5565 u127 127)⟩,⟨Z1169,Z2648,Z4480,(R (R Z5834 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6213,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u121 Z1279 121),(R (R Z2717 u120 120) u124 124),(R Z4652 u112 112)⟩,⟨⟨(R u4 Z339 4),Z7076,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u128 (R u96 Z1650 96) 128),(R u121 Z2943 121),(R Z5204 u120 120)⟩,⟨⟨(R u15 Z710 15),Z7429,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u103 Z2012 103),Z3596,(R (R Z5424 u91 91) u112 112)⟩,⟨⟨(R u68 Z1010 68),Z7724,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u46 Z2350 46),Z4158,(R Z5677 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6795,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1336 u94 94),(R u117 Z2744 117),(R Z4708 u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z7135 u94 94),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1791 u39 39),(R u57 Z3002 57),(R Z5285 u112 112)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z7462,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,(R u57 (R u42 Z2086 42) 57),Z3758,(R (R Z5484 u91 91) u120 120)⟩,⟨(R u117 Z1067 117),(R u46 Z2456 46),(R Z4240 u120 120),(R Z5699 u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6902,(R u68 Z162 68),(R u68 Z162 68)⟩,(R Z1419 u32 32),(R u126 (R u117 Z2788 117) 126),(R (R Z5099 u91 91) u124 124)⟩,⟨⟨(R u4 Z551 4),Z7199,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1848 68),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z5326 u91 91) u127 127)⟩,⟨⟨Z901,Z7513,Z901,Z901⟩,(R u46 (R u42 Z2149 42) 46),Z3827,Z5524⟩,⟨Z1129,Z2582,(R Z4310 u127 127),(R (R Z5815 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6941,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1553,(R Z2884 u64 64),(R Z5169 u124 124)⟩,⟨⟨(R u78 Z632 78),Z7299,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u117 Z1917 117),Z3384,(R Z5390 u112 112)⟩,⟨⟨(R Z968 u91 91),(R Z7592 u94 94),(R Z968 u91 91),(R Z968 u91 91)⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3863,(R (R Z5569 u112 112) u124 124)⟩,⟨Z1179,Z2662,Z4496,(R (R Z5840 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6581,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1290,(R u53 Z2725 53),(R (R Z4663 u112 112) u124 124)⟩,⟨⟨(R u4 Z346 4),(R Z7085 u94 94),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u65 Z1692 65),(R u57 Z2948 57),(R Z5214 u91 91)⟩,⟨⟨(R u15 Z714 15),Z7435,(R u15 Z714 15),(R u15 Z714 15)⟩,(R u103 Z2025 103),Z3642,(R (R Z5430 u91 91) u127 127)⟩,⟨⟨Z1023,(R Z7754 u94 94),Z1023,Z1023⟩,Z2402,(R Z4173 u120 120),(R Z5683 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6801,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1343,(R u117 Z2751 117),(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R u65 Z424 65),Z7179,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u103 Z1808 103),(R u57 Z3012 57),(R (R Z5294 u112 112) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7474,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2097 57),Z3776,(R (R (R Z5490 u91 91) u112 112) u120 120)⟩,⟨Z1087,(R u46 Z2469 46),Z4258,(R Z5789 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6909,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1453,(R u53 Z2808 53),(R Z5112 u124 124)⟩,⟨⟨(R u4 Z560 4),Z7229,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1860 68),(R Z3235 u64 64),(R Z5337 u124 124)⟩,⟨⟨Z915,(R Z7523 u94 94),Z915,Z915⟩,Z2212,Z3833,(R Z5552 u112 112)⟩,⟨Z1155,Z2608,(R (R Z4358 u91 91) u124 124),(R (R Z5820 u112 112) u124 124)⟩⟩,⟨⟨⟨Z251,Z6976,Z251,Z251⟩,(R u15 Z1567 15),(R u57 Z2921 57),(R (R Z5175 u112 112) u124 124)⟩,⟨⟨(R Z651 u79 79),Z7399,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u46 Z1942 46),Z3465,(R Z5396 u127 127)⟩,⟨⟨(R u4 Z976 4),(R Z7633 u94 94),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2295,Z3880,(R Z5574 u124 124)⟩,⟨Z1186,Z2667,(R Z4596 u112 112),(R (R Z5846 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6779,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1302,(R u53 Z2731 53),(R Z4678 u120 120)⟩,⟨⟨(R u68 Z361 68),Z7093,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u42 Z1729 42),(R u57 Z2955 57),Z5229⟩,⟨⟨(R u15 Z719 15),(R Z7448 u94 94),(R u15 Z719 15),(R u15 Z719 15)⟩,(R u103 Z2029 103),Z3716,(R (R Z5450 u91 91) u120 120)⟩,⟨⟨(R u53 Z1041 53),Z7788,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u15 Z2408 15),(R Z4180 u124 124),(R (R Z5689 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1358,(R u53 Z2756 53),Z5059⟩,⟨⟨(R Z490 u106 106),Z7189,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u4 Z1825 4),(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z5302 u127 127)⟩,⟨⟨(R u65 Z854 65),Z7481,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),Z3786,(R (R Z5496 u91 91) u124 124)⟩,⟨Z1105,(R u57 (R u53 Z2518 53) 57),Z4282,(R Z5796 u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6917,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1473,(R u53 Z2821 53),(R Z5135 u124 124)⟩,⟨⟨(R u68 Z580 68),(R Z7252 u94 94),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u117 (R u103 Z1900 103) 117),Z3331,Z5357⟩,⟨⟨Z928,Z7536,Z928,Z928⟩,Z2221,Z3840,(R Z5559 u112 112)⟩,⟨Z1163,Z2613,Z4398,(R Z5827 u127 127)⟩⟩,⟨⟨⟨Z277,Z7028,Z277,Z277⟩,Z1571,(R u57 Z2929 57),(R Z5182 u127 127)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z7403,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,Z1966,Z3505,(R (R Z5402 u112 112) u127 127)⟩,⟨⟨(R u4 Z987 4),Z7655,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2334,Z3884,(R Z5580 u127 127)⟩,⟨(R Z1231 u120 120),Z2681,(R Z4612 u124 124),(R Z5853 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5865 u120 120) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 Z1268 121),(R (R Z2714 u120 120) u124 124),(R Z4636 u120 120)⟩,⟨⟨(R u103 Z317 103),Z7071,(R u103 Z317 103),(R u103 Z317 103)⟩,(R u128 (R u96 Z1639 96) 128),(R u121 Z2937 121),(R Z5193 u91 91)⟩,⟨⟨(R u15 Z706 15),Z7425,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u103 Z2008 103),Z3589,(R (R Z5412 u120 120) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R Z7695 u94 94),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z2346 u110 110) u125 125),Z4134,(R Z5673 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6788,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1328,(R u117 Z2738 117),(R Z4692 u127 127)⟩,⟨⟨(R u68 Z379 68),(R Z7129 u94 94),(R u68 Z379 68),(R u68 Z379 68)⟩,(R Z1764 u106 106),Z2999,(R Z5255 u124 124)⟩,⟨⟨(R u15 Z729 15),Z7456,(R u15 Z729 15),(R u15 Z729 15)⟩,(R u103 Z2060 103),Z3737,(R (R Z5480 u91 91) u127 127)⟩,⟨⟨(R u117 Z1059 117),Z7835,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u103 Z2438 103),(R Z4228 u112 112),(R Z5695 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6869,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1397,(R u117 Z2785 117),(R Z5087 u127 127)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z7195,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u4 Z1836 4),(R u57 (R u53 Z3116 53) 57),(R (R Z5320 u91 91) u112 112)⟩,⟨⟨Z888,Z7509,Z888,Z888⟩,(R u46 (R u42 Z2141 42) 46),Z3806,(R (R (R Z5505 u91 91) u120 120) u127 127)⟩,⟨(R Z1126 u94 94),Z2560,(R Z4298 u120 120),(R Z5808 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6937,(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1498 u94 94) u125 125),(R Z2880 u64 64),(R Z5165 u112 112)⟩,⟨⟨Z599,Z7285,Z599,Z599⟩,(R u117 (R u103 Z1911 103) 117),Z3357,(R Z5383 u112 112)⟩,⟨⟨Z956,Z7576,Z956,Z956⟩,(R u42 Z2245 42),Z3860,(R Z5566 u112 112)⟩,⟨Z1172,Z2649,Z4484,(R (R Z5836 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6429,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1280 121),(R (R Z2718 u120 120) u124 124),(R Z4656 u112 112)⟩,⟨⟨(R u4 Z340 4),Z7079,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u128 (R u96 Z1651 96) 128),(R u121 Z2944 121),(R Z5207 u127 127)⟩,⟨⟨(R u15 Z711 15),Z7431,(R u15 Z711 15),(R u15 Z711 15)⟩,(R u103 Z2013 103),Z3601,(R Z5425 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z7733 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u46 (R u42 Z2353 42) 46),Z4165,(R Z5679 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6796 u94 94),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1337 u94 94),(R u117 Z2745 117),(R (R Z4710 u120 120) u124 124)⟩,⟨⟨(R u65 Z415 65),Z7140,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u103 Z1797 103),(R u57 Z3003 57),(R Z5289 u124 124)⟩,⟨⟨Z811,Z7465,Z811,Z811⟩,(R u57 (R u42 Z2089 42) 57),Z3762,(R (R Z5485 u91 91) u124 124)⟩,⟨(R u117 Z1069 117),(R u46 Z2458 46),(R Z4242 u124 124),(R (R Z5702 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6904,(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z1420 u32 32),(R u117 Z2789 117),(R (R Z5101 u91 91) u127 127)⟩,⟨⟨(R u4 Z554 4),Z7200,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1851 68),(R Z3232 u64 64),(R Z5333 u112 112)⟩,⟨⟨Z908,Z7514,Z908,Z908⟩,(R u46 (R u42 Z2154 42) 46),Z3828,(R Z5525 u112 112)⟩,⟨Z1135,Z2585,(R Z4346 u91 91),(R Z5817 u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6943,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1564,(R Z2885 u64 64),(R Z5171 u127 127)⟩,⟨⟨(R u78 Z633 78),Z7301,(R u78 Z633 78),(R u78 Z633 78)⟩,Z1924,Z3412,Z5391⟩,⟨⟨(R Z969 u91 91),Z7599,(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3866,(R (R Z5571 u112 112) u127 127)⟩,⟨Z1180,Z2663,(R Z4502 u124 124),(R (R Z5842 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6716,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1291,(R u53 Z2726 53),(R (R Z4664 u112 112) u124 124)⟩,⟨⟨(R u4 Z351 4),Z7087,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u65 Z1694 65),(R u57 (R u42 Z2949 42) 57),(R Z5216 u91 91)⟩,⟨⟨(R u15 Z715 15),Z7437,(R u15 Z715 15),(R u15 Z715 15)⟩,(R u103 Z2026 103),Z3647,(R Z5446 u91 91)⟩,⟨⟨(R u53 Z1027 53),(R Z7760 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2404,(R Z4174 u120 120),(R Z5684 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6803,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1346,(R (R u117 Z2752 117) u125 125),(R (R Z4726 u124 124) u127 127)⟩,⟨⟨(R Z461 u14 14),Z7180,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1815,(R u57 Z3014 57),(R (R Z5295 u112 112) u124 124)⟩,⟨⟨(R u65 Z843 65),Z7476,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2121 121),Z3778,(R (R (R Z5491 u91 91) u112 112) u124 124)⟩,⟨Z1088,Z2472,Z4266,Z5790⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6910,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1469,(R u53 Z2810 53),(R Z5114 u127 127)⟩,⟨⟨(R u4 Z563 4),Z7242,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1862 68),Z3237,(R Z5339 u127 127)⟩,⟨⟨Z916,(R Z7525 u94 94),Z916,Z916⟩,Z2215,Z3835,(R Z5555 u120 120)⟩,⟨Z1156,Z2609,(R (R Z4366 u91 91) u127 127),(R (R Z5822 u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z6986,(R Z254 u14 14),(R Z254 u14 14)⟩,Z1568,(R u57 Z2922 57),(R (R Z5177 u112 112) u127 127)⟩,⟨⟨(R u78 Z680 78),Z7400,(R u78 Z680 78),(R u78 Z680 78)⟩,Z1954,Z3493,(R Z5397 u112 112)⟩,⟨⟨(R u4 Z978 4),Z7635,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u46 Z2297 46),Z3881,(R Z5576 u127 127)⟩,⟨(R u96 Z1210 96),Z2668,Z4600,(R (R (R Z5847 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6781,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1305,(R u53 Z2732 53),(R Z4680 u120 120)⟩,⟨⟨(R u68 Z366 68),Z7120,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1744,(R u57 (R u42 Z2956 42) 57),(R Z5231 u120 120)⟩,⟨⟨(R u15 Z722 15),(R Z7450 u94 94),(R u15 Z722 15),(R u15 Z722 15)⟩,Z2030,Z3718,(R (R Z5451 u91 91) u124 124)⟩,⟨⟨(R u53 Z1043 53),Z7789,(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u15 Z2411 15),(R Z4186 u127 127),(R (R Z5690 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1363,(R u53 Z2757 53),(R Z5072 u127 127)⟩,⟨⟨(R u15 Z512 15),Z7190,(R u15 Z512 15),(R u15 Z512 15)⟩,(R u4 Z1827 4),Z3072,(R Z5303 u120 120)⟩,⟨⟨Z859,Z7501,Z859,Z859⟩,(R u121 Z2128 121),Z3787,(R (R Z5498 u91 91) u127 127)⟩,⟨Z1114,(R u121 (R u117 Z2538 117) 121),Z4284,(R (R Z5798 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6923,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1487,(R u117 (R u103 Z2844 103) 117),(R Z5137 u127 127)⟩,⟨⟨(R u68 Z581 68),Z7259,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u117 Z1903 117),Z3337,(R Z5359 u120 120)⟩,⟨⟨Z935,Z7544,Z935,Z935⟩,Z2236,Z3841,Z5560⟩,⟨Z1165,Z2623,(R Z4406 u120 120),(R Z5828 u120 120)⟩⟩,⟨⟨⟨Z281,Z7038,Z281,Z281⟩,(R u15 Z1572 15),(R u121 Z2930 121),(R Z5183 u120 120)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z7406,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,(R Z1971 u110 110),Z3540,(R Z5404 u120 120)⟩,⟨⟨(R u4 Z989 4),Z7673,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2336,Z3885,(R (R Z5581 u120 120) u124 124)⟩,⟨Z1235,Z2684,(R Z4622 u112 112),(R (R Z5857 u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14475 ok14475)
