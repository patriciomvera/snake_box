import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908580172857402) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 1080989262411497556) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 1153040261258608652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523751535)) (node (node (lf 5033271307) (lf 1144039658134208519) (lf 5033271307) (lf 5033271307)) (node (lf 12819193999) (lf 1022424876948422668) (lf 12819193999) (lf 12819193999)) (node (lf 14967054535) (lf 120958896750614) (lf 14967054535) (lf 14967054535)) (lf 2072701)) (node (node (lf 12147925139) (lf 8412643138097551884340) (lf 12147925139) (lf 12147925139)) (node (lf 12416614552) (lf 1044959918455324698) (lf 12416614552) (lf 12416614552)) (node (lf 1843423) (lf 8560081975002093977638) (lf 1843423) (lf 1843423)) (lf 3326231)) (node (node (lf 990895282853200020) (lf 1135009369001230394) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12027736542807803314182) (lf 15235514556) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 1153035866970128452) (lf 66528037642343) (lf 66528037642343)) (lf 3318163))) (node (node (node (lf 1597575) (lf 981897977524863054) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 8486529214475047567450) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 1153025967741452302) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510992464)) (node (node (lf 11610988683) (lf 8264952087519248678956) (lf 11610988683) (lf 11610988683)) (node (lf 11879686313) (lf 1022424877082640398) (lf 11879686313) (lf 11879686313)) (node (lf 1108004269683425430) (lf 1153029267081691162) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 141304358756543)) (node (node (lf 5973155865) (lf 8855446060660679245876) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 140752723378208) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 1153029268558086192) (lf 53332287299617) (lf 53332287299617)) (lf 3227943)) (node (node (lf 14966546575) (lf 8486529206778466173004) (lf 14966546575) (lf 14966546575)) (node (lf 7047094345) (lf 140752723673156) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 1153049061915164752) (lf 132506789388457) (lf 132506789388457)) (lf 3449251))) (node (node (node (lf 188423) (lf 8926462036) (lf 188423) (lf 188423)) (node (lf 1400971) (lf 1135030259722158176) (lf 1400971) (lf 1400971)) (node (lf 62128917192781) (lf 1153009475469443092) (lf 62128917192781) (lf 62128917192781)) (lf 8892402629997261095088)) (node (node (lf 5435957263) (lf 9298086849239174463532) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447603) (lf 1022424877485293588) (lf 103916265447603) (lf 103916265447603)) (node (lf 190221820583962) (lf 8560118000500578123808) (lf 190221820583962) (lf 190221820583962)) (lf 3195139)) (node (node (lf 1269907) (lf 8265060181606887161914) (lf 1269907) (lf 1269907)) (node (lf 17114325179) (lf 124807187578918) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 7674701319752812838968) (lf 123709622460577) (lf 123709622460577)) (lf 3375425)) (node (node (lf 1319065) (lf 113257751412814) (lf 1319065) (lf 1319065)) (node (lf 6107553867) (lf 140752723837016) (lf 6107553867) (lf 6107553867)) (lf 2056429) (lf 8926461959))) (node (node (node (lf 1384583) (lf 1135026961187028997) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 9372081023002843512934) (lf 130304812916909) (lf 130304812916909)) (node (lf 8855446076609906966728) (lf 1153035863748902932) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 991317)) (node (node (lf 1543675923) (lf 9372026947921477763116) (lf 1543675923) (lf 1543675923)) (node (lf 3825524759) (lf 1022431474689376278) (lf 3825524759) (lf 3825524759)) (node (lf 16980353243) (lf 1153018272636338212) (lf 16980353243) (lf 16980353243)) (lf 3162383)) (node (node (lf 14832328853) (lf 102262635135034) (lf 14832328853) (lf 14832328853)) (node (lf 46734412161093) (lf 140752723509296) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062977070778040484) (lf 140750777450566) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 1144027563506466894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 1153003977374351372) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8389501005) (lf 927840488345157684)))) (node (node (node (node (lf 286727) (lf 1135009369000722439) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 1080990361923141716) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898083468) (lf 1153002877996924942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119)) (node (node (lf 11476770955) (lf 1144046255808168048) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731369638) (lf 124809334849548) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14564253847) (lf 1153029266813255702) (lf 14564253847) (lf 14564253847)) (lf 139104127525053)) (node (node (lf 1253527) (lf 981883680853753908) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 1022408385615937568) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 1153025969352065062) (lf 17114587355) (lf 17114587355)) (lf 3178785)) (node (node (lf 12819112091) (lf 927853681478058060) (lf 12819112091) (lf 12819112091)) (node (lf 13893165251) (lf 17181728956) (lf 13893165251) (lf 13893165251)) (node (lf 66528037642341) (lf 1153049061109858372) (lf 66528037642341) (lf 66528037642341)) (lf 3424615))) (node (node (node (lf 1597603) (lf 1080977169327194190) (lf 1597603) (lf 1597603)) (node (lf 3020251171) (lf 9298239996915272777818) (lf 3020251171) (lf 3020251171)) (node (lf 8781650092566125297862) (lf 1153035863346249742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312604388730732592)) (node (node (lf 1171471) (lf 7527109346167288709164) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 124809334865934) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 140752253567002) (lf 66526963769429) (lf 66526963769429)) (lf 9445881521099197104318)) (node (node (lf 14563877015) (lf 1026919679140855860) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 1022418281489170468) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490653) (lf 8191291214212866113584) (lf 141302345490653) (lf 141302345490653)) (lf 3375405)) (node (node (lf 14966841495) (lf 1035940072535146572) (lf 14966841495) (lf 14966841495)) (node (lf 14564270279) (lf 1022439174492110918) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 140753059414120) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391869))) (node (node (node (lf 1237127) (lf 138547391594580) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 9298194966416557129828) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461164236816) (lf 1153011674492731412) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023651)) (node (node (lf 3288604689) (lf 1026915279752036396) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1044959918052671508) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350219) (lf 990896382364074016) (lf 122610379350219) (lf 122610379350219)) (lf 3383707)) (node (node (lf 12550627475) (lf 927843783457488954) (lf 12550627475) (lf 12550627475)) (node (lf 4228259873) (lf 1022435873809694758) (lf 4228259873) (lf 4228259873)) (node (lf 9445746397716005191840) (lf 1153025970560024632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195205)) (node (node (lf 15100813465) (lf 9298140911126400680014) (lf 15100813465) (lf 15100813465)) (node (lf 14698520779) (lf 17181728988) (lf 14698520779) (lf 14698520779)) (lf 2056431) (lf 927836090298646572))) (node (node (node (lf 1646725) (lf 1035951068658057312) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486564) (lf 1144052852273938552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8855446076609906933904) (lf 1153049057888632852) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1024053)) (node (node (lf 10403094675) (lf 837768492375031860) (lf 10403094675) (lf 10403094675)) (node (lf 170428463366166) (lf 140754333909014) (lf 170428463366166) (lf 170428463366166)) (node (lf 16980353229) (lf 1153022670682914852) (lf 16980353229) (lf 16980353229)) (lf 3326223)) (node (node (lf 10805747853) (lf 981886981401952314) (lf 10805747853) (lf 10805747853)) (node (lf 97926681115941660810297348) (lf 1022424879901212728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 140751985410136) (lf 57731273252903) (lf 57731273252903)) (lf 3260753)) (node (node (lf 125906229502117) (lf 1035947767908483156) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 7231862344203410636812) (lf 114912724082885) (lf 114912724082885)) (lf 16980517101) (lf 1026919680013271092)))) (node (node (node (node (lf 286739) (lf 981896878013235276) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 131949449314388) (lf 7046897705) (lf 7046897705)) (node (lf 61029271347279) (lf 1153012773601722382) (lf 61029271347279) (lf 61029271347279)) (lf 1974511)) (node (node (lf 11476885643) (lf 139647037456504) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176328683662) (lf 1022398488803180558) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14161600663) (lf 140752253534230) (lf 14161600663) (lf 14161600663)) (lf 9445872513899808129212)) (node (node (lf 2214797335) (lf 1080962874132299828) (lf 2214797335) (lf 2214797335)) (node (lf 1414164371814563866) (lf 1022421579755667488) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114587343) (lf 8560118009296671146032) (lf 17114587343) (lf 17114587343)) (lf 3326241)) (node (node (lf 14966595735) (lf 1026932871938080844) (lf 14966595735) (lf 14966595735)) (node (lf 4899528773) (lf 1044959920871243838) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 999920076843630662) (lf 66528037642281) (lf 66528037642281)) (lf 3457387))) (node (node (node (lf 303109) (lf 1135020364855738446) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 8486529217773582450784) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092566125265038) (lf 1153043559927758862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419347153)) (node (node (lf 13892722831) (lf 9297996777246626889772) (lf 13892722831) (lf 13892722831)) (node (lf 12550840499) (lf 140754333843470) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210304249880) (lf 7305658338692754096160) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 141304358904033)) (node (node (lf 14563942553) (lf 9371981916323250487348) (lf 14563942553) (lf 14563942553)) (node (lf 1135011022429913260) (lf 1022425978070679588) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345490593) (lf 140752253747248) (lf 141302345490593) (lf 141302345490593)) (lf 3424567)) (node (node (lf 999903581619568790) (lf 1135019264605880396) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15638012101) (lf 124809335406672) (lf 15638012101) (lf 15638012101)) (lf 893003) (lf 3539325))) (node (node (node (lf 204817) (lf 139647037456468) (lf 204817) (lf 204817)) (node (lf 11068532859376786292748) (lf 9372026978707803340900) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132505178595529) (lf 7010591491709087449108) (lf 132505178595529) (lf 132505178595529)) (lf 2056403)) (node (node (lf 11879456911) (lf 981879284820557868) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 1022405086409916438) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675162) (lf 1153029267484344352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260681)) (node (node (lf 14698111115) (lf 927843785873408058) (lf 14698111115) (lf 14698111115)) (node (lf 175926021586976) (lf 1022418282294476848) (lf 175926021586976) (lf 175926021586976)) (node (lf 1876195) (lf 1153035866164822072) (lf 1876195) (lf 1876195)) (lf 3162439)) (node (node (lf 11208532131) (lf 8486529207877977800782) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 140754334498910) (lf 13893197963) (lf 13893197963)) (lf 1859755) (lf 94566926450732))) (node (node (node (lf 1384601) (lf 1135030259721961479) (lf 1384601) (lf 1384601)) (node (lf 12819243179) (lf 1022401787203895308) (lf 12819243179) (lf 12819243179)) (node (lf 1728659) (lf 1153011674626949142) (lf 1728659) (lf 1728659)) (lf 2089207)) (node (node (lf 12013723795) (lf 9371783757939645825076) (lf 12013723795) (lf 12013723795)) (node (lf 466985) (lf 1022413882771505178) (lf 466985) (lf 466985)) (node (lf 69825498701915) (lf 140750106165284) (lf 69825498701915) (lf 69825498701915)) (lf 3277077)) (node (node (lf 14832377997) (lf 1008908579166224442) (lf 14832377997) (lf 14832377997)) (node (lf 8412634141899923931268) (lf 124809335210040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 140752388063326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 8412526040113556504708) (lf 1144034160575987796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 846777894411108364) (lf 112713566560397) (lf 112713566560397)) (lf 15906676941) (lf 1144013270459334708)))) (node (node (node (node (lf 1335429) (lf 1135019265344110668) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 139646433427540) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 990893082621181966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2089199)) (node (node (lf 9887652990688889487364) (lf 6862999537914772619308) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703085) (lf 1022408384407977998) (lf 7583703085) (lf 7583703085)) (node (lf 16577519767) (lf 1153018271965249562) (lf 16577519767) (lf 16577519767)) (lf 210015244632126)) (node (node (lf 3825410069) (lf 8412697181293080428596) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 1022435873407041568) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 120958896963632) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 10403111055) (lf 1144026463994544204) (lf 10403111055) (lf 10403111055)) (node (lf 5436416069) (lf 1022435875822960708) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 1153040265822011472) (lf 132506789404901) (lf 132506789404901)) (lf 3457393))) (node (node (node (lf 1351813) (lf 125353251864660) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 8855473106447699329120) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434573) (lf 1153003977911222292) (lf 62127843434573) (lf 62127843434573)) (lf 132506789224625)) (node (node (lf 1187857) (lf 8265060173910305767468) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1022408384810631188) (lf 12550824083) (lf 12550824083)) (node (lf 15101272217) (lf 7969786161343779700768) (lf 15101272217) (lf 15101272217)) (lf 141304291885280)) (node (node (lf 1270046982567772170) (lf 1144013269855305780) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1040447) (lf 1044959919126413348) (lf 1040447) (lf 1040447)) (node (lf 141302345474257) (lf 882808893406216248) (lf 141302345474257) (lf 141302345474257)) (lf 3473723)) (node (node (lf 1318945) (lf 1008919572671791182) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769540) (lf 140754334384208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 614443) (lf 3441023))) (node (node (node (lf 598041) (lf 1035947770123173978) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 9298240003512342544486) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579145) (lf 140750106034196) (lf 132505178579145) (lf 132505178579145)) (lf 1728691)) (node (node (lf 11879587985) (lf 1026915281094344748) (lf 11879587985) (lf 11879587985)) (node (lf 846776247694688404) (lf 1022418280549646358) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709890977997) (lf 1153040262600785952) (lf 123709890977997) (lf 123709890977997)) (lf 3195149)) (node (node (lf 12684894363) (lf 1008908577555513402) (lf 12684894363) (lf 12684894363)) (node (lf 13624713411) (lf 1022431476434206768) (lf 13624713411) (lf 13624713411)) (node (lf 7047258149) (lf 140750240579646) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 1351717) (lf 1080977168320561230) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1152999579327774732) (lf 1679437) (lf 1679437)) (lf 7584194661) (lf 1144008872412823596))) (node (node (node (lf 1138699) (lf 1035953267681312868) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 1022413881831981068) (lf 12819243151) (lf 12819243151)) (node (lf 5973385237) (lf 1153018271696814102) (lf 5973385237) (lf 5973385237)) (lf 2072827)) (node (node (lf 10182836929063844724740) (lf 8412634130898297126964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639449) (lf 1022424877887946778) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195727) (lf 140752253648932) (lf 123710025195727) (lf 123710025195727)) (lf 3211543)) (node (node (lf 14832607381) (lf 1035930176930496570) (lf 14832607381) (lf 14832607381)) (node (lf 1630279) (lf 124807724630084) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 999920076306759742) (lf 62129454243941) (lf 62129454243941)) (lf 3391835)) (node (node (lf 15503515811) (lf 123153356161108) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301325) (lf 1153025967607234572) (lf 121510062301325) (lf 121510062301325)) (lf 15906480301) (lf 102260219002885))))) (node (node (node (node (node (lf 155653) (lf 102263507845178) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 125352379449428) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 140752253452300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211023)) (node (node (lf 1812062219) (lf 1144039658738401380) (lf 1812062219) (lf 1812062219)) (node (lf 12819161231) (lf 1022425976460066828) (lf 12819161231) (lf 12819161231)) (node (lf 16577716441) (lf 140750106050582) (lf 16577716441) (lf 16577716441)) (lf 25502392428)) (node (node (lf 810731505810817156) (lf 927840487338524724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 140752723329050) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321423) (lf 1153018272770555942) (lf 15101321423) (lf 15101321423)) (lf 3162395)) (node (node (lf 990895282853200012) (lf 1144016568390189114) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12027736546106405347334) (lf 16846127292) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454243913) (lf 1153040265016705092) (lf 62129454243913) (lf 62129454243913)) (lf 3375457))) (node (node (node (lf 1597579) (lf 1008919575289135182) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1026940569861783642) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 990900779202691086) (lf 122609573945487) (lf 122609573945487)) (lf 13577312605488510992432)) (node (node (lf 13758472331) (lf 810742498980167724) (lf 13758472331) (lf 13758472331)) (node (lf 11879686289) (lf 1022425976594284558) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568620961942) (lf 1153030366593335322) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 9445881521099734106334)) (node (node (lf 10268893333) (lf 1008905280631341108) (lf 10268893333) (lf 10268893333)) (node (lf 12685107373) (lf 140754333990944) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315920) (lf 8191246178216592326704) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863)) (node (node (lf 14966841499) (lf 8855464088253328293964) (lf 14966841499) (lf 14966841499)) (node (lf 7047159881) (lf 1022431477910601798) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461640) (lf 140752254074968) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3187075))) (node (node (node (lf 319495) (lf 8053751815) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1144037459111116896) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 846766899831537684) (lf 62127843418129) (lf 62127843418129)) (lf 9445818464107209818288)) (node (node (lf 2214731789) (lf 9371873825534146887724) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 1022431474555158548) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224209946) (lf 1153022670414479392) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3416479)) (node (node (lf 1269899) (lf 8855355991966666555450) (lf 1269899) (lf 1269899)) (node (lf 2089151) (lf 1022424878693253158) (lf 2089151) (lf 2089151)) (node (lf 141302345441441) (lf 7969849224932702535736) (lf 141302345441441) (lf 141302345441441)) (lf 3408193)) (node (node (lf 1319057) (lf 1135020364117213262) (lf 1319057) (lf 1319057)) (node (lf 6107521035) (lf 140754334449752) (lf 6107521035) (lf 6107521035)) (lf 1941707) (lf 810742499852582956))) (node (node (node (lf 1646727) (lf 1135026961187028999) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 1135039055815180400) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 1153040261795479572) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 991285)) (node (node (lf 1812111379) (lf 1135001672419835948) (lf 1812111379) (lf 1812111379)) (node (lf 4228177943) (lf 1022435872735952918) (lf 4228177943) (lf 4228177943)) (node (lf 139103322218701) (lf 846777896021721124) (lf 139103322218701) (lf 139103322218701)) (lf 3211535)) (node (node (lf 12684845197) (lf 1135009369000935482) (lf 12684845197) (lf 12684845197)) (node (lf 55531042086981) (lf 140754334122032) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 120960239239248) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178833)) (node (node (lf 99517413499043) (lf 9372081009808703979598) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386380) (lf 6493974566855176880140) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389500973) (lf 98961684070407)))) (node (node (node (node (lf 548871) (lf 1135009369739460666) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 126451891093588) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 1153003977508569102) (lf 1695823) (lf 1695823)) (lf 16175194343)) (node (node (lf 13624254603) (lf 138547391594616) (lf 13624254603) (lf 13624254603)) (node (lf 1071953479747289230) (lf 1044959917515800588) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 16577667223) (lf 1153030366324899862) (lf 16577667223) (lf 16577667223)) (lf 1153060609606910172)) (node (node (lf 1237139) (lf 1008905279020630068) (lf 1237139) (lf 1237139)) (node (lf 34638576050203) (lf 1022413883174158368) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827035) (lf 1153030367398641702) (lf 1827035) (lf 1827035)) (lf 3211553)) (node (node (lf 14966595739) (lf 9298086866831360507980) (lf 14966595739) (lf 14966595739)) (node (lf 15503843527) (lf 17181925564) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227529) (lf 990906280519008326) (lf 62129454227529) (lf 62129454227529)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 113258624122958) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1135026961187274842) (lf 3959791659) (lf 3959791659)) (node (lf 8191291231262545068174) (lf 1153040261392826382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419363537)) (node (node (lf 1215980696489771014) (lf 837764094328520748) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132503030833321) (lf 1022439170734014478) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287332377) (lf 1153043560733065242) (lf 53332287332377) (lf 53332287332377)) (lf 9408965512754617893054)) (node (node (lf 12416393365) (lf 9371972909123995729972) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971885) (lf 124807187562532) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025179345) (lf 1153035865627951152) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)) (node (node (lf 14966841487) (lf 9371981929517390020684) (lf 14966841487) (lf 14966841487)) (node (lf 15638012103) (lf 1044959921408114758) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110232232) (lf 1153049062854688862) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3416479))) (node (node (node (lf 1368199) (lf 138546787287047) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9371981942711529554020) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 6789194534027151147028) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 5436088337) (lf 94566053740588) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 140752723279892) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610379350171) (lf 1153025968949411872) (lf 122610379350171) (lf 122610379350171)) (lf 3178761)) (node (node (lf 12550627467) (lf 8043708259921224646714) (lf 12550627467) (lf 12550627467)) (node (lf 3825606689) (lf 124809335062566) (lf 3825606689) (lf 3825606689)) (node (lf 9445746397716005126304) (lf 8560172056890246201400) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227973)) (node (node (lf 1335331) (lf 1008919574282502222) (lf 1335331) (lf 1335331)) (node (lf 13758980235) (lf 17181925596) (lf 13758980235) (lf 13758980235)) (lf 1958091) (lf 94567060373548))) (node (node (node (lf 1253521) (lf 123154228772960) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1022395190134030348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609772716176) (lf 1153006177068728342) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 827477)) (node (node (lf 12013707411) (lf 8855274923874838855732) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1022405086678351898) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520908) (lf 882808892064038948) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3178773)) (node (node (lf 12684894357) (lf 9298140900131284402234) (lf 12684894357) (lf 12684894357)) (node (lf 97926681115943860034904068) (lf 1022425979412856888) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1612349146718330950) (lf 122060556173406) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 3342673)) (node (node (lf 6641602578041397330052) (lf 1080983764853276756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301387) (lf 1153011673955860492) (lf 121510062301387) (lf 121510062301387)) (lf 16175177933) (lf 1080962875541815348)))) (node (node (node (node (lf 548899) (lf 112159112495180) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1135039055815114836) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 846773496498749454) (lf 52232238784527) (lf 52232238784527)) (lf 16040911055)) (node (node (lf 13624369291) (lf 1144052852273938437) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1022399588314824718) (lf 1450033) (lf 1450033)) (node (lf 16577716423) (lf 1153043560464629782) (lf 16577716423) (lf 16577716423)) (lf 1139548160517701820)) (node (node (lf 3825410071) (lf 98964100251700) (lf 3825410071) (lf 3825410071)) (node (lf 172627285327898) (lf 1022424878290599968) (lf 172627285327898) (lf 172627285327898)) (node (lf 1827023) (lf 1153022671488221232) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 12819112079) (lf 1035940071327039564) (lf 12819112079) (lf 12819112079)) (node (lf 5436416071) (lf 140752723623998) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 140752253927494) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3285391))) (node (node (node (lf 565253) (lf 1144027564110495822) (lf 565253) (lf 565253)) (node (lf 10994520700901422022666) (lf 8855464099248444571744) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092016033906830) (lf 1153049057485979662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057660081)) (node (node (lf 1171595) (lf 9371783753541599313964) (lf 1171595) (lf 1171595)) (node (lf 12148170915) (lf 1022401787740766228) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601361141784) (lf 8560036935707285307424) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 141304224686305)) (node (node (lf 14564139161) (lf 1080962874669400116) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 1022431475628900388) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1153043562209460272) (lf 123709890961617) (lf 123709890961617)) (lf 3359035)) (node (node (lf 999903581619568782) (lf 1144026463994839116) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 14564335817) (lf 1022439175163199568) (lf 14564335817) (lf 14564335817)) (lf 892971) (lf 3359103))) (node (node (node (lf 335889) (lf 1008926172358901850) (lf 335889) (lf 335889)) (node (lf 11068532859376786243596) (lf 1135032458745413732) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353743) (lf 7969822183543728963604) (lf 132506252353743) (lf 132506252353743)) (lf 2056371)) (node (node (lf 14026940559) (lf 9298140892434703007788) (lf 14026940559) (lf 14026940559)) (node (lf 846777897163571364) (lf 1022407285433204758) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9224371956933029609626) (lf 8560181050895361425440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293449)) (node (node (lf 14698373275) (lf 9298086856935755857978) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 124807187660848) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 140752253812792) (lf 1892579) (lf 1892579)) (lf 3227975)) (node (node (lf 11476967587) (lf 8855464089352839921742) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 140753059471464) (lf 14698504387) (lf 14698504387)) (lf 2056395) (lf 94567060668460))) (node (node (node (lf 1646745) (lf 1135030260460388448) (lf 1646745) (lf 1646745)) (node (lf 11879669903) (lf 1022405085738827788) (lf 11879669903) (lf 11879669903)) (node (lf 14698569923) (lf 7305658333195195957270) (lf 14698569923) (lf 14698569923)) (lf 2023655)) (node (node (lf 14161207443) (lf 7600977391653600460852) (lf 14161207443) (lf 14161207443)) (node (lf 466969) (lf 1022418280818081818) (lf 466969) (lf 466969)) (node (lf 69825498701903) (lf 1153029267752779812) (lf 69825498701903) (lf 69825498701903)) (lf 3293461)) (node (node (lf 14832607393) (lf 9298167921729048674362) (lf 14832607393) (lf 14832607393)) (node (lf 1026930679425286276) (lf 1044959920468590648) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 140753059151976) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145)) (node (node (lf 8412526040113757855876) (lf 1026943867054456916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510062301381) (lf 1153022669072302092) (lf 121510062301381) (lf 121510062301381)) (lf 15906676909) (lf 918836587491065914)))) (node (node (node (node (lf 1138823) (lf 1144026464598868044) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 1144052852273938516) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945547) (lf 1153022669206519822) (lf 122609573945547) (lf 122609573945547)) (lf 1958095)) (node (node (lf 9887797105876965343236) (lf 7527082324569524437036) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703081) (lf 1022413881966198798) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568621060294) (lf 1153022670011826202) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 210015244501054)) (node (node (lf 5972893717) (lf 981883682867068980) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 124809335013408) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 140750106263600) (lf 53332690018385) (lf 53332690018385)) (lf 3309861)) (node (node (lf 12819062935) (lf 981896877006602316) (lf 12819062935) (lf 12819062935)) (node (lf 5973286981) (lf 124809335308356) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659657) (lf 999920077514719312) (lf 128108608659657) (lf 128108608659657)) (lf 3482023))) (node (node (node (lf 1613957) (lf 126452897726548) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 1035951067651424352) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 1153006176934510612) (lf 62128917192783) (lf 62128917192783)) (lf 141303419117745)) (node (node (lf 1140973581) (lf 918828890037256236) (lf 1140973581) (lf 1140973581)) (node (lf 837768498751226002) (lf 1022413882368851988) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123159866572952) (lf 1153018272367902752) (lf 123159866572952) (lf 123159866572952)) (lf 1157564759124345056)) (node (node (lf 1270064574753816586) (lf 9372080995515052818484) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341883) (lf 140752723410980) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 936852088934760504) (lf 123709890896033) (lf 123709890896033)) (lf 3506491)) (node (node (lf 6509830169) (lf 1026933971449708622) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 124809335472216) (lf 1663051) (lf 1663051)) (lf 1630363545496010794) (lf 3473791))) (node (node (node (lf 79791760605869320014184452) (lf 1080983766396960858) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 9372026979807314968678) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353741) (lf 990896381558767636) (lf 132506252353741) (lf 132506252353741)) (lf 1126035161941164210)) (node (node (lf 14027071633) (lf 9371972904725949218860) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163456660) (lf 124807187447830) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15101305051) (lf 140752253616160) (lf 15101305051) (lf 15101305051)) (lf 3244301)) (node (node (lf 14832378011) (lf 1026922976333430842) (lf 14832378011) (lf 14832378011)) (node (lf 14161584323) (lf 1022435874480783408) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 120959433932868) (lf 57731139018789) (lf 57731139018789)) (lf 3375437)) (node (node (lf 55528894341157) (lf 9298239990318203011150) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 6051198665889813790732) (lf 44535388921869) (lf 44535388921869)) (lf 8389533805) (lf 837768495663366196))) (node (node (node (lf 1006739467) (lf 125353252028516) (lf 1006739467) (lf 1006739467)) (node (lf 16040583345) (lf 1022418279878557708) (lf 16040583345) (lf 16040583345)) (node (lf 14967054547) (lf 7674674279463350894614) (lf 14967054547) (lf 14967054547)) (lf 2089211)) (node (node (lf 10182981044251920580612) (lf 918833288083767348) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639541) (lf 1022431474957811738) (lf 8120639541) (lf 8120639541)) (node (lf 15101321435) (lf 1153043561404153892) (lf 15101321435) (lf 15101321435)) (lf 3227927)) (node (node (lf 14832607373) (lf 1080966173204283450) (lf 14832607373) (lf 14832607373)) (node (lf 56630151028807) (lf 124807858847814) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 140752253861950) (lf 66527500755045) (lf 66527500755045)) (lf 3473755)) (node (node (lf 1035920284480454790) (lf 1135030259721961556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 1153029266142167052) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007367613317292) (lf 102260219002887))))) (node (node (node (node (node (lf 90119) (lf 102263642062906) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 1135032458745249876) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132620) (lf 1153043559793541132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735143)) (node (node (lf 9597722763) (lf 126452897874022) (lf 9597722763) (lf 9597722763)) (node (lf 16040583311) (lf 1022431474018287628) (lf 16040583311) (lf 16040583311)) (node (lf 14967054487) (lf 990896381692985366) (lf 14967054487) (lf 14967054487)) (lf 141304224653501)) (node (node (lf 1237015) (lf 9298086853637220974644) (lf 1237015) (lf 1237015)) (node (lf 12416516248) (lf 140754333941786) (lf 12416516248) (lf 12416516248)) (node (lf 17114603743) (lf 8560118003799113007142) (lf 17114603743) (lf 17114603743)) (lf 3195163)) (node (node (lf 10805797015) (lf 9372080998813587701818) (lf 10805797015) (lf 10805797015)) (node (lf 13893181639) (lf 124809469460574) (lf 13893181639) (lf 13893181639)) (node (lf 62129454243881) (lf 140752253911108) (lf 62129454243881) (lf 62129454243881)) (lf 3408225))) (node (node (node (lf 1335443) (lf 1035941173053407310) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1035947769116541018) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 1153030365788028942) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488510795824)) (node (node (lf 13758734477) (lf 9297969755648862617644) (lf 13758734477) (lf 13758734477)) (node (lf 16174686381) (lf 1022431474152505358) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568218308758) (lf 1153035864151556122) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 9445881521099734106302)) (node (node (lf 10805780631) (lf 8486529193584326639668) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021037) (lf 1022408385884373028) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212121) (lf 8560181059691454447664) (lf 123710025212121) (lf 123710025212121)) (lf 3326247)) (node (node (lf 12819030159) (lf 1026932873280389196) (lf 12819030159) (lf 12819030159)) (node (lf 13490512069) (lf 1022435875957178438) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461608) (lf 1153043564893814872) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3219847))) (node (node (node (lf 581639) (lf 9060679764) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 9372081019704308629600) (lf 12550758539) (lf 12550758539)) (node (lf 101553310987325458780586000) (lf 7231862348601457147924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445818464106941382832)) (node (node (lf 3288473613) (lf 981879282807242796) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 1022435872601735188) (lf 103915996995749) (lf 103915996995749)) (node (lf 190221619118106) (lf 120958896832544) (lf 190221619118106) (lf 190221619118106)) (lf 3514795)) (node (node (lf 1532059) (lf 918836586618650682) (lf 1532059) (lf 1532059)) (node (lf 4228325425) (lf 1022425978204897318) (lf 4228325425) (lf 4228325425)) (node (lf 141302345375905) (lf 990896383974686776) (lf 141302345375905) (lf 141302345375905)) (lf 3522881)) (node (node (lf 1843361) (lf 1144027563506171982) (lf 1843361) (lf 1843361)) (node (lf 13893214411) (lf 124809469722718) (lf 13893214411) (lf 13893214411)) (lf 1941675) (lf 837764097616855084))) (node (node (node (lf 1253509) (lf 1135026961925505114) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 1144046255204139120) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855378520966094717072) (lf 140752253517844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1024101)) (node (node (lf 1812127763) (lf 1144008871808794668) (lf 1812127763) (lf 1812127763)) (node (lf 170428463513638) (lf 124809334931478) (lf 170428463513638) (lf 170428463513638)) (node (lf 15101305037) (lf 7231952429390097743908) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 14832328845) (lf 1144016568389894202) (lf 14832328845) (lf 14832328845)) (node (lf 97926090784102505085681668) (lf 124807187726392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044961022799544484) (lf 140751448539216) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211601)) (node (node (lf 125906229436579) (lf 1008926169741606996) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124496039062568972) (lf 7674566187574735667212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7315497005) (lf 98965106884660)))) (node (node (node (node (lf 155659) (lf 927853682484691020) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 1135033558256894036) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 7674566188674247294990) (lf 52232238784583) (lf 52232238784583)) (lf 17114734831)) (node (node (lf 10403045515) (lf 138547525812344) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369614) (lf 140752723214348) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14967005383) (lf 1153035863883120662) (lf 14967005383) (lf 14967005383)) (lf 1153060609606910140)) (node (node (lf 1253401) (lf 1026919677798547508) (lf 1253401) (lf 1253401)) (node (lf 172627486793770) (lf 1022418281220735008) (lf 172627486793770) (lf 172627486793770)) (node (lf 14967070927) (lf 1153035864956862502) (lf 14967070927) (lf 14967070927)) (lf 3244321)) (node (node (lf 10805764239) (lf 9371873843126332932172) (lf 10805764239) (lf 10805764239)) (node (lf 8486430125394151096454) (lf 1022424880303865918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 1153035867104346182) (lf 62129454227497) (lf 62129454227497)) (lf 3342697))) (node (node (node (lf 106501) (lf 113258758340686) (lf 106501) (lf 106501)) (node (lf 3020251147) (lf 1144034160576233562) (lf 3020251147) (lf 3020251147)) (node (lf 8781587041621250719886) (lf 999920073085534222) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507191877809)) (node (node (lf 9961593089371192508422) (lf 8043618180232095678508) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 1044959917650018318) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 1153049058291286042) (lf 66526426865737) (lf 66526426865737)) (lf 141304359002353)) (node (node (lf 14563877013) (lf 8855473082258443518004) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 1022421580024102948) (lf 16980091061) (lf 16980091061)) (node (lf 141302345490649) (lf 1153040263674527792) (lf 141302345490649) (lf 141302345490649)) (lf 3244337)) (node (node (lf 855771900466610318) (lf 1080976068808933452) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14027399365) (lf 140752723689542) (lf 14027399365) (lf 14027399365)) (lf 1080992018976014504) (lf 3473789))) (node (node (node (lf 1630343) (lf 138547525812308) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1080989262948466788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132505178595533) (lf 7010555462912068419604) (lf 132505178595533) (lf 132505178595533)) (lf 2023603)) (node (node (lf 5436219409) (lf 1135001672419541036) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 140754333892628) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066907) (lf 7305793446681575456800) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 12550627475) (lf 8265069188806141919290) (lf 12550627475) (lf 12550627475)) (node (lf 175926021652528) (lf 1044959919260631078) (lf 175926021652528) (lf 175926021652528)) (node (lf 9445746397715736690848) (lf 1153029269094957112) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260741)) (node (node (lf 2617548835) (lf 9298167932724164952142) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 1044959923018727518) (lf 13893198019) (lf 13893198019)) (lf 1958059) (lf 981879285827190828))) (node (node (node (lf 1384593) (lf 123154362990688) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 1022398488668962828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794259) (lf 6789122477532624715798) (lf 1794259) (lf 1794259)) (lf 827445)) (node (node (lf 14161191059) (lf 837768494790950964) (lf 14161191059) (lf 14161191059)) (node (lf 466997) (lf 1022407285701640218) (lf 466997) (lf 466997)) (node (lf 1826911) (lf 972880884611612708) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 14832378005) (lf 9371927876426256826426) (lf 14832378005) (lf 14832378005)) (node (lf 125907840311491) (lf 1022431476971077688) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 127558114312296) (lf 128108608413863) (lf 128108608413863)) (lf 3178841)) (node (node (lf 8412490009117514285188) (lf 119854821228628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082829) (lf 7674638245168773726220) (lf 114912724082829) (lf 114912724082829)) (lf 16175177901) (lf 98964972961844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158239719431) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1144046255204073556) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 8191147080333092323342) (lf 52232104501263) (lf 52232104501263)) (lf 1958119)) (node (node (lf 7453250302387237781643) (lf 1144052852273938439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288703017) (lf 1022405085873045518) (lf 3288703017) (lf 3288703017)) (node (lf 14966907031) (lf 1153049058022850582) (lf 14966907031) (lf 14966907031)) (lf 2089087)) (node (node (lf 5972893719) (lf 1135006070466052148) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 1022425977802244128) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 891816092124102704) (lf 2089183) (lf 2089183)) (lf 3195173)) (node (node (lf 14966595727) (lf 112158239785036) (lf 14966595727) (lf 14966595727)) (node (lf 5973286983) (lf 1022425980218163268) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 1153043563685855302) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375473))) (node (node (node (lf 1155205) (lf 119855827861588) (lf 1155205) (lf 1155205)) (node (lf 1417387) (lf 1026943868396666976) (lf 1417387) (lf 1417387)) (node (lf 1712209) (lf 5903633724897170210836) (lf 1712209) (lf 1712209)) (lf 141303419314385)) (node (node (lf 13892706443) (lf 7600977387255553949740) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 1022405086275698708) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 1153012774809681952) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1157564759124345056)) (node (node (lf 1269787) (lf 9372026952319524274228) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 1022435873675477028) (lf 516155) (lf 516155)) (node (lf 141302345474265) (lf 1153049059767681072) (lf 141302345474265) (lf 141302345474265)) (lf 3391803)) (node (node (lf 999903581619536014) (lf 9372081008709192351820) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 15638077641) (lf 1044959922079203408) (lf 15638077641) (lf 15638077641)) (lf 909387) (lf 3383707))) (node (node (node (lf 598033) (lf 1026940570734198874) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 1144039658134372452) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573265) (lf 1153022669609173012) (lf 123709085573265) (lf 123709085573265)) (lf 1859795)) (node (node (lf 11879456909) (lf 1008900882584829996) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571348) (lf 1022408384944848918) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224362949183415074970) (lf 1153030366995988512) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326217)) (node (node (lf 10805797013) (lf 9371873833230728282170) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 1022421580829409328) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1153043562746331192) (lf 1859779) (lf 1859779)) (lf 3260743)) (node (node (lf 12013838499) (lf 1026933972792016974) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 5903597691702104670220) (lf 14698504331) (lf 14698504331)) (lf 1663147) (lf 1135001673158066220))) (node (node (node (lf 1646761) (lf 1144037459715145824) (lf 1646761) (lf 1646761)) (node (lf 12819243175) (lf 1022407284762116108) (lf 12819243175) (lf 12819243175)) (node (lf 14698569875) (lf 1153012774138593302) (lf 14698569875) (lf 14698569875)) (lf 66527500640313)) (node (node (lf 7748434236364146507923) (lf 918833285667848244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 991289) (lf 124807187480602) (lf 991289) (lf 991289)) (node (lf 69825364451407) (lf 1153030367264423972) (lf 69825364451407) (lf 69825364451407)) (lf 3326229)) (node (node (lf 12684796045) (lf 8855464078357723643962) (lf 12684796045) (lf 12684796045)) (node (lf 1026932878448541828) (lf 140752723574840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 990900782423916606) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681)) (node (node (lf 1368103) (lf 1035951066443415636) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 140750105968652) (lf 114912724033677) (lf 114912724033677)) (lf 16980484301) (lf 918836587625283642)))) (node (node (node (node (lf 1204359) (lf 113255335444487) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 1008926171352268890) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 140750105985038) (lf 114912858300559) (lf 114912858300559)) (lf 1974385)) (node (node (lf 81000834017446539126980612) (lf 810742496564248620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 1022418280012775438) (lf 7583703057) (lf 7583703057)) (node (lf 999917878626533526) (lf 140750106083354) (lf 999917878626533526) (lf 999917878626533526)) (lf 1720444884026638398)) (node (node (lf 3825475609) (lf 9298140896832749518900) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 1022439171941974048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 1153025970023153712) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 14966546583) (lf 1008918474770874444) (lf 14966546583) (lf 14966546583)) (node (lf 7047028805) (lf 1022439174357893188) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 140752254009424) (lf 128108608659625) (lf 128108608659625)) (lf 3252619))) (node (node (node (lf 1105927) (lf 131950321729620) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 9371981940512506298464) (lf 1400995) (lf 1400995)) (node (lf 53331750395977) (lf 6789122476433113088020) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464107210014928)) (node (node (lf 2214731791) (lf 9298077842039919706156) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 1022418280415428628) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 7010591498306157215776) (lf 1794139) (lf 1794139)) (lf 141304291786976)) (node (node (lf 1270064576834265106) (lf 7600977394952135344186) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564859) (lf 1022413883576811558) (lf 1564859) (lf 1564859)) (node (lf 141302345474209) (lf 120958897029176) (lf 141302345474209) (lf 141302345474209)) (lf 3522875)) (node (node (lf 6509830161) (lf 1035941170838667342) (lf 6509830161) (lf 6509830161)) (node (lf 5302231115) (lf 1022439175700070488) (lf 5302231115) (lf 5302231115)) (lf 1958125) (lf 3506559))) (node (node (node (lf 1187975) (lf 119855693889626) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1135033558257041510) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 1153025968144105492) (lf 132506252353737) (lf 132506252353737)) (lf 1024121)) (node (node (lf 14027202705) (lf 9371981911925203976236) (lf 14027202705) (lf 14027202705)) (node (lf 4228325415) (lf 1022424877619511318) (lf 4228325415) (lf 4228325415)) (node (lf 139103053766861) (lf 1153043561135718432) (lf 139103053766861) (lf 139103053766861)) (lf 3260685)) (node (node (lf 10403094669) (lf 1035930175722389562) (lf 10403094669) (lf 10403094669)) (node (lf 8338874188302428700867) (lf 124809335144496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 140750643232836) (lf 128108474179749) (lf 128108474179749)) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 9372026966613175435342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 7231790286609372577804) (lf 44535388872717) (lf 44535388872717)) (lf 7584194637) (lf 837768495797583924))) (node (node (node (lf 1812045835) (lf 125352379449351) (lf 1812045835) (lf 1812045835)) (node (lf 16040468623) (lf 124807187365900) (lf 16040468623) (lf 16040468623)) (node (lf 14564352199) (lf 8560117995003019984918) (lf 14564352199) (lf 14564352199)) (lf 2056411)) (node (node (lf 83418980840614172431630340) (lf 9298077846437966217268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 1022435873004388378) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321423) (lf 1153049058962374692) (lf 15101321423) (lf 15101321423)) (lf 3277079)) (node (node (lf 846764701211852940) (lf 9298239979323086733370) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12027628456416746422278) (lf 124808529936464) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273498697) (lf 1153043563148984382) (lf 57731273498697) (lf 57731273498697)) (lf 3490139)) (node (node (lf 1384489) (lf 1144037459110920276) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1153030365653811212) (lf 121509793800333) (lf 121509793800333)) (lf 1957999) (lf 102263641767994))))) (node (node (node (node (node (lf 155655) (lf 1135009369000722437) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 1144039658134208596) (lf 3288670245) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 1153049057351761932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927759)) (node (node (lf 10403029131) (lf 1135033558995271782) (lf 10403029131) (lf 10403029131)) (node (lf 855780697633505422) (lf 1022435872064864268) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 16577667271) (lf 1153025968278323222) (lf 16577667271) (lf 16577667271)) (lf 141304224522429)) (node (node (lf 1252013892092182534) (lf 9371873829932193398836) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101716906541208) (lf 1022407286104293408) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967070927) (lf 140750106181670) (lf 14967070927) (lf 14967070927)) (lf 3244315)) (node (node (lf 10805797007) (lf 8412643151291691417676) (lf 10805797007) (lf 10805797007)) (node (lf 15503794375) (lf 127558584074344) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 1153043563551637572) (lf 66527500755017) (lf 66527500755017)) (lf 3473761))) (node (node (node (lf 1597587) (lf 1080977169192976462) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1080983765390327898) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 990906276760911886) (lf 122609439662223) (lf 122609439662223)) (lf 13577312605488242360368)) (node (node (lf 7527046280383705464964) (lf 9371756731943835041836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 1022435872199081998) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1153040262198132762) (lf 1777753) (lf 1777753)) (lf 9445881521099733975230)) (node (node (lf 12416393367) (lf 8855464075059188760628) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 1022413883442593828) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212113) (lf 1153030368069730352) (lf 123710025212113) (lf 123710025212113)) (lf 3162411)) (node (node (lf 14966513807) (lf 8855473095452583051340) (lf 14966513807) (lf 14966513807)) (node (lf 14027399367) (lf 124809335324742) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 140752388325470) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375485))) (node (node (node (lf 1171591) (lf 138546787287045) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 1035953266674679908) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 990882087907393556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9445818463007429755056)) (node (node (lf 5435957261) (lf 1008900880974118956) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 124809334915092) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610379350227) (lf 140750106132512) (lf 122610379350227) (lf 122610379350227)) (lf 3547567)) (node (node (lf 1794203) (lf 9298077849736501100602) (lf 1794203) (lf 1794203)) (node (lf 4228325409) (lf 1022431475763118118) (lf 4228325409) (lf 4228325409)) (node (lf 8302034753247350751392) (lf 8191210153817619808312) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3547567)) (node (node (lf 15100813465) (lf 981897976518230094) (lf 15100813465) (lf 15100813465)) (node (lf 13758980291) (lf 127558584336488) (lf 13758980291) (lf 13758980291)) (lf 1958115) (lf 837764097751072812))) (node (node (node (lf 1384581) (lf 1144034161180262490) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 9372081028500401651824) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906966672) (lf 1153043560330412052) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1024085)) (node (node (lf 10134659219) (lf 9372080991117006307372) (lf 10134659219) (lf 10134659219)) (node (lf 170428463513622) (lf 1044959918186889238) (lf 170428463513622) (lf 170428463513622)) (node (lf 16980386013) (lf 990893084097576996) (lf 16980386013) (lf 16980386013)) (lf 3260687)) (node (node (lf 14832607387) (lf 8412697184591615311930) (lf 14832607387) (lf 14832607387)) (node (lf 97926681079912863791333380) (lf 1022421581366280248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 120960776110168) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244369)) (node (node (lf 125906229469349) (lf 1026940568519524436) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124497688531337228) (lf 1153009474932572172) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16175177957) (lf 981883683873701940)))) (node (node (node (node (lf 548875) (lf 112159246417996) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1144040757645852756) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1153009475066789902) (lf 44535523106831) (lf 44535523106831)) (lf 16175194319)) (node (node (lf 13624270987) (lf 139646903238776) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731336846) (lf 140754333827084) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14967005335) (lf 1153040261929697302) (lf 14967005335) (lf 14967005335)) (lf 1153060609606779068)) (node (node (lf 1677910037) (lf 1035926877187506228) (lf 1677910037) (lf 1677910037)) (node (lf 172627486793754) (lf 124807187529760) (lf 172627486793754) (lf 172627486793754)) (node (lf 17114587355) (lf 7969822198936891752496) (lf 17114587355) (lf 17114587355)) (lf 3277089)) (node (node (lf 12819112087) (lf 1008918473160163404) (lf 12819112087) (lf 12819112087)) (node (lf 1646665) (lf 1022425979815510078) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1153040265150922822) (lf 66527500738601) (lf 66527500738601)) (lf 3391851))) (node (node (node (lf 172037) (lf 1135020364117164039) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 9372081016405773746266) (lf 3959775267) (lf 3959775267)) (node (lf 8781650092566125297806) (lf 140752253468686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057856721)) (node (node (lf 1216014781417381894) (lf 837764096744439852) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1080961228892078224) (lf 140752723230734) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426865689) (lf 6789149504627947126816) (lf 66526426865689) (lf 66526426865689)) (lf 141304359002337)) (node (node (lf 12416458905) (lf 1035926878395613236) (lf 12416458905) (lf 12416458905)) (node (lf 16980091053) (lf 1022424878559035428) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 999920075367235632) (lf 141302345490641) (lf 141302345490641)) (lf 3309873)) (node (node (lf 999887088542466190) (lf 9298239989218691383372) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564270277) (lf 1022435876628267088) (lf 14564270277) (lf 14564270277)) (lf 909421) (lf 3506557))) (node (node (node (lf 139271) (lf 139646903238740) (lf 139271) (lf 139271)) (node (lf 11068532859376786292772) (lf 9298240002412830916708) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573321) (lf 1153018271562596372) (lf 123709085573321) (lf 123709085573321)) (lf 2056419)) (node (node (lf 9731956877) (lf 1144008871808499756) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 1022401787874983958) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 8560172043696106668064) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227913)) (node (node (lf 14698111123) (lf 8855364999165921312826) (lf 14698111123) (lf 14698111123)) (node (lf 175926021652512) (lf 140752723427366) (lf 175926021652512) (lf 175926021652512)) (node (lf 9445746396616225063072) (lf 1153030368606601272) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342661)) (node (node (lf 2885984291) (lf 9371954909019137376334) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 140752723886174) (lf 14698537163) (lf 14698537163)) (lf 1859787) (lf 1080958476085460999))) (node (node (node (lf 1646737) (lf 1135030259721961477) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 1022399588180606988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 1153009475603660822) (lf 1728707) (lf 1728707)) (lf 696373)) (node (node (lf 10403111059) (lf 9297996781644673400884) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 1022408385213284378) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034767) (lf 120958896865316) (lf 53332690034767) (lf 53332690034767)) (lf 3227925)) (node (node (lf 12684894349) (lf 8855446063959214129210) (lf 12684894349) (lf 12684894349)) (node (lf 918844288368394372) (lf 1022435875017654328) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 17181671612) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609)) (node (node (lf 8412526037914533249156) (lf 1135026961187029076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849541) (lf 1153018271025725452) (lf 121509793849541) (lf 121509793849541)) (lf 16980484325) (lf 1144013270325116980)))) (node (node (node (node (lf 1138821) (lf 112159246712908) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 138546787582036) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 1153018271159943182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718415)) (node (node (lf 1155085) (lf 1144052852877934716) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 1022407284896333838) (lf 3288702993) (lf 3288702993)) (node (lf 16577716375) (lf 1153009475872096282) (lf 16577716375) (lf 16577716375)) (lf 210015244632158)) (node (node (lf 2214797333) (lf 1144013269855010868) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 1022431475360464928) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587343) (lf 936852088397889584) (lf 17114587343) (lf 17114587343)) (lf 3227941)) (node (node (lf 14966841505) (lf 1135019264605585484) (lf 14966841505) (lf 14966841505)) (node (lf 7047028807) (lf 1022431477776384068) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 1153049061244076102) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408241))) (node (node (node (lf 1220741) (lf 123151745449991) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 9371972933313251541088) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412365) (lf 6789077440436839301140) (lf 53331750412365) (lf 53331750412365)) (lf 141303419314353)) (node (node (lf 1695887) (lf 918828887621337132) (lf 1695887) (lf 1695887)) (node (lf 12550824099) (lf 1022407285298987028) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 7674638256163890004000) (lf 15101272265) (lf 15101272265)) (lf 141304291885296)) (node (node (lf 50031738707979) (lf 1135006070466347060) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 124809335046180) (lf 8523341883) (lf 8523341883)) (node (lf 123709890961569) (lf 855787295641944120) (lf 123709890961569) (lf 123709890961569)) (lf 3440955)) (node (node (lf 999903581216882830) (lf 981897974504915022) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 15638143177) (lf 140752723771472) (lf 15638143177) (lf 15638143177)) (lf 909355) (lf 3408255))) (node (node (node (lf 335897) (lf 1026940570868416602) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 1080990362460094566) (lf 103915728511147) (lf 103915728511147)) (node (lf 132505178595473) (lf 120958896734228) (lf 132505178595473) (lf 132505178595473)) (lf 1859763)) (node (node (lf 14026940557) (lf 9298167914032467279916) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 1022413882503069718) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956382669815962) (lf 1153035864554209312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 10805797005) (lf 981886979388637242) (lf 10805797005) (lf 10805797005)) (node (lf 13356277955) (lf 1022424879364341808) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1153049060304551992) (lf 1859747) (lf 1859747)) (lf 3293511)) (node (node (lf 12013854883) (lf 9371981930616901648462) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 7674485122781442850828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9224444023323630321834) (lf 1144008872278605868))) (node (node (node (lf 7379454317793767374980) (lf 1035953267547095140) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879637135) (lf 1022408384273760268) (lf 11879637135) (lf 11879637135)) (node (lf 48933972254741) (lf 6789194535126662774806) (lf 48933972254741) (lf 48933972254741)) (lf 1693419987324829752)) (node (node (lf 1220629) (lf 8265060178308352278580) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 1022421579353014298) (lf 3825639465) (lf 3825639465)) (node (lf 15101321435) (lf 1153035864822644772) (lf 15101321435) (lf 15101321435)) (lf 3162391)) (node (node (lf 14832279693) (lf 9371972912422530613306) (lf 14832279693) (lf 14832279693)) (node (lf 1026932878649892996) (lf 124807321976894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 1153035866567475262) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 10847144904496058220550) (lf 1080987063388209236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960662733) (lf 990896381021896716) (lf 130306960662733) (lf 130306960662733)) (lf 16980484269) (lf 927843786880041018)))) (node (node (node (node (lf 1335431) (lf 113258758045774) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 9298167939321234718810) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945543) (lf 990896381156114446) (lf 122609573945543) (lf 122609573945543)) (lf 62129454063665)) (node (node (lf 9887797121270329483268) (lf 8043591158634331406380) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 124807187382286) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108007568621060246) (lf 1153025968546758682) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1720444884026638398)) (node (node (lf 5972959257) (lf 8412724202890844700724) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 1044959918857977888) (lf 12685107381) (lf 12685107381)) (node (lf 53332689952801) (lf 7969876242132420296752) (lf 53332689952801) (lf 53332689952801)) (lf 3211559)) (node (node (lf 12819062927) (lf 9371954907919625748556) (lf 12819062927) (lf 12819062927)) (node (lf 5973352521) (lf 1044959921273897028) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 1153043564356943952) (lf 132506789388489) (lf 132506789388489)) (lf 3424633))) (node (node (node (lf 122887) (lf 131950455947348) (lf 122887) (lf 122887)) (node (lf 1532075) (lf 9298240000213807661152) (lf 1532075) (lf 1532075)) (node (lf 62127843418185) (lf 7969714097152671875092) (lf 62127843418185) (lf 62127843418185)) (lf 9445818464107210014896)) (node (node (lf 3288473615) (lf 8265069181109560524844) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 124807187431444) (lf 31339638464533) (lf 31339638464533)) (node (lf 190221820584010) (lf 7969822190140798730272) (lf 190221820584010) (lf 190221820584010)) (lf 141304157569248)) (node (node (lf 1270064576834265098) (lf 918836584202731578) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 17114325179) (lf 1022418281623388198) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 140750106329144) (lf 141302345441489) (lf 141302345441489)) (lf 3350935)) (node (node (lf 1297089471455625232) (lf 1080977167783460942) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107537483) (lf 1044959922616074328) (lf 6107537483) (lf 6107537483)) (lf 1941731) (lf 3539327))) (node (node (node (lf 1253511) (lf 119855828107354) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 1144040757646000230) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353681) (lf 1153030366190682132) (lf 132506252353681) (lf 132506252353681)) (lf 991333)) (node (node (lf 1204243) (lf 1080958476622889004) (lf 1204243) (lf 1204243)) (node (lf 4228325399) (lf 1022425977131155478) (lf 4228325399) (lf 4228325399)) (node (lf 14832853197) (lf 1153049058693939232) (lf 14832853197) (lf 14832853197)) (lf 3326221)) (node (node (lf 12684845205) (lf 1080966172667183162) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 1044959919931719728) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 120959568150598) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359055)) (node (node (lf 88255274378863047984037892) (lf 1135020364117508174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551661581) (lf 1153002877862707212) (lf 59928551661581) (lf 59928551661581)) (lf 7584194605) (lf 918833288956182580))) (node (node (node (lf 2885787659) (lf 1144039658604183652) (lf 2885787659) (lf 2885787659)) (node (lf 11476983951) (lf 1022421578413490188) (lf 11476983951) (lf 11476983951)) (node (lf 14564352151) (lf 1153022669743390742) (lf 14564352151) (lf 14564352151)) (lf 2056379)) (node (node (lf 10182981059645284720644) (lf 8265069185507607035956) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416614568) (lf 124809334964250) (lf 12416614568) (lf 12416614568)) (node (lf 17114603743) (lf 6789194543922755797030) (lf 17114603743) (lf 17114603743)) (lf 3293463)) (node (node (lf 990879889287708812) (lf 9372026955618059157562) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98531217785703672605851654) (lf 124809066807384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1153030369411907652) (lf 57731273498665) (lf 57731273498665)) (lf 3539291)) (node (node (lf 2751782949) (lf 1035953265466703956) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 1153035863212032012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211047) (lf 981886982408585274))))))
set_option maxRecDepth 524288 in
private def p26236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37426f9c67f1be5334e1098cd284cf035c13341fb809607ea1c6c04d07191a9e33d86a68d4b19ec35246a98cf61aa2351c67b0d451aae33d86aa83db00e40f644d38cfa134a18ec67f0639135e33e84d6899f19f426744d58cfa1352347c6790d1d0d762aa835c8aeb154c2ba40a7806a029a081c037020515862a885608acb15442b245738aa615ca2b8c5530ae115be2a9856e83d700e40f541f3807207ca0f7c03903dd07c601c81f086e300ec1b8436f80760dba1bac03b06e90dce01d837286ef00ec1bb43178cfe0c5a18cc67f06310c6e33f831a8ac715442b145678aa2159a349c6790d251a4633c86908d1b19e4346468b8cf21a2a75cc0391d713aa62f68ea89ce303341c98e709d9f34d469686751a253b3632d80f51d893b2e2e882450486196c764c46f08e200aa763ccc71aca14846b44ec58ba2173c04a8e149d87331c69f834b1a353b06026849c9d7f0ef421b8418943f35541a58cdc939b273427984f1139127364e684f5143d3af605a80949d77183c1e2842e9d73018400f81ee8e67183c22686428d931b24399472b8f361caa75bc0350076116c2044eb5878212fa759cabf16560afc5b24eb18c1e114c2184db19b620d3a757c70302713ab612b85d69d57183c22986428ec31e6c3b0447d88fa196a72bc22b1cad3aa601a8039054a08d41354ea783fe2d32744ce8900b53a96139827906393a8e02d8e89013d3a8630784530c793a7e30585709d3b14547204e9b9bbe1d0274cc5030a9902be01f80ae8ad718142b546cf8f3a1b3c02d4e978ed606fc39f87109ce3111c738805a9ce7016c73981dc9d2b049c03b4e93890212240da476d8eda1bde3d186f69d2304bc06c4e8f88ee1b46368805a9d1b06fc73ece7d0df53a2e3b786ed8f4a1bb2744ce790d991b660708106827b04f436c445f88be01da743c04700960a2a742c2e70f721cc63d087308ee31e743b84e838e121b863d186e09d0306fc73fc7711cfb1e743864e7b8eca39e63d286d881b3036403b4e7781b601da42bc6d90f4a1be242ac85710aa01da73ac05b03be39ce38a86cc8da31b4407d87930de139c6367879d0ecd39be02382908e2f1e7438b4e6d81a601da735cdb1069939a60998076862308ac1884db3828a1dfe1918db28e8f0ae415b8e1a8e7b1cf43a3877e9ccf0cec34d4e659c4a24dc2f789290cd6244a731c7470e79398628a89389cbf0ce434c4e5d8672382a72dc53f093939666ef87a69caf0cd41864e5581ba11ac3dac075055d1d7e3da875e9ca70ce434d4e518c0a1a5a719ce331c9f0c9c726c145047e19fc19e83189c971694724c221060d391e226842c9c8b17a435e4e43837e04e438487038f461c0a6fccdf900b511d633f85d50486091423a46c98d921ca23c8c6010d2d16ee3c885ba9c8318343514e3f8c220a2270ec6710d451ea633f8659056e0ae470e84d689a319fc268865906391b0e36187a89c7b10e43124e0d877e383271dc23f0bad38e605b842e9c6f17e4052826c9c6b19fc19f86190ce21aaa719ce25126d38c6304869c9b9f19fc6e747798f6e1b0c3bc84c09c5f19fc1a086aa9c5b19fc19e831c8eef19fc1a086190d55128e3bb86c90f2a189224ec4a30c961272715c3d1079a00aa714c6050d31389e2a98613071619cc2ba4e258cce244a711c219042615823bec5ed054a09a2362c6c50ef9388627a83c10c12383434b47ab8f561de270fc3d51c3b0f4c0154e1b87960f1c0154e198d2e119e23387789c2f0a643114e158aaa155c0154e1388da142c26b475d8f361d72708c7a90f561e5a707cdaf0f2938363db86c30ef212fa705c6010d31382614c86249bff19fc19e823f1bfd381e2a885ef0ac1381633f8dfe9bfb02dc11f833d05191ece6fe87b28f131e843c44301860216ea701c5bb0ef61e6c3c84e01814a09ba3adc4bf07c61ddc3da875a9bff051418e4dfd8f6a1e9a6fdc0e7020537e63c986d09bef0d5c1c64df58072084c0e881ee827f1bb409ec7a50e1503b609f800d027903ae07680eb0cb537ce15883169be311ec241865a9bdf00dc095807699a707440f64ccf842a084c1344ccd999a334c1c88cce999b0e5c1ce8ccc9bd708d46f54001801e000423b836484cf00d413383fb014d124e025821700ed1236249848d0cb537b631a846a9bd718541454de999be187c66b4de784be0aba38ac7a50e29006602580189bcb084c02581d103f500660fd801900ed1d463d187509bc719e42f7868c9bc30ed403b41518c3610ca0a7c14f02a200aa6efc7b50e651e0e3c1852288cf1b0c3db446188c201bc2334ddd886e0ef41f1447388e6135a6edc3890055375633e84df1ba9376619785f70cf2146435e868c9baf06c413c81ae9ba713840a386791ba537560a38dd38a16374623684d08abf15442af4dcf863217143494dcd8df61e743724dcb83b20a4c127473584560cdc39a830c9b93182434b4dc78456371619b830c8e8b19e42fa86928d8f1b1c3a247839b5e1e0a6e1c3bf097d37063418dbf8b660c326dec67d08da141c1e784ce9b7719f42368507079e135a6dcc30f0e6b1cd436187b70d3536de3db8db58f561cd26d9c23906311e3e2dd87b706031eac3c742ff860201c417f4db18e8236be3da87b29b5b178c341447589aa11ce2398475005516960358071055d168e2d180750b49) (q (ReplayFast.packedGroup 6 0x3660228c2509123f3c60781251856010c6088045184a01247e9856d18660e1c0c78c211fa23c0460d83450cea305c3e080d89fa7010c6088045184a2ac45578491031e075c61081fb1fa3085410b8c17068a306a248c4910932196a7e7c04318223f3c7e88f4118353f461a58347182e09d46104fcf842a085c7e6cc170696306a7e5c70b1f931bb407c4fc7842e07ea6fdc1231bf53f160e881ea9f87159c10f855e86db17c41b685668c5b18cc31685d68f53012402381b6848b11cc0a98245063911ce32c87a8848b1754121824508e53f06112812f060d191e1e484ce8c8b04a425d44cd8c8e16f432244c78cb2131c266847506393b7630b85171c5d1ea626b83d50f5136961c586730935361e6c38edd1b4913de27b8dd089b313dc26c45b78d3216dc1864fbf8532093a70bc5df1c2d3ef60e384b90a993eee3068e1c9f731acc7384fb78c020cdc7af47af9d6a1b143d786829f6b0bd419a8fb39cae3a6c1a64fb184560c327d7c64d05a53eae7d587ba9f5b07a42f982689f571dd43114f0d8be63c327d4ce0f0c4103ce15f81dc81e303cc078865a9f4f0f1430d8f8e8dd30df4204c72f0dd1100620485c308013e960658e9708893e8e15b824306353e862b481f69f3f032c38681be8e4b15a40fb83830e5e1c92787c4bb00e23c3c2d54f9d805a031c36047238b8a175420240018002026a380c5350a66190a218c72f0e0110ae21584308d9b1b34391829e8b1714846d24583840a010c01881cd0b0607dc36987130d82162c0ef4f9b86ca1cfc36f4f9980ea3cd27cbc0dd08d53e561fc846a9f271b6c04d4ef789be3bda7c8c5bd0b9610127c7c5f91e351bd639f86f49f1b31847c5c0e31ec939d63a0834e9b57187c6d545838062160c2bc8e749f130e5c3674f878bee1a4a7c2c3ed07f6175a7c1c61b085d3d460678f5083ab07540f74f8181f2003404c4f7f8ea61b940564f7d8aba0dca7bdc3f306dd3de607180fa9eef042c0154f758dda03ea7b9c00d01353dc607080fb0dd63dbe37b86d89edb1b4c38946f38e361bca7b3c07b1ecd3dae73c86e29e5f03e479781069ecf02b47b386e29ed3039409d81070df61c1a7b3ce7901353d9603e809902761c0c36b4f638e823d866d786989ebf16ec3dd86989e731a646dbcdb70619376e7648f390936042c6ed4f5d843607ba796ce2b1e593d6e16c8f59843a07b27abc1111e8e03947aac6e50df6041a7a9c55d06ed3d4604280a69e9f0f142728ee49e9b19ac336865f12253d2e0958f49859a0c1a7a3c0830159347e1cf83991a3d3d161cf8bb49e8704ac16c45978d9a1c9c2cb4f41824e0c1279fcf3b1e7b24e43378a189e77198433189169e733b2424f4f3781ea00aa79ac07306093cce0e681dc9e6309740f64f2f8dda1be2796c6130bad3cae11f8f169e53082c6fc4f278dba1bc2792c23f06390f961df83e49e4737e43b984b29e4317843414f1185da0b9a4a7c23f1e21250e4a7843712853c7e3098673071615ba78ec23504d93c6e11a85d69e330c7c1588eee9e2f0c7c6f94f159c56175a789cecb06353ba622583c50c263ba2788c31d02ce0c5a787c6730ae93c360f485608ae319cc2b84f0b8cba199c5084f098d9e1b92783c07500e212ea782c66711953c0e2bb85609e0304bc1824eff80d611aa77ec6710d553a8e1918ea29df71bb43654ef983d217cc2b34ef787923b9277ac5f71de70cbc3494ef18562196a777c23f06353bb63de869a9dd713a43494dcf864e373a26cc3c909b13ba61c584289dcf0d6c1b74ee58bf202942024ee38ea61d9a260c6c509813b8630a856e9dbf07540f54e7189c639c266accd719aa103c6074edd88ee319a76dc3651db31cfc02d4ed78bde1a2a76ac23f05213b4e2f7855e9da304cc25d4ea5844a169a751c23906353a7611f8316943f287c6994e9189ca153a738c5f50d15380630c8e1c8d5318643544de78c2e38726e4c4e90bea1a423d2c5f509d21a2a26cc4d9099d07ce10d81f28f47088c2d347a1844616aa215c5cb08551e7e36284be8f3b0114738479b805a3a8a239c67d08e51e6627a8dc88f2719fc75246d980821b6233dc67b1d391e361108e908f1717e47004001873600023c0c0d51bcd03e601780f883bf00c40ef41e1806207820eec03103b90d9e019836686cb00cc1b2436980660da204ec02d013902660168098813700b404d409f805a027a083c041020d03f601780fc815700fc05540ad807e02b20fbc04303ed03fe01780fe86d700cc1b540fb805e03ea1bfc04506fd0e06022838086fb01141be4383808a0e0a3a6c7930e991c663c987188dbb1e4c36e46e78f261b9a3b4c7930ed11d563c987548e971e743a547218f3a1c8237dc79d0df51bbe3ce86ee8ea71e743a945bb8f3616ea3bac79b0f311d3e3d0879e8e7f1cfc3a7476b8e7e1e323acc73f0ee91d2639f876a8e5f1cfc3ac47278f021e2a391c7810e5d1c763c087228e371e0438d40158f4a0052382c7a50e911b563d2870484671e8c11946d38f461c72119c7270465016e36a805a8d9b1b4c02d46cb8d9a016a360c6cb00b5005636080149d3f154c74f4ebb889a3aea399c5eb0e653ade2f58eb68eff19fc3bf4db38cfe36ca720c67b1c81387633d8e1c9c4715447114dfb806e37ea6fbc04d1bed37f630d8dfc9c2719f47094dd18cfa) (ReplayFast.packedGroup 6 0x154c32a864909360a3e1d3838c850f0a3c2e68286a16f295485ac5ef0d2542ce4f9859913e942c609d87030dd541be1cc8355081a0df23a9d06f081a1d4a3b9cdf90ee612d2857c36f20fe0d6421450ad9cf2418a855c5e70ac142a636786e50155429e3729054a14b01ec05d809aa14701d425d50a18be2158284fc35520f542761d48076a0cb020c832509b805a032c08880411eeb3dd4360509987b2418a09ec13d0135425e38581be9edf3dbc360509587b2026a849cdf90e1e06fa848c61d08c1423e03e80c71d1241c2846c537211704c425d508980f6015473c86ed01360d8407d508781be3fea7bac6f7020d1dbe2188380896712cc7ba876e9f973f2c0df508587620dca3e0c1eb0f8207ba841c7510701420603d80aaa0ff0d5c1d2836ea0fb0fd42315071818e0f7404d506380fa026a3b2c6710a22418a3a9c7670eca1d4c73c907120f70e4c1be4e8d82223a340835079844a01da83bc07b017602b283ac133060941ce1aa837ca0e3003c04d4f89808a3e2200bc017003601da837c393081a11127c0ce791f0141b6035806f097541ae1d980db08c541a61ac8370a0cf01141aa8eda9bdb0ed429c8dec9ef308942d442c382060b0c32d408b822e3de2044c0890116175a7e2c41301593df61d88f7c8427084c7e25065881e02b2368c06d00ea029c011836e884b00bc368441d883a10942eb50638c2e1aaa830c61b08513d8619b8f609bcf14446f3505f86720bb473586989f0f0cac7c3505d84e609f42eb425381c60afc07c409d84960272126c24d0b66094a73fc1bf1cfe12c2745c0fb1d1612c282dc1ff039a078282cc225043a15827b8c10f1ee1415e0df813f01f5378606e8de09ef70eb47bd5055810602aa829c34716ed41461a48b52a09f2d4c1a58b64a09b023470a4f57817a3d5a825cafd0a422bea822c5d1208941262908b6ea08f02f4552504584de3d7413650438c3e2c5a820cab502362c623bec2791d890f7e1ef832f0efa2c3a818c58113fd3a3e1ee80c7013d1df62fb832f0d26174432b817102da09bc136821b1eba3c0416a43df8aa217dc197869309d215541ba84e709c2174481d868d0aa6091c747903f0efa09bc7ae83df02c20b3c0808b8715ea2de453e8b6500660e740619039023a084436d86cf008600f45a082771d8940b636d81bb0d9d0f7e0dc865702fa0b5409a83de946709e455043df8aa6154481f8b8714fa0a942a8855506ea2de41498553124e0f7c51989a1146227fc1ee84a916fa2dfc1d98f96946715442aa837516f2249c2c08a331346280425483dd16fe2df409984a3876612ea1efc9270aa2154c5238a23134a29342ff83bf098a0f741ef84a2a0171dd43bd49278aa6249c8058363135a26a62bc89a8924f16242bd89a706c628223bec5530aa217dc197868d1d1e40fc34984e90aaa0dd42e8903b0cae0594050817704ba0b643be902d16ca40c45c38b79124a156c59549258aa2154c49289290b02249a816c6550cae0884183805f024e03d470a477d865e3a3c12e85d10ef940a68148b9f07322ed2753d02d1d4e2ce281fc6370b453a3e2a885f7065e1a4c274855506ea139c2e8903b0cae154c136826902ca02840bb8e8f1fe2087c16a8f359e6a16a281ec11f022e2b12747ce8f2079333e66781faa07b408c2a98557170e2d4c5b28af5157e2de410780c9043a3f5c08b80e3073a0af407c86f11bf2010c0fd8b409d1f408c32b85510aae0bac08e82d503de3ae46fa807500e207f470a84bb01be2e1c5a98abf16f22d045bf80c9073a010c747503b807200d41375039818640de03e80989ebb15442ab8f5ca06b04b425d5033819a02fc5525009832a0a42497d009125d40c655f82bf165540be5be852116fd3d0e17f8f43060940b61058205164940ae0198031165d40a61d0839d172d39ce0e68e72a04f030c0658a849f031bb47c0502587fa0dd2811c02f00662b02810c6490caa126a80fc2cf1fad40765da8521177d406e021803f1531406630f86cc967b2cf45af820116992cf6107820516792c765de8b19163a146c58b4bbd977a2ebc28e8bb2977b148428f8bbca02f2b142908ac2a02b04cc809c3a90975404637e81069d4b18e4752500f80e601d4183500d9762187c5ae500b8aa2154c5088a0b940615e45054993932a264c2bd89908edb0454083876d096140262bc8932a00f030c03e8099027b04f40df50058aa2154c11285a900e60c1a7ebc5510aae3f5a801cb710cea2eea51cca331462162451c4a338af61604519500196da2da41ee8a7a95672bcc57682bf15653ffe210838c9ffb156c5894ffb8222041a7fcc6490caa154c2aa84a1093e107c1c64ff797a62f0433a8b7491f30bec47c4ff596363fce5d8852117753fc62a88557043e07ba7f7cba108ee2f027f6cb1308ee2c627f5c5510aaa0dca7f4cbc1176e14845904fe787e60eb41b84fe596722b2415f8b729fc70eb406b83f508d53f862a88553140e28542bc8a0e9fbf1edc6da830e9fbb2dcc1a58b5e9fb72c6c5b8834b16b93e5606b8f949fb3035c2314fd7843a07ba7eacb0d160e0afc55a4fd396422dd41a58b609fa30a9431f479d881e1e72720c6ad1c813f3e1da86391d370374234487d866a395c74d835081b3010406c8c0a8577075c15d47c18be6157a2b6c6750ab621f21c3c35706e5))) (q (ReplayFast.packedGroup 6 0x23fa8c8cf610e51134e1e7850d09a5462e2858dd0868311bc1a042c5858a196a267c4cf02ce135a353c6a723161aaa8c7c46d0a12135a8c6c0b7071605428c5c60d0d7d46268078d3ea30f1e9c6ef8e56a30b383434d477f828a0cf43bf473d8c161cf2722c68f1c8a1a4a8c1c1590369386670c8dc2a3030d8c48f517f8b323c7a39ec5990e7a157a8bec6b91add3bae2fa8eeaa2f7054c3a24eb589ea3ad28bcc5df1c1145de1e2844d1c59447e197911ea2eb119c75a51738e6e1ee42db51718dc202ba71dc6111c7545be6b48d5d08ee31628b6c3b11fd545ae0a080f49e9f18447a75169875e12ea8b3ccdb1aa60d2c6984ebb8a2638b2399c73304f23aea8b2c5150d4d458e33886a4a2833b5c1b94e2f8ce2145471750e3828e438a897c44d078a100a88fc2a52279416622683c51dc90dde1d683769e3741647a141e586420792789d0dd076e4502778c5f707be3c6a74ec3af06ed11be01d80390acd052e2a8814a8683447c89741e585620d0474e414b9de20ac42378f13225e052c0f28ec8a2c313bc75a515f8ce244d628a86198c3244d2807d00f1da112b625484ac89ef136c27b4dcb8c0e0f042dd45618bce19046e58560935715ec4d544af824e3922256c4ad095d390e071807d0186390a8aed07f0abd42de33390b6895f12bc84943e18b9e196a1b0c3a30ee50ad61b083e085670acc15a510189ca0ca4880444b8a06112a8adcf8f0cb5456608f900687c310fc1f04e7b874239ea8abc3a1212539ee0638e7b0135449e1d086ce8897112c8935109867a44228aac34d06a20e8410880cb023a424a8a9c04b009a15d28a8c3bf07c5453e05b842a9cf739ec22244438886030c31285b507c50f9e019802d07cd45360568e839d0606fa09ec07d018604f28a5c0e301f13f2e07181171f9504fe09f81bea26b0d0c35550b7a26a198485b86b314d142de89a8f3f226a453489a866122960cb433590b6a29b139c35b514ba26a1ada0f1c14103c513de0a384f6a29307142a3513f8c0644fa8a3c5f521d145160658e8ca28701cc8a0c0710b5944fe21c8620a27b08d471b4313862644b289dc6150ae144e67a8817ea26f139488051358a0a3bf630c83431df944961d7836e87e308d489285f9046a154477c81e907e144962a885f31df24494898513385323ed21edc3db0c4944be2b3912f0ac144c677c8f0d225f0ec41b74f25867a3caa1ebc0d5014d0d661ac83d69c7b180c71e4a5985ea0bb449b4a4f94c6293c2bd8a5894bb162452e433f867e3c92896c3bf098944ae2738ef4a25301ec04c8f6b20ed449e1e28e2ca24b0d642eb51238b7a172c1ff512184420c1288fc1e50055444671c911106dd44761ac836e9be70cf46f9511b80b61d24222511985ea0bb449c5117825a040a687c223055d32e66878345068e32e2525c5811495343e6878349197d445602480470369444e06e82ae89a313442ea84d29c47388c0fd51119c7201d41d881eb0ac1443e2ef82509c6b141471a510d8522442e06882aea213140c7e1c0b7036538e62b38fc303d538b630d8e388e8b08fc71644e389c61d12883c5ed0c85441619a833912c937ce11f8df2816302c4215510389fe3802880c0a5038a060a70fcdaf1bbe16da15ac659056a387c26b41e38bda139422d80a50f1610140f18e1aa1ff0f2405285f9080d43f601c8067006e019418282daa1f73d0c16950f9828a43de1588ea2a1eb197c3328a169f5717a434645d98c02176470585891f5543c62ec90f10d923ec2879c6010532417a69bc2ed066a34da878c1db04563efa7a7c2350bda175a26cc44b1e9d117e23684d888bb117422f50318b1240c2787c3b71e1d3cb62a98f2c9bb7144c6ed4f138cfe3c4a844c11721111d4e06387528967046c25950678722419a161c12b0585415e08b90568f5f13bc3d74725872e1c92765c67f1d951d6e1df875a846f0ca411b47a1874e1e82746c0e51d19426e072909a9cef012473b42538232094a832c0c120c90276062809c9f8b03047e250ef822a041a876c11701f543ae05d8f669f4308147d040f3841203ca7dec5011f79436e06a90daa1d30cb4775506b8a8241aa76ec6711db93cce0ff8f32a1cf17bc77950458b7e4112798c21b1e611b6608786d88cf719c433d478184421e0206cc03f01b10e1e1d28386a18b0ebc7f54df7874a37da669c03919a53ce619d8f388f1f1e3c7144f8f856a43121f8cf8f07e209aa872c6ad1bc53a2e08d8e8a9e3b0a9478e436d865e1a4211dc90b0cc627e20e1c1c3038201da11bc1e90f160db411d823700560ad408082d8a1c70f2426f84d2a1c30cac346473da0fe15ba261c4f509850c4e39e8312a1bf16bc2d98f38a1bb0edc25d4e69844239a2011c3710046029a86dc21b04ba0aba850c36f21420dca86cc041022a1b3a86bc55f03d94356102855b03bf07340ef50d38a2612721bec37d001e02b2868c5c3085d433e30d842c9ea70ec47a950cd82421b3a865c5ed0c814326019874b0d9e002c1b24de18b9a175421947a19f9e0e2c3d0409384463782048c0930122175a863c0db08d51e8631c87a0a18b0acc01550c3805207b27bdc3571ef5430621190bf81a6118a85ec5e1077e0f8273bc1251ced3bc633f8ef08d4b18641a186a4a1770acc15a8e2a8293052c0a48e149c23384431250b98aaa) (q (ReplayFast.packedGroup 6 0x116c74841e3814a116c89b84e50e46078a8e6c50308553aee1e28eba8c8f142c32351cb8c021a7278bc33d1e2d26f678f89bd23621cca381c1bd01f21bac37887031bf2001409d51c99d5e1baa8e3c5eb1c7528265008a110af62822505d0311415471634a90b6a38716042bc8a529b7b137c6de51c1881e323283cc3b520f1469e2f4868a9c3313c470c4979876610aa4aec9790cc225728cdc4f1230945fe278917d86724612739c1ff1ce545d61d7803b008e034473451659a5a313c23b8d20a2bb334466c84771881453e3308916a2770d246a440fd8236038c07e513381aa0aba85ed0b70d711d1e2f587450cae1d1c71d4fad87360e7c85e47878f0e148a79fc19305151cf6070842485cf19741734737846a0a941948fac85cf07a479f82f50e7a07a4330865f066a286c5038679065a451c6f18359216a266435988cf09c227f472b89f10e6e1cec6ef83bf0e621b143a082e7098a370c1a78105026a13b427781b9035e02dc4e24f8789ce1af239ec65d03d219847c38a1b03d23cfc2b5873c9f0f07a479f86b70d7a139c7c3873ca26315448d3512f8cae466a71dc67f1c7543d61978eeaa1d319c48b250e18bd644ba865c66b21e93eae3568faa8e7b19840f48a152266233a1f8c6730e790d6630882a507e1023e04783589f770ecc231436d8bee0db2797c4350809110e06484429c7b0cb471e4f1b89ce3b5a71ec4e70d1d11be2f7846e9bb702dc0a846b18c0610ec31044ff8d6213fa51fc10f13cd27de0a381ae89ff13fc7dd49e781c23cba4dfc5dd1c7926de26d8dbc907b0bfc6a941e98cc207a2399c673238108be11a82a5051507a6399833b03d21a642fe8e291cce382c11789b7137e20f42f486b309ce1a4241ec4ed141220fc41e80b70ce60e2c78f8575085610cc1da821903f211541e880770972376a4dfc9b7147e0cec0f48e291cce382c4df89e713ea45fc4f4c65f13e5279e27889e922fe197c4f349bf93d613c44fb49b78e6626dc273833b03d2382c34c86090e6626dc1178f1b137d26de51f81e91cce0cec34c8609136e13c44dc4a3f9ba61cce330865d03d2399c19d86990c1238a470590cb03d20cec70590e921c2399c276822f0d2a1ae44e68a3f1ab21ccc27550e18cba4384117869522f943a619d81e90d32182432e91ad138528fe51f84f1145143860f48e6706761a643048e291c16432e2768a0d1426270c229838b229d1d3e15290ca83d319843db8db51cae1d3c0f4822f21c2139c85a865f119143860f4822f1dd61edc6da8e570e9e1eac34a8e4509c2231446389bb116d3c6e2f486b30d211d3e0f485f70f6e1eac11786950e9e464c7c391a121d2139c35e865f0cc23c6c4f989911376279a78dcf0d0c6e46aa3a7c1e90bee1edc3d5822f0cc2198c775869311ea138427389091376242a0f4c65d03d119de1ab83708be70a9432041e986761ee439887b71b6a1d3c11782f51cae0b9c08290e10cc20bd4424884d119a197c50281e91e1a08dc77c85f30aee44c483f867706b6129c250864d1e363eba870c6610cc62452804c19720113f462f686111fa142ce307842c9f6b10ec3124f15888217743124ef1887626ba4fdc60f1e290ba6021804105d126f62898da4930f08ac2ef85ba922310ec220898691e71104479484b89e638c23c4c6791de11cb622985030a95161e34f84f522e915be7a883d707a210ba2b5c5f721c10dee30d89bc845f08bc33189110cba19841948914845f08bc32e89110cc22332117c22f0cba146448886610456371c79c8e630bfa181430487bf1cce13c44e189ef141a0e2c2b7429f87461b3a117c9110cc23ed432e89fb045e284c3008f3904560ca4466422f9222198432e884710960cec8b987890e62187430882f51c3e0b9c172874103ea0d341a782930402044406490b3119a0a7c36682350e5a0a2c39080b71386182479c822f03ee0dec2c3856aa1670cec17a8e1f0e820d3414991730e620b940fa89110cc21974308822b1b8e3ce473186090f7e270c34d845309da38b405b8efb8baa0a2a07ecefb01f93ed64888eab8cc2198c32e891492230cb448849bb89e2370a488ceab04563ce430089bb0cc61984196891093770cb44dd8eab8cc6470a4dec0b7051526ee331833b22e61d3c39886610456371c79c8e631bbe18143df87411cce0bd41a782e503ea26ec28e86770aee0cb489d49bb867645cc39886610cbe0bd417281f51f6a0a4c1158f390c1218142fe915d137642cc2f486b31d5526ee4de8599137545762f4863f0c821acc4f989f5137211348ae513ba276243a8e1c661065e22728e0c38b094946f611591bc8d3f182427a869ea37f08d414551bd8c023ce22b9c60b0ae546ee272845b0a953ba627e8ee8a373050408581b0a36f028c1e58404a36b179c1a04ef18c363bc28cfc60b233d45762f3859922b946ce1158f38a2bb45742b9473d8bd21cf22b7c6730a1611b4252849b0ade46c608490dca33f179c8cf51af876a118a8d6c1471b7546ae11a8faca353054c2858244a34f154c2d18bd2a34b0cb434951a389da1a6a8d0c32d0d19467e2cc863e9f8714347e1464789be191a8cec49f202a1292518c589146143fe26f90fea337154466982d29243248447b5199817e41528cbc1472315465605e81be9b730cdc6dc519389c23e1a490c9210872) (ReplayFast.packedGroup 6 0x290a4d5c5530aa2155427489ab215e0dd41b18b789f0f3e1c5958687166d3e1e1ef855111b63e1c53e868715113e1e1258f8716a548362a890bd2409482e53e8b7907ba2df2904d03f1711481e2a885551fd60dd42728a64a40b19945034fef9fde2b2a901ca731616092c58347d78fb21f5c0a4520183da0b2c1364af195e22bcc1a58aeaa3ff2bb4578824b14e13cde32a85d10cae16fc2ab855504d605d405081631e6d09be050826ea3fb18dc5ba51fb85f640028fcc3b723dd47de32b833102d60b5a8fac31d066147ce5ae8b3704962a228f8cb511652092c53d51e18412083459351a7967e15a45b5518d964a156c5a150e78b7e171c873517d82920c724d5c9ab136543462bb85bf0b8e434431f515b91ca15ec46e50e78c7e1544873514d875a3faa89bc55121a2439e85e8a06a1a3154c85e90af941e15ec50c509d82920c6a7fecffd160d41368178b0ea08717442df82a504d540362e785bf23e1275e15f8b348bff17fc30189d69fc32aec23b8b569f0f1a1c5ae4f838b7e05bc0b886929e5b01a403186490caa195c327816d02b63b326cdc5510aa6168c50acd9b14292d8659d8b6104962a32774cb3b16ea0afc5654e6d8c92195432b864f031e06247664e518aa2154c037806d0b4d391e85b8a1a9b2b154c6ca4e35a16e281a6e3cfdd163d366e2a98bd31b2b292c2c4857914bd292e2a88553149629526c8c61f16c124c632b82d70aa2154c5e98b3b16ea2b2c15f893094b7039c7624a57a09e2c3a526c5510aae096c521c21b03d929068068bc6946b2c7c8218b0a944f3e1c34948e183b6238250ac5510aa628542d18a34942b289c5208a15057a1544528855707be23840f881db16520bec0784a27926a290c5138a35065a285251ac55114a2154c51a8a5a942b1aec85b8a1494831544528855314b629045268a56985b2cdc2ad8b9a94cb173c2a885bf0aaa0eb4531c40506e929362a88a510aa6296c078857b149a0f7c1968e4a94af1544528855314b6290c2d180f10af6154452885d10b7e295c7eb89351672076c470826b02f62f1a52bc32d149b1adc8984a438aa229442a98a5b148303c42bd85a3170d28ee077904c946b03c42bd8bd2944f15442a985a2943b1aec85b8fe0942341b44fec3b308d127664ec831893f30ed48f74931927224ac2bd893093b319844fe445d8766117425d49cb876639b24dec661063126b666d8d9d0a3e369a4ceccdb1b4614846ce497b9a6235ec1a48cda92e316f486843b1876242ba499c4650a66469a402c8050cc21ff2491cd9b185a103c6c848df985210546c648d59b3e36542078c3090db185c1e2843290d739444ae48298c1e013402383c51c8d106e30785c3083618f2413c049009a129239bc829104e00aa399c1471c2516b603d914c8b370d246ac4505809a4272078c59b01e2374c51340f181e2166c8af8a6509e21414274917d13591416078915f0b36146428288df0d7a0db2282c50512f603c48af8a6509e2399c282897b22be29943db8db51b8d14162cd832722be03c428c8e4481e30c640788a650a0a1ccc70040f1863203c42cdcf0b14c503c643581350e6e25ec19b859b0f6e36d450880f11f62237c197913681e3166c3db87ab09ce1cdc4bd84f7144e26b41df886d13b203c452b878f11be439c2d6478f8c0a08ac2f2878e90db13d46e140f18a02139c39b8a1101e216b63358a4c8b37139c0e2873709ee289c714869b14ae13b427a89d90ce63ba4309838b1e3e15d410c80f10b5a12dc227854681e3184c339838b0aea3c7c33c85ef21ce166c8d280f104263b9c2b3486b8e6e25ec19b84f7144e21ac39d8e630d8a1efc714869b14ae13d44ec8ee9225a26b2435c337061d1cde39b8e3514c91cde19e8e4f1e4a24cc34a833905da1adc17f8d488e6742dc508468f878a3e0a26bc67d0b9e0f548ad43e18cfa0f8426b42bb8576287427082bb232e28722dbc32d0d1d0c6615d8a1d23c2374c52042bb863227e2078c5530ce60e2c30987330cb615d407882ba863347845208319065a47ca18cc5b722be290c27a89cb09da4784520867910da21ac18c8a3b0ce646341c58613137a170c2ea857508e207e47964319863225c48af8a43066e478452086050cde19ac4918a351bc61af434c87370f6e23546da8fb0816b0f4405a84328b6f27e48f08a410b6e1b146e1899d228e47ce3378922a3e3028c20351ef8aa615442d451ed8bc24542872c33b1c1516de2db91e1148116de8af85b70d7a0c644b890e5045623542fb91e9865e1a32872d15f14861cec18c8dc512e116de8f68a4123d227e419787bd0e760c644b8866b146a439452183370b6d47b68f48665146a1cdc3348922a3d347a446a51eb8bd246828f4c73b0632395c4b851e78d8a1ef473351df875e191215bc21f03d9090e15b824306390c660a2823f067a0c648ef832723cb457c35c51df828a1d14158892305da0bfc19e91df1a91478e16c82d5043a3c028f0c66713f1477e19c915f14853c0e3428f030c45130e1e084c2810f021c01551dd8c3a1af28edc039006e0b5a8ecc0431ce51c0e07187029e3b17b478e51d787fe05ec20151d58baa0ffa8e9c1e912d5252e279894aa3a307a44ac479983d2254a233d16108ce1e624dec51313791ece3d9869ca39f0ce4714895c9d231ccc8d88f1e8e47)))) (q (q (ReplayFast.packedGroup 6 0x23c23ebc55707be15440f888db1262174432b80e906660c7414b887f147a1f5a43fc55110fe0522498c2970aa225dc51e88b2862f03a419982970ba2195c2a88557062e25dc459893103e228f447849318b8e174432b912f05a6483c14448e196e60b745a648db866a03a23becabd06962aea2acc637146d03a62ac88db126203a450a8d9b054a293414b865706620b5c0af81750202476c2a88b9311c21df2498ca1501d215645268297166224c401b8148966303a4908806902912b6e2a98557042a07ea0a4c1490096171c2e8833d1cde052250aca15216e236c2a892051435285646d86b891c3220c332889681d3236c2ac82970b8e19542e886570aae155474380e90fde238456d8a1516620a2c0cf8193016606947e9802b01ea42f4080891696630a5c2a98de51256371c8fb818f1e6d285607485d10b8e3a1c32b82970fde052632b814891c3236c47047efa3b61fba470c57711c2285435b40e981d2236c15e88e1052e446435b8b73142b434487348e18b8e16fc31f8a1481d315dc56d833d11c1023601b85570aaa0234074802a95b7171c2e8828912562e42470c2bd11b6156419882ed0ba2171c74382970b7e2d9c5b98ff1125609ac1458035034a3cda46ed0bd1431236e2ac832d0ab20a5c88c8adb11b62d7c2df868b02e63f4a46dc3df0aa2236c2a988dd052e155c0f88b29166223842bc8a3716e52cc614b91fd07be0a5c8ad8b7295b715441ef82970aae07c488c8a5b16ce156451e8adb16622eb4149833d1f6625da5d6c2970b8e16fc31f8b5f8d0e2dc2598c551110621fc2ab83df03e20a5c2e386550ba2195c2aa892b166247c4145808502ea058c01581a501e92cc614b91fc95b715441ef82970aae07c459488e105322d4451b82971b2a2dca52dd14f127128de7288d0e9257154c2ab821903f5156614b8b6516ee15641ef82970b8e174432b911905a644bc9078f3f14ad1566598855915b60a5c5b28a370aa2066c0c781a514ae296c49586651275296e32b85510aae476c16982d51e62296a2accb31052e2d9432b85510aa6155c1708b4103f6379410c82d316562e1c2ac892a96630a5c1768b64946f01240258a3694c32b54573856915bd050e0a18e14947b0bb40ed8b28946f2b6c1708b40943b198450d4a0f8aa215548a383748ed71dac5d14297852e3e647f549ab93560e8c1d08bae93573d145df48818aa215547f3476b976a15a45a3470387b20dd2255c0631fd511365af8bd2852f26ac14b82cb1fad0a5e4d58595143a3cd45d682970266489c90c4297975a154422688810a0e3cd4753902b13560a5c50e861d140e42dc51b857d0e0612ac5dd8687217912ae23b84a909562b1c2cb81bd02e62ad2381c57d15822e64254811b1736165c0de8173162515f61ce83a3173111364d5857d1e962eb414b8507231a26ac2be8f4b089a2cc42b490150aa64834530457d852e141c8c689ab143a3cd42e385bf0aa6088431f857d166215a450790b705fe1ae452f832105ce25722cac2cd05fd15f62e385bf1e6a287411086410c7e01d414b8507231a26ac7a4844d059a37ec7fc45078aa6155c7e3444d9e6a28744d58bad1e92408c14b861d0aa6010c102844d141e3e1c85b8ac1173228f41d184a9023630b42ca876b02e6016c0de8ffc889b2eb480a844d241a391a226cbad0caa3cd450e89ab1e920a5c80a857d040a173c22690af097a133c616816702e63ff4283807300ea0e9c17e82bd0e0619945224703a07a408c8258703202d141e2a985550a0e0e32857c4eb185911362e785bf0aa615548eb83a7089a0e3280ac9ab0b7e1a1c8d282fe9e93489c80a4bad975a3d247f74b31972a156c5984bada15e0a5a4d5c297143a3cd42e385bf175a26ac9114f878ab62cd423b8ab69eb72a04543847714d926ae89b86570aa2155c17f86b907be3d6c14b91370d720bfc2df869302560b3c0bb912113563e1a89bc297143a48a43599136a4532eb414b8a1d1e6a171c2df92238c7e44840958fef215f15442a990af140d2eb650e8f350b8e16fc0999223175a489e09985c70b7e14fc912d1210c81488e0999219a1460c127a4c133143a3cd42e385bf175b448431f4b5f969e15a45d64297943a3cd42e385bf17a60a5c0998305224201d4320853f097505260a48744852f3d2479a8b871e6a085c5a6804304422d7c10e8b3903fa2e7c5df839b0066154490c9223159211dc50388cf03b60a5c12580fd1516058c580522382f22f1a90ccf35177e2f4c5cf85d10b7e088410e826b1e6a48640ba8ac8a4330f7c9114f499e6a48640958f49170d486679a9219177e2f4c5cf8ac9244711dc9068a1aa4333cd45e986570aa2155c1ef81ed24323d0a525c965144f0b9c50c4a1d8aae1544513821d03da0f7c79a8a1d0d6e2f4a50ec5570aa2289c10e81ed07be3f5c1658a1d1711289e9118a4b0b7e289c35b8a4aa447292c35b9221865a0bfa90fc22122253fb67f68ab49fc32f4c5d0855b167529467fe8b1e94973cd42a88bd317422cec2ad8a4b14a124d67f08b5a91c329444708934a13b174432b909c9d4b15442a983b51d493cd62a982250aa23cd290ec9990cc226ca90dc3b721ba01c48f752198d0e2f1a90bc3b7242148562e385bf0c7e190c7e99213844a27e2908c22323dd456e2a8855322b6236a907c5510aae) (q (ReplayFast.packedGroup 6 0x18c7bb8f2c95f305c40b78b8095bb173c2a885bf0aaa298a560c5510aaa0dd2550cbd31b222eda540c551070d28e66e686d88a6314c45db40ef9766103c5d44087809203bc0434a37882610545d14a159ed60262498c0c31d191fbe32486550092013425046dd81ca041a366c06100c647ba2bec5110d71156618c84278aa2154c51c428981ce38520eec6350b45001e0038b9a811b011c0464011825a128a003c007158205e45bc40098962198425a4007800e0a245b480f7041a08245ab8b31165d001e2be828916d204640038add01c2004454081dd01f228dc00441dd85122da42a88557057a0afc5978b7904ca07c2008c00715ba0384020857d172e0a245b4811901ee00bc2a88557018e002407c82bd057e2cbc5988ff103e22d5c5cf902900210026020828916d2046401786f11bf240a4170892b1685001e1448b6900121bc40038b2f04a6285457c40878aae155401a8086800f15f45cb84270d9a0a245b48119000e2a8400486f101ee195c0ee82bd05aa03e40718bad15f1077614480f716622d5c01f8b69023200bc2a885571fe207c45cf8011848e4062003c57d172e109c00486f10d9a01241448b69023200bc2a885570ab22d5c0038b2f007228ec57c80e301f20af46fa8ff103e22de45a18b9f048e09943698a811cf2169a003c0090de215645ab857d172e109c366804905122da408c802f057e094c07c8af9000e004451d86cb006a1c54540824b03b915661448b6901ee2cc4597825303322be2213c28916d203340608b571542156421340098afa28dc004442784ee2d0a004c57d172e1b341448b69023200bc2e385bf1bf20114021803f172a2d0c550800907520eac5cc8b9f04ee19d45ab86410c3e03c2004c02f0afa2e5c366828916d204646fc803f154201145ca8009000a1c6436e876901ee154c2aa838d0912102c2138b99173a146c2238b9b0fde03cc04c8b2f15022cc40b8817b14ad1fbe01f8aa100862d0c14c827716ad1b361cf839316be2e622bec28916d2046407b86570d9a2be4071857d057a0b5c07c8b310dd62d5c37087ef23322a823f7c28901ee195c2be82d716622d5c5b4834b068a2c4c0c98b8c8afb0a245b4893116261fbc4988b1305122da45d0857d15412e861a38279171915f64988b130d9a2be4071828916d204642be80f90dd61b845c9c0bd20a924c61448b691262156456d8b4292632e4c59786cd15f2038c1448b69023215f407c86f10dba2d5c4988a810496169a5c9c6cd15f2038c1448b69023215f407c86f10dba03dc2a88557166207c45ab82470b4e2a041328b788b4f01f406280988afb1b3457c828916d2169c08c80f7005e192432a86570c9e15442a985570aaa0afc5978b7900722cc40f78ff11d7207c46fa826516ae01d45cf824716862a040628043206e1b6c3678f890afa2e547ff8ecc8d9b2de4366828916d20d1c1a58b8d16ae09d42ac8b428b4f15442a981fd042208345cf8b570c720ed42d34289851228565d68b7891e3083c7c4487f80f602623b9c26b06611b360ac8b12851321fc4788b13051239e457c87731502038c36686ed0b8e173c07c80510236043c8318b9915ba12141ec906b091202dc219487f851239e457c8773150221fc50a8b5690ff031443f9036942b23c458982bd025e3922478caf90ee62a0436682891cf240e4123887f16ae088406e82af0c762e823b9c93115f2038c14486ed1626045c07c82bd05fd1b3601785071686010c51b877316ae08045c98b13022e2e5c4788a150d9e1b94366824710fe2de454085cf0b7e475c0b18f5115f24154550487f8aa2155c123824b1eb22cba3b9c77317262c4a3b9c77315423654540807b0512141c5a18a37008628545cb8e79005e045c43f8b2f214a07fc367870d0dca02b421b81be9b2b1dcc5508507168628dc0218a15005e15442ab8f31165e07fc5bc816315f2020c0b78b13022e42a246dc0e311b5343e2e785bf04be05ec1ff8f508ee7141c3b98b42975b059c5cd477384f22e34171877315b92e4e5bc8173173528de5cb80c7019628da50ac38f14290a26283828915ba1be436c4a158aa2154c50a428985121dcc5ab4a3381764202144c289171a171c2e88293034a0a2a50acf7920510a2619985c70ba21dcc14448f18aa2154c30e861f0b462e7a3b9c12722411b4e02182050d9515663b98559006e080c02185cf0ba215442ab82e105ba2b745c6804901ce38545c981a5033602545898aa115f23cc408e86d320aa40ac7844773974223c41708adc8da702f4519455997262c4c1758b3105c22b745608b2f057e073408c90230406010c50a82f5174223c43608e730da6091c0fb8559173e15a45ca8489092a2e645ce851d0ee523c62a88553071e15f44788b9e8afb15f41cb8b5f89122e52598c657149a0b547ae4a3d871e48448144a15947a2d5c5988b1316be2a8405d8a1497270b8416e8add031e2e325afc27905ba2e32598c347017a28cc5c64a3d8192031451bcb13142b2a04498c16f16f123c611186370b4d236e08b80f890ff483c12380988fdf0d2c5ab47d7817a032454d426f8ba216fc1374579a0a62d9218bc21913f10a5e2bd857901e103a60748317066a0a5a18bc0e90666174432b8e04852f15444bb82970cca261214bc3df11b60c5c19688db052e195c3eb87ef0292) (ReplayFast.packedGroup 6 0xc62006c00d1749275e04a8a63000e027444089ab0aa24074502901715ba2dbc0068387174900361088095018600b400380451f121b6c01686cb0dda15442ab85551fd60dd403a83d901361e6c006824701f207b44eb4add812a001c04e8881203a030c016864914c600ec32a852116da084455b8ac117463e2436d8b571fd62a940318a3b09412b065408006956f0254003809d1102030c8258add00fa00b42a885551f121b6c5884a05812a030c0168a63000e027444085510aaa0dd41c383d902c2412c03e809b0db628147c48ba50a422e8a502ca0504224122559c09b214a01f4553808d15f9283e53a901f14f52816108820b16da407c599428980920a2204ec0070aa215548428007229a02724f4c0c9018629e2213c11f02222b8a0b4c04500862d1204ec1690aa2027433286671405027604e8007156e3fac0398a0502d2432c21344b19582001a213c007156e3fac0398a050aa2294a0b4c095013a001c0b48feb00e62adc7f9842713d212c2502ca0f060d27a62df85c7244a16fc18391a50a9f471435b44b1884e1554003855106ea26ac04a85530cbe153c5009031177e2ed408f8f9f0ee212c22a7c5511f72197450244278aa226f44f441699fe606e42e385bf0a9e0c6431e842717a502760038ab7156602740b44ab780ea3faa559c5cf0aa2155c2aa81ed1dca0dd20b4c095124a298c4d58ff3000e05a45568a9d152e08440189093008a2a045514169812a05a4531c11f0f9f04745b7416982d2025449289ab1fe6001c2e785510b7e155455987cf02ba298a559ca3501291f3e01f8b0115e62bb41088031212505a604a892513563fcc00385cf0aa216fc2ab8ac1207a10147728feb00c601d40f68aa9007e28d45598aff02d216fc0038ac1236e00ec70a80df0b9e101404a892502c61f3c7e48abe95673acc0b18ab2946b3a0c82a49258196411a3e7c6cb1d4e15e413a904e82d300bc0188ab6813b025404e8169178e06e47f985510aa6249451a87cf14cb27d42bd89f2946b1f3c18c49259fe606e44de87cf834e151a255c3190cc2242a0b4c047000e00ec2df8ac1236e385432b85570aa23fac03a85cf1dca07b416b8a650caa03d40b18eb302d21c5c5e34169812a171c2df864104f215e204ec007012a3fcc0dc85c70b9e15442df8555011a0dd42028ee502ea24946fd809d0af209e432081ab0a8e156204ecb01176a45145734095800e027404a84ab1fd61f3c0b48a64925f1514496c63b0d7d249632b85510aae0b4c7f5807503d91f3e01d8feb16d229923b5c6870d7d12ae04e8007012a05b425547178aa6249449782970b1224b2255c0470076155c2aa8b5f016600aa04ac09d012a12ac003470382163852255c703095600ec32486550cae193c0a18a9f02de3b340858ec48e0745343b5409d812a001c2a88555152a42148a68b1f162a2c1c1058031008e00ec2a98557162e0e8438190c516321f3c5858b79019a027438b90d915a2039c70a808524063f1c5848f33057a37ea04ec08d15d61b6c58d85510aaa40941ba8a7307b201f404e47cf962e15442aa87cf018e2e3453947cf962a09dc5848703011a011c01d85570aaa1f3c53980850056039c51a47cf9612010c5758b1f162e0e84583820b006215442aa807d0f9e1b2c73c8b11a12a0dd23e7d0c51632048408a8b0d15a237ec1668b0e8e072c7c58b83a1156a2e5453980c70f9e1c0c08c811b161a45d458c4703962a2c1c13b8b0900862c7c1058031007615442aa86cb1cf22c44575870320c52c4613b8b09008e28ec51acad105c609e458847cf962e2e5453980c7156a2c7c1d08b15160e082c01880470076171c2e885bf146a1904901826b0f9e2dec51d8ad1021e15442aa87030f352dee3e78a73156a2bac81b86db0d9e046c5bd4b958aaa15445c6c37507fa2c6a5bdd0c516312de65868b1f0cea2dea58acb1f16f22c34108914d162e0e842a885570aaa431458c81210cea2dec798920f14e6091c1ba8387018e0f6458a80450f352dee2e385bf146a19040784b79963e453458b85510aae155410e8fd7203e07b415e82cb156a431458c811b16f240940178247074217442df8a7304da031c7c086d304ee2c225bcc5cf1dca2b025b4c5570aaa011c042802b0caa195c0c6818701e92d7e02386550cae050c0c680f4925f154c4978924946f192432a819506f3063425240ef8b8e15442df85530b4648443214095800e02541bc80071fd60eb42a9840b1bee28dc07785550aa2018c1ba80a9000e1dac01d86490caa195c327814303223b3407a80a31c292cbe19d80e896270ca40f643798aa6102c6fb8b15081e2cba04ac0070aa20de404a838716290256003914d0129050e0a08142812b001c540809502de2dea56ec551070e2e8a1bcc00716262cbc8a683790ed705a40b68adc86f345b48a68bb5072e0de42e380a90ba21dac5af8adb05212d7e05485c70ba20a323b5cac30b9e171c054842d16be09d43b58553104a00ec57c8e6c96bf00bc5da803f01522d64819820f218a2ebc08d86cf0db62d5e2a8855506ea2ec41ec83fd214a2a1239ec10f0e791e8e2a885530f452d0e1ca90cc965f453458b47a38c721e8a589c00716262c6c06085510aaa0dd41ec83fd1ece29ca589c007086a2be404ac0a915ba056c2e885cf012a00ec2ab85551fd6))) (q (q (ReplayFast.packedGroup 6 0x4de1d9813700aa031405d801501722a54585826f084611a431d8b2084df013c3248655094904de02a80bb018e005409b826f0c9219542a0852b152a0e1e02784a484df2c5c2a18bb6826f015406380150c921954250849f09fa1bfc2988b16811b0e9c7fc405595120054539817314f9014e3248655032a129200ac055000e030c05e826f002a409c535844904ee2a2c53b804f15060d542b4805314de023453880e5070210c47fd408d800e013c5418355011a29b43b786d880a7030c00a826f204e112454580bd14d609dc53b804f150615a409b80471476014a09bc0070aa2154c01c88770ab629d2029c0c3002a09bc05e8a6b04ee29dc81384491516013c54185690c92171c2e886570aa609e453f831d12ba069c3558b2e802b032c00a826f000e24941af8d0f16f900561378adb017a005402981371546001c1378449155a155c2a88f31152e156c54c8569070e08842ab85511e62195c557863b0f023d0a1c3caa7155a15442a98a9d0cea291a029c0bd002a04dc551800704de112455685570aa23cc454b855b006a02e42a983b300a62a4c56d8a990ad221e473482ef85c22a72029c3b3000e02f400a813715460d541378449155a155c2a88f31152e156c01a8055017201240948e6900ee2a7410a8a990ad2014c3ab838080a70154029871b0e4e416c1778592826f09bc05e80150c9219541d386ff083e2aa409b849f0a663e5431d8aae826f02f41378015000e112455685570aa23cc454b855b0dfe107c5548aab09122a9c28e8aa7155a001c09b847702ee2a4209bc5510aa627cc2298a0b1401013e21086fe802b00540238035010a050470a4015808e00d40428e1504de09dc22485570aa23cc40278657070e02dc3c981370dfe12c406f80070b9e195432b8553159e03d45698ad515be29840bb81cd06aa3e844ae84d5002a1c7a37fc5530aaa0a3a258c085008e00d4381413784de021413c8387008e00d470a80df04ee11242ab85511e6201445738b4d16722e441448ac917a618ec09b80f90de21c6479988e1048e487a09bc5570aa23cc47f28781170d005600380330aa2154c0e6855b002a04dc5104449876a1e8a1c3c085008e00d470a86550cae041407a908704de09e40ba804704ee1bfc38e8b410aae1544798803500a602e417182e1165a2d9c0e682211d4a04ac0fb807717220e9c2b48b8e84df03243eb89e904de04140238035010a385432a8657070e2d540cf80f502ea2d4a1c3d051070e05d455d4387820a195432b80f722d509be56b8b5d02f641440d28b5483df07f41078211041612c45a841dd8aa2154c0ee409d8aa2155c0fe820703de2cda04ac0c301163c9c831406f81c6415a02bc3931bf100361cb8df8800f001c862800722da001c04e8881012a06e42a88557001a01bc0fe8057177e09bc1078fd703da2d6c16583df1e62112478e85190d7e3fa202bc007013a15442aa902500ad0dd62a88557167a3cc4753405780de0dd41028387001a001c04e8881012a1d645a3852100ad1d66283800c896317442a885bf0aae2c9c9008fd6889315442ab81ed149a3c74903855880af015c02981fd0aa2155c55c8a771d4e3f5c0f682bd048e3e0484b4375801a01bc1ba8fd705962e1a1c3c06f001a407c1bac5071d4d09be5df820b166901be0068007013a22044d58095007615442aa8759175e2efc06583870962409480f8feb06ea2a1c0b0806f00ea0f6457e909b20c62b8c36f82890e9205e413784490c3a187c1578b5a89631d645608ba5070e0254003809d11022ebc0658bbf207a2b140178f8915b90e1e0038551070e003417589d7141e1d645438095000e02744408baf019626ac55984b107b2298c57e902d20c5298e003809d110202540b3902e8eb302543ac81bd012a1d640068007013a22044d58ac11566298c08f85510aaa2a0401786cb1cf20dd4003809d110202542908bbd023e0f641fe8a85156e42940d08aa4950302543ac8521001a001c04e888113562b04559811f05d615442aa902506ea2b0c5078a8507b21d9e85686ca8eb3001c04e8881012a15442aa8a81013a001c44089ab001a2b043b38ab3012a047c1758a0f00b61d6457647678ece001a56ec70d15b92bb604a811f00112b760df8094941f00bc018802d141e29b2559c50702d12a06812902694c7001c2a88387012a001c04e8881176a032c80e811f13562eac02289d7151600b484949d7800e02743b3c5510aaa4092006c007013a15442aa8767001a275c8128a8a940b038c21249d7800e02743b3800d012a22042a8855506ea0ff45438a8514f619d429084e506311d9e2e885510b7e154c2ab81fd0ece083c108820b040a2d445948b3f03da2934667476783fa154c2ab8b73040607ec5a6400d93ae02545318007013a22044d5800d177e2ed45b98095018600b400385510aaa3fac1ba838700de01d41ec8bab008a2d0c3cd87671fba091c224861d055d0036003809d110200345b689d7012a030c0168a6313562a045b580451f121d9c2a885551fd60dd4037807507b21e6c2248247053218741578b50801b275c04a80c3005a298c003809d0aa215540068a05158a0dd41c383d9174a3e2436d8ab295872b0c0b08afa940b19d418c80070aa215542728374801b275c04a809714c6001c04e888113562a040068675240e) (ReplayFast.packedGroup 6 0x367a4b7c439117d250e2ad88c8928311bc4a1896e88df11bc4a0843b12792b0664c8ca50c3e32b255dcc2914662ffa55bc51f0a3a3662557c19902f92a9e0198031005a2fa254ec5331f752a6e2ad839d0b2d236628085489193232446c44d787a6135a464c66111912a667ef90e487b718041158299066e3d8451a8f5f0f2a0f6a54bc3390fd2437c3d38682952b01cc77f4a93843e089416b4a038bca382234cc3371fbe1a62494cf4d125219bc5014a91859607aa1adc35b06e52a1e01680c51bf12a162ee877507b616ea540c0c720c529be19c8db11ca50c6e18d8fa30cae0ae44704a6ba0e20f747cd4a63946e13c42604a6189e21a6a51dc0b7035d10861d38421217d28de2788eec946b08ac30082992322443a4dcc661137128866e69076942b02240534a0f876a11aa1aec3c706b928060168031006600bc6238bdb07fa31124fdc02d00620a6412649f3875a11924f4c3370d321edc6da86c31b81279e0168031006633cc86d8bfa93af3bec86749cb81d6445a1f2c02d006617841f245a781ca04e20a1c0c504023a242d34035806a050a144c035051126ee01a89ca935700d451d4149806a0522493c0351cd9249601a909c88bb00d422e44d7806a135a0e1c0350385141601a8504848b00d412241e3806a078a3a3c0350e8d238601a89fa911f00d48d4414b806a052a159c0350565222e01a8e76910300d485d4237806a08da43dc0351f1d21de01a8e68829f00d40a74093806a024a263c035098d11ce01a847290bb00d4765484f806a3b32424c0351d891e3601a878c88eb00d423a4841806a38aa41cc0351c3520ae01a8e14892700d4249402b806a00aa03bc03500ed0a3668b8d15081e304a0e3cbf5049633c200cc60f08a6140405a8e2d016e175414682911d620a9c15483850032071c08481b483a3074412e8f3121ae179c86d44438bba110a02bc04500ad204e0228b42900700c48ec47f38cc24742393c0450e4d02d628980b4801f043c00747ed872241ca120c3d104811fae2ef8fbe8fd30ce470f47df8066419a392c927000d0aee102872481f33f1428f8e82801f038407c400587ba432436d809b000a003c15d40578196015a3edc3dd09b91f5e08780e106fa40423e8ccc7068e34fa3e2c0350ba245f23e1c3cf219d1e8e33991528f2701340238781878a433a3b7c5bd0b8610b23b3c2af1d0d1d662f791a48eaf073402a40099d02002239ec03520f11c9e1cb84c48e3f00b43b3471d817a01ba373c0bd14690df6373875506f91c6e1aa839106d11c661cc8033019604743654703825a45a237fc0c301962ffa33bc035012618e42d245d9816e186c19e8ed4816b00d430d8673071615d46ed80b503f238ac764810b094916c632e866713d9164e32e86691c4913760619062868b13746658345198513761a5913a898b00c4794424184823af2237c44108722532211c73b1cc61b143d884c5065716c43414325806a012474a43078182103c05742bb80660f741cc8eda84df059c69841db8782380c8b0414d86720a647358e5c80d31804311406789e2479c4dd40658c02385a01dc0410e7900e63008e17006f383c72e4035806a197401a8667108100d601b86ff04de053401b86ff00ca198c2378423006a00e43f487c30fbe08d475485f904d60c943f5829300761f6a032c6ff006e108c87e8321065607a43e2403b866e176201bc6ff029a137401b806700ca164c15e830703b600e401d82fb19c500ee01c82fb0e0500de2c981db0846204c01b867700d2217401a803b04560cdc18690f109d21cec0788eb70d8a438415d91611055164e2c98813228e1fb2034c5f5006a00ec03445938e3243f42c98e4d0fb51c6621187190fbe0c840f487f28e33164c8a383270fb5164e0f4842289bb11bc43d8661107101a61e484dd080d00de4208065006e00e401d806919d6310c23b8ced19de0b6e27384ba829b1bfc38c846f029a198443d414d884600d401c871b05b61f4411a8ea901e205342fb826b06561804149905f0fd90b6e38d871906c6019c0328305007200ec16d85930fda076c67242db806e00e416d471b8cc21c6216dc32d05b51c6623788410cbe20e2381cce90d0e339a137c26f0fa11bfe424866111151bce6a683dd1aa119de19388028a6314c420346758bb61a0a2c9c2f505da1fb2298c3c508d1108e8af84228a13047462944b18a1213aa192c3250299108e4278661111d0e9603d80bb142a4202137c32f029b08d42fb903a826f012c02385d50b960a42046c0d3011903ce1d286768173053415c8744811b0e9c210846480ab03cc379825280a7001c1af8fee80a3107c37f404f809e0054028805302f62c3a029c0151635014657c804f809e01443248655011a1282028c04f00aa02ec0638015162e2a943248655032a127a027c5cf009e014402984811c59014e02880550176031c0278aa5002a2c5c2e385cf032a10a2028c04f00aa031c0628b5901762a9400a8b1700a201d483a8055018e03145ac80bb154a09dc5a38ae105c22db2028c2770aa615541c686490b8e19542e890090949013e02a80c5017604dc0288a9b009e014a028c055017604dc137804f076601345498051153a2b6c1708a9880a304c402880b9044237bc54889e705df0af417e426f95b609bc51b8a9305de2a62137c2211e01)) (q (ReplayFast.packedGroup 6 0x19e44e54cb798d206d40969169080131a600881b48c33144c2158489035d06d60da80b7196e06d42898187085605fc1d4908a836b32dc30c8187231606d46738c6921ba07040bf4ce7880205fc672c3af211506d665b86190369337e42b84dc996f32dc667c1310945186665b8619032a32ba5b4c10f16d1186665b861d199e064424586190d79333e667861d030e06dc668c5150d79333e65b8197195d3336773907f0949330606d8468996f061c0bf4c19835a12140d941b59dae187465b41879832061c0da819f12f530660b18c1892f3144c084848912f212ea65bcf1317c91fce18c87f313b130660ac81b519b6300c60c8d309443300c6328c2f1922288436c4b959a562bf45ca4cb59f9a0d2c1d28bf29967347463c82df1a2532c60cd8b6d868a2db20dac1b5034232be77e91dc93fb034c05b89fc836b05640da447d8856325423e46718ce21af264ac5cf0b8e10ba0dac1b50c3a0d0c35e41b5836a3252656c513085506d6241848b0369325630e91350d79000e0018ffa8beb36242fa8d2098fb303c8758be697532ea47d24c1985320d2c1d28c1898f734ac2068d2698ef367c6d58d32935330c48758c0491673b5c1d783c71d39162617388b2854716244d440699c16383c03442a185460a8403b4ba181b605bc5d04c2797de0d2c5f949a993522692232c3b308c92bee6138d8a91bf39e45cc48d595f6237c46a446581a61192626cc4d1a1531ce08b8111187131b608b811d18a910163848405066131a630e84611849309e20a8c2698a7337c3138cd6975b2e5c5d64c51817a030c5ec4c4d85c2322a160c2c10661312e1d28c28988f330c63782e1196917d630f8d80880b0c2475743c7880217d476b8405078e0dca61ecc3d1a69311632b8655109d30de61b81809887325463c861f191930f668185691a4d30de0bf80a5066130d617182e11a9130962758be4982730bc8758c02981b2fb458484dc97db2fbc603861f17fd2fa66278c690c3e31825f2cbe51b39272e19689ca97cb34c430f8da897c70ecc2354943928634aa5eecc41069631525edcde919752f5e30e86be8997132c2754bd587fe05dc5aa476b8a6a1daa599c21116650ffe2df85cf07fd2efe2df85cf080d03d632b865501e92ef643d82d497670ebc88e4bad96722adc3674ba987260e846924b1184c23ab24d0cccd161a2c4455a442d890210b210ac2d104d5075e10a81d68f3716fc2e8826c8b1316242c089a08b231e6c2c84b91857e200a5bcc5f9080917fe30085fe964f2c9c18c424984920e9259ac17f04be0602518ca3116f129768e18a5d1491281608b8a0484373d7410d825b1dbe196a3e0c02f006600b45ee41d58f82075459a492197222ea22c8c591186a044c61e48f38c3a248421d88f2973b2e74088811d18ee187c63e4b9181922e425d4cb91019a03145f24ba3805e00c40168bda97430ecc2984a5194a2480c4644b9f85ea0c622e2c5c523a92e76088811d18f503d607a882a956f010455b4a3186960d24628479b822e28c21b5c39d0ab60dac3cd4b358aae196a599cd4b0416339255bc045008631ca3a5c04b042a01da1b5c36b0db5162e55b858a86d71d2c1b54a479aa20d1c6bb450995c21422313c61d0c4e18a631483188b23046408b810f18d9163659a8b328b0b16442c68585148d21fe5ff887f18512e6e6038e8f1b11034602380d0973332645f787db1a41005e00b80a69687330c6688b43192e335c08c8b5a972f2e5c6d083971b192e5e1d083931b2d2e5660b90eb17dd2e465c880c301962fb25c8cbe3018e32da5c7c84102a12e365c68b8f018e03045ea4b8f97ca02ec6064b8d8186032c05e8bd696f32de46254b7b98d63234605906519152de61a38c4c946304740888c3692230d0c0da4727808e033c03b46298b0228c2313cb270b12244207fc0ff0e4e1bc22d7c6290b5e189a5b6cd1319760d1c68e48b9982e32ec627871d193114c6298846a916b063c252445588aa22e421d88b4928735441a58cd68bf717ec50a479b8496027a3a6c24b128504fe08b813f01fd0036022800c8e330a643cd43658dda1c62005c11701162814378800b0e9a0d925b5c0e50df63fea5b4c041005e3dba5b3c6f70db12d7e55883a5151d2d6e1cc908e96af1a8435c4b558b7e173c2014409881e419420487ec968f031c36086cf0dc21b6c83b843701350b26164865a968b09741eb4b43808a010c6584b3996722d0c10782011a092d0e59c8cff040a344259cc203042208346804b35840a08446574b339966080c6604a6b80f629aa38dcf85014d1bd637a871a965f08448934b2d8a0a0edc7704b2781e2110421d8988958b2b146554b158a3e2ffa588c11908492c266ce8c0307ba3612583cc0107ba360a57ecc17081e349a57dc8d5082610346124af397b2103c5fe4aed9812103c62f4005873200120e3c1c71a351b261158e570d921faa573c2f502991cf61d6846a825f04bc06d873c9377011c4dd4ae3842200bc08c8f8895c3046c08f8121187910b62e785c708592b7e06b83ad20f92b7608f8e7e95af14848ac46df8e5e1b7a569c0dd0c720ed42324acf81c23fea0ebc1d703f52b16652851f192d2b0e2df868a92df14846524455888225ba068c0d100ed0dde6ae83771ac9113e22a844f00ed16f62e185bd008e0134219458b8b16) (ReplayFast.packedGroup 6 0x21fc200870302fd16360db88df0c3a1aec0db8025135a21fc20091df036205143f943ef82f605e40b3802502e60d1430e81b704ee09f43eb90e90b1a12142408f0f0b2204342d28133048e098412d8323188e1fcc37f83ef20ba17d45dc46ff988e1bfc5d18b97156e0f643c44591972e2adc0bd817902ce05cc1ec861d097645a403a89e72216091c12d83290646403c62385910dfe1fcc3c4ca47087627f43c486d918ba0b7c62a47898df21bf473c87551bf229045cd909f166516360db83450fae43a4012817b02f2059c0b980470c3a46e40d88129091209f413b84bb21ba448403a910b06461fcc3c49169158a096c12389e70ace2c4441c81cb0b1a015628f8c671aaa015467d47d784f200921a2c1b7068a2f5c3eb88df82de339420047d7804a06dc1a282930fae3a4c60c816302be051446f84851241237e87489ad11be235419489cf11fe180482f47d7836e0d144a184010fae0ebc0d1903502fd250e012861d10ff029489985a521451f5e0db89ad1f22387419e87f2868b18741a285aba2be1aea1a2c1b702e605ec5c68167183205e41ec898f090a12044a1834518e61c2437586d7037e29043eb8247067a16ac198843b057a21fc5ef90eb181121fe51f914b18d51f5e43f809f072610ec5ef8be10fae2f624c7c1b702e6059c60c817b07b206bc24488d518fa26a4700833d0fe6147c58a90eb185125e613d82750ae9253623684ce924330bc6c98d9d081e288246fc8d5135a273c45f91bd129916365f38c410b1a2d0a3c4cd511aee0b7468641b78c3a00941d98e9b1f2e0f140db878909751f06138827b0bad1e263c485a4836f187401283b31d361f046098513016e460c0db47c18c3a00941d98e9b08163e5c1ec8bd70946169413c825f1f4e2a3c8758ab08ea7176c70886748d13012408581a510910c0e8eb84ea804b00940b983028c3f11044cf45ab98c22aec51c8c8c860700940b383028acf17042e9840286071d4c18144a5863219844c74303804a05ec181434598e61b8437b8b7b020e1b640728c3a86072b8c18183b7206a43742528133021a187465d8c4119862f9c63786d9041a01041a286fd07b22a1c54a843f12f1129618190dd02662b8c1db90350c3a12942898a110c3e159a252c61d06060edc86e80710b5619cc099810d1e262b8c81a89210c3e2a5466684a50716159e30e834512f2110421c89b9164d12963e080c9004a129423684eb0d120cb4197834512f2159c109843f08822adc46f49218c3a0c0c1db8ae3206a31e464c8bef189e24846578d2a8c3f0c0c86e8133076e2b8c81a861e95c746c41814ac186aa0e441c04a419946418c5fe4a319cfa2b3a4fecc3918fe32246388c7507322e42493c51f037d24864fe81ae8c3f0f641a2c3450c3e32ec5f380c51285187e30f8a4106962fcc4938c9a868b2b8c240834491bf06fc849870b0536237a1a2c92112f2250c1a281ab172a0a6465a4345868a28c45608c7895c7164449089791286287c28f81bf0e121c2c37b8e7915c62f746274ae38db231ac5408be0959b21048304ac197de32bc64c497997fe323466b8d2b188632924a1cc4117ce325c6348c6e8ed7334c1948df48c3f31e464a8bee8beb2a3c5828acd195e2ba2181c3030c3a28441d98025211a059c05b89788607187c012861d0ed605ec5d4804908fe122c242812902f212248b484bb00ea2fa463b816702e62b04196830317d22f6c08b8bed005a337c2fa83dd12852b060b98bdb022e059c56080e317da01f44908c77005a13ac25e84cf19be17d409d84d707ba1c1c1818da11aa22b8c6c6461f804a05ec5d68489004a1d4c242817918ee0f6401281730c3e2f6a5d6c02502f62ea63a9802517da059c0b98bac8ea7009430e876a8e33301c6cb8d8918661fb403d8f7e8c3f2e5c5f4811717da248438c861f1a5631ec28f8ba88e3336846cb851f0ea5187e107861f1b1a011438c4cdf92422fb4560813d09ba147c36d8d2b1b42363414d8f88996f1c2438586f71cf23dcc08349279886249a64acc99124f18740728ffb0df239e426e83d917c61184069840b124d310e0728ffb0df239e414c9038975b2f6c5608c951886044407281070df239e45d69038992b310c088893101ca32540834caf92621b6464ac44119bd31a636c885720c530960728ffa982704a425149279eae305a002c0c7000903e606580f88327064c49345ad822e16b2284c1170a11303608f86dc87b717741ed442d885a32520efc1ff03bd2a4610e8a908f8b195c3e249ab808e26aa0a5c31f029524ce738893281fb00bc07e471f81861c7a2d6c0c30b59267e4e78439133d2f961ec8c12975b0a64695447d885611f4217804d1101272e2e785c713963112012cbad004a04cc86e84bb07662f925d6c0250c3a1afc196900e973b2b3451f8ae8965b102c5104aa78906122c0d74a41869631fa012c02502de19c48b349798a2625e40d749cb891210ca338ccaf036b18746684187865e3d42012ccb7030e462c012867118d230940da88b3825a4372338cbd7004b06d40b58c690ce222cc76b8cb7036a04b4012867321ba2c241518da8804b31a433888b3030e06d41968ed706da445c01281f1154e37ec490812d20da12ec86e807507522b045ed8c0d173a1b6c5d68b2d03f519c60da812d21ba31a430e86711482))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca66fd8115000e0d7c587920b14fa04f457a4b0d967607fc5a74ad1961e047c5bf48039656200c5a0442795a247841038b28822b109c08a47cf961a1f3c58c4b9196aa2e36003803321252a8e022803f15452dee2a885571fe20ca415b4b55800e0e641cd8bae96a340f48204b4384f2311259ac00706be3fb2599cbc51762147c58d4b2d8d0e0c0a2f9c5c70b7e17ca586c121023e2c32568d1e116a1045658c811515a12b56021804115a9080610382011649275e30d89d6964f018c02e846a94cb0c643308a64962b3f845b088c895b3171c2df8b150c7d044e56c8b0d02262b4256cc111023a2b6258ad2130c852c462c488e493b30c6433089d9066e2562582c335130525e64bc896295f7179c71c437f87260dfc771844690ff21fc6534ae39a1230d46434ae187f23f62562c39107362e9238dc71b13692aee104821119f92ade0d48b6c85f7446417d858714852ac65cf911909e213cc17d8dbb14852a9e8988ee90e2d2a6e62888b517cd2a1e4bf88ee94f713cc27889c68faf1f5c6004a778c1e25c432149e1945a13bc4f04a718422082c6714a6f8cb2128252ec2ed05ea244a001c0410e121c3437b80030d9d293e5278afa94870bb45214a399472246a527c40d0826308a284c50915c232fc08c811d187d0d8610783609143229c45084f1113d292619c8e851cbd284e3308a12948f2fc41ee8d3894870bd44814a41875a33021d3c3a7218d250e0a98942921f19844874a398cc22422510c4371de12836023804d0a210bee17d82f5123522de6d68f21116d0bee17d8a0c943b197449c866914d128463308a2c941f07a44f64a0d85da246a4fec1e91175279e0f48988939717a4359868a877713d447c428b9f6e189404b83bb1e5d08f611e828a9373297452749a9945607a4517499f8cce263e32e896088470cdc211830e931b07a4511497f83d224da4bcc1e9142d1e663cc89de92df278433089c4929b199c332895a8e8f0a643a9414982920cf48e381370e8d250e0a480b9067a38ec12183d507a604dc01549418c220a9488348f9866e3f7c34e48f39cc61ec433a48df8fa235622e5c7e905da39d22e1c5c30b9618f2217c5c90ba610ba20dc41b216522d662880bb181d1f0631987c0911f001c1af8b5489ab131c26a45a18cae483c16c406b80e601ac234458b8b16168243fc96f192d1f5e5f3852117fd162e2c587d68b43162c66c459f8b42167c03b41d383a6290a42bc3ad22391a462f486909073037431c8a0e8faf337428d8cd68f6b038c858914a8b37166c68d478f8c761aea3b6c0e32162236a25ac3950969115e070876c88a3114422b8dee8f131bbc07d476587920f3c2304081810201fc2dd428b83f20a2a3abca0d0cd6292238dc94703d226c238cc60523651bfe1058a9a8da3336c6d1851d1b4d18a61cf8e97088d189e8ca91710e11034e0698fba8c3f0cf444746198a2a22d4355460d8ab244c22ffc00706be2cec5a78ee91fc2416a2fdc2e712d917d607882e712fd16ae15f824b1135164647c89a48b1b171c2df80ef0c7915d6003835f014a2efa2b2c0d70e35158e08880e509ba215c0834531876e0ecc32045118c1e10ca26bca2b23a628ba237c3b3218111b6003839d07222eaa1f7c3dd01290d1650e8a688657011c026842a862b0ae418a88e08647354c1a38d7a855b183471742a9877e1e3a153c2a7055201da155c2ab055a01da111d1e71d6906de19b84f114c2479c3db810b897e1b0c195405585da29ba012c055004a0f7c0db402580aa173c2df8025000e0d7c8eb85510aa6187408586bf2262379c3138bb6821715442a9861d0d762edc1119130804b1874012805502160f7c06a410b804a03741d980550c92195430e8e9b0216144441388771f2e001c1af8a4d0cae16fc19185311742058c0ba82d71dba30da191c02500aa18741d986490caa3a6c0858511104e1d94327816702f205ec13c89ca84fb29ec5388a6d14ea1d5c53b410b804a015413e861d07663e5c06e800706be16fc35d83df09d2444c298900d00c2058c0ba882b021603d213ec61d07663a6c7cb8449086a15442a982931bce1e94074860107de2f4a02ac055004a187419780d4848b42947b58a32836f009430e80d480ab015405b81b6844718a422082a2836f09140b1816702be06dc1118054848b01540db861902e605bc02a81b70c3205ac111ccad091218742d58b2c83972cd489c40d58b4a41b43da84ba80ab0d140db80250c3a0354023827904fa09dc059915f0d7601546ce8d7b03960cdc4a083230b4a428c88541cb8c3e267c21d898c80ab457c30e86bb004a05cc0b3817909d611b42858e13048a375c8dc85c307a62ecc2458129091200ac26b857503963c3c3f9912106622b14123825b0ac6314c02a8a4681ab0d140db80250c3a457c35d858d1b3a30bc06a82231806058c0b78c18844718741d28591048e25042d2831f1c9223cc1768d5281ab187435d8bcb04f60cf423785911806035486d825f226617ec11186d10ac916461d28a330dc639e485283db0c3d16368af861d0d760094149817302ce05ec2758b8d18322a9c236850b129a0cf44138dd70b86135c5d9812909120cc44bc88d504b60a842ff83b70ac61c6431383ef8ea629721a2c1b7004a18741a2827304fa09dc13c915f0d760fbc2c690090342) (q (ReplayFast.packedGroup 6 0x14c425d416982f629b407ecf0703a90336077921b0003027c0008a57019a000407e865707be2e540a7c2d905fd03f61ef83ee819b000452b80cd000203bc2e885bf01fa05945cd826d172a053c58740fd819a00040b480ef02fa171c2df86b90d7e19041fc84b0819b05a400080ef0cae07745aa80cd17363cd416a8ff11d66109c07e902f095505a62e385bf0ada149c04fc15b02e22b2a000c0ef0a6e212453f8051158a05ec0b98b0b16a2059c34380070066174432b855116ae0c7428784eb07b2027c380876b167205a402d86cb0e7e39e449a82cb163229cc0008ab485972b140038af119721df423b89a0813f2c2c5a8800706be17442a885bf05961dcc1358a51057a027c2838b3c8e03174432b85bf04d61c0253fc6870b8e16fc32086be926b29fc8318af6909314dc34380ef03ba200e2878b2c8e030b5c31fc5d10cae2d5c8fa450f8a1e1ae229bc5c70b7e14dc2b6c63f0ad914de0b985278aa6154490a85a281df149c07785391711149e0bc870101de14e422485370a66149c2df8ea121711c0607787010a721dde0bc8b888e0303bc29c853b242a14de29985390ad903be3bb888f0b8e03bc29a80070aa216fc2a98537242e18f45e98bb7151a1c941ee8ad08a6f1ddc2e380ef0a6a14dc2df870117123f4c2a9855115e91dde077853502f62e223a6c65705ae2a9a077c0ef0a7a05cc5c440b38aae155409580b31c9103be07781791006058428c85570aaa2ca4059c101005602cc42444cba03e295a077c4e5100603bc262800706be195c26582d516623acc5bf920b157e11dc47a44cb89ce200c077817d098a132c3a685290eee3c7432486550b4224d23bbc6490b8e195435b86ab0336127a3a6c5c70b7e18f42b6c00706be3fbc5049130899715442a985a31e3a0fba262c5d10b7e09b432b85510aae131416a81f10b5513162e885bf04da171c1f78641172a2c4a1f7c6570aa2155c15b827d85b24012077c4c5149a059c5a8880309ce146400386570aa2154c0778529207e2a2c16b827d054a0cc43e28275040615b41f784ca8adb001c2a88043169a2cfc592856d16910fbe00a8b51172109f6526865705ae154c2a8903f0c92171c35b86950d5609d413e82470eee0cc213ec20316a2001c13e83ef0e992a2e2a98551098a200c0b380ef207e29345a88b550a32001c2838ea705fe0af454584cb962e132c5394a8b802a2a2c0218ab91f962bba545c01517192a0e11086490caa195c3278f4104f2213a49ac4af093d03be52685c70cae16fc49a82d701de29e631e8aa681df293407783ab150524d65268b51162913160b3880309ce171c2df8aa10a522a2c59580cd16aa2dec21384c501fb195c16b8fd501f9131657880cd16aa001c1af877d098a24d45ac8a7907ba002a545caa1166a001c1af85c70aa216fc2ab8a911676190452886b70d2a0fbe85b800714122ed45648a8b07de2c02504c5510aa6282259dc5510aa63de41d59020966b171c2e886570b7e3a8c194826b1fe21dcc595c6410d6e1a542a885531b8e42dc504ca0b14112a862e385510b7e154c3218aa115eb168c54fc2cb14d9200e2728b550a3205ec0bb816515ea2a7c32b85510aae3cc416c8247014203d42578eb30af209d44014af589ca05ec0bb81650a322bd454fcf51153d2c7e5ca82d495eb17442df80a104d203d452b821d1e812a7e0038b0f16fe2afc57a8a9f08ee1c722c6c0730b1a169258ac507161b001c1af8fef16192ab658f8bb5179a03e45564b13911e001c1af85510aa6482c55e8b8715a30a8c4d1480395a22c3c00a8802941315442a98a08961b001c5db8a8d161a0012550c5c70aa216fc2a986430b462a847fb80f094fb091c1d245ab8cae0b54822888f000e0d7c5a98abf165629f490585ab16c92c0e44784ea959719243278aca95d717442a885bf04d647cc4644acb832a06446224abd800e2cac2ad8b868407080c1088205167d080e5b98203169929c60038b7d14fa1f6c57a4365800e0d7c2e785bf08062cc4559816509122bd45878abf16ca2cac5c38b7d14e21f8c1b245798af22c3a559c0a31217059407a48f7800e1544485918111ed0756003835f0c92195432785510aae2c4c0ea49a1800e0d7c0718a0513412a8e08b811d15792a0e3f18a75800e2c845db8b3b15962c0c5ba820906cb0d941294a6d8ba216fc135800706be154458a4a0d96422b2c5028b028fc72a8c13b816881fb2c6455a8aeb166a1f8c07e474d962e132e59a8004898b03345aa800706be2bc41a58abd16de400423b800a822b2b1408a804f17762cdc5e38ae5098a1bf4877436b86d62d4a125c2210c76444a0a1c00700662dfc57a8ad114fa2cac5a98b410736092c02181428597001c1af86490caa193c2a8821d059607521b5c0070aa229f4595874d170d053e0b28b53002a29b41b585cf0aae155427584cb029e2834031805d08c529b60b28b53002a29b41b5c3d906d529b62ab855509d62c9c0a7436b800e2dfc55f8a7d16562e1c23b836a81ff41445bb409f800e00cc5598ac50d9639e407f809f0e3e47fa07fc00706be29d47ad8a6d150603fc5454b0b802a2c2c0628a729737132c0b2888e965b001c1af85cf0b7e2cb25cbce3709d52e56003835f0b7e155c10e90d6819b005458b80cd16151dce2e885bf1fae1dca562cac5000d) (ReplayFast.packedGroup 6 0x64c35580e9170a13c451c4079813e014c07a80b302e603f45988b89125e01e207ecf990f1902ce07a809f00a6000407786490caa195c224888f02b60f84275409f813e17442df80f504da053c04f85d10b7e03d413680530cae15442ab82b705b202cc0ee8fc10b5502ce04f86570ba216fc07a826d0aae154415b82d90aa6168c029800101de192432a8ad902b60f8405940f582e2014a04fc17300a501e644783ee80a701e421380ef0002027c07f800706be19242e385cf0caa195c2a88a4d00a60b5c26780f50d0e1a8c5e780e91fc23ba448f84f1123103d62e780010caa133c04f8a4d0cae014c16b80f501de03fc19887c504ea03f40668b2c81fb001c0198b2117a62d3c2ff801515460e7438a86d280a703d404f8a4d01de000403c80ff02ce2a0c2838ea7244219242e386ab000e1ae40f68b2117a62d3c07e8015073a010c0298a0c81ff192432a921724220eac24d40f5813e293403c80ef01ea03fc06690430e9903fe07783df0b9e000432a84cf000e0d7c2df830281eb027c00080ef0c92195419484af233903565e78b210a3a2f0203cc09f000203bc32486550cae16fc0bd816507c2035408980790c760fe434684ea80f3027c2a885571e6205ec07a8eb301de000406a865702d20b64003835f147a03fc2748f5107ae12ac2bc807904ea080c80d8b0f000e00cc00a8aa30d821b840558aab0a3e2a9207fc0ef0002027c2a885571e6205ec0b4816501ea3acc32b86550c920f8416c84eb09560d9458e40f58cae1954000864902ca0f840bd809f01de03d41fc80ff09d503d60778001013e05ec0b280d50aa2155c79881690cae0b642a984af1c922acc07a810d02663d4403c8b1d14ca2ab2089c5510aae3cc40b4865705b2044c7598717170d044e2a885571e62195c16c8e4a81ab195c32a80010c9205941f080ef013e15442ab8f3102f617441ef878b09d5027e2e885bf01aa027c089826d029f07541b54113813e295c04f80d5000203bc32486550ba2195c0b283e1022609f40ea4113813e195c0a7409f82f6059c0778001013e1a1c32486b90d4e1a2432480010caa16fc2e380d501de027c34386bf0c82059c0bd864f070e311206ac0d504d6155c2a885d10b7e09b415b811284d7035400080ef0c9219542e886570aa2155c0b283e104d60adc13ec3df172d09ae06a811394ae195c13e40d5813e077400080ef0b9e19542678b2c813f2e2404f817b153e3f4a04fc0ef0002027c2e786550cae484c4fc8a93043e133c0bd80b38ba216fc13585c70c921a8c5e78ee916c2228204fc5c70b7e190c3068bcf176e147c590400181aa000405980ef019a1ddc04f40cd8c7624b41ef84e91ca9027e5c481130166000407786490caa195c327817b02ce03341ef84e9059611bc04f42cb9caa1874598844900a211b43f18ff70f9e001c019835f16422dd45e98fe1002a2aec2cb40cd82ce05ec08980011662195c16b82cb06621f14066800102262cc432b82d7000e0d7c5ba8fef14b90b2e089800116620a943a64113800202cc08982cb01ff16fc07f42cb81de0004059892d1712044e059800101de05e4910850701fa29342248051000e0d7c2a88553125a3f847f7844d13fd02ce05980d582e205b40ad8aca8167000405983df241e195c06a82cb05a6154c2a885bf0d1a40fc003835f147a12c40bb81611bf62c3c56d820315aa013c003803302261b2c73c8a708963000405983df241e035416585530aa216fc346903f09c213a407785790d4209d4213865705a615447598579066623dc2a98f51170e4134240842d1252243c17d91a685970354059800107be483c1654427806a05f2059c0b301aa03bc5c48b570af10fbe003835f0cae15441698abd241616445b240b381de000406a83ef02ee058405943ef8aa2155c1658f31173605f2165c2210cae3d0a0b4c5510aa6482206ac00101de001c1af85c70b9e16fc0bd91d702d20f7c343832d0b1a39241258fe921ba18f406a424b800e0d7c18c88f723f612920b4c00101de05a40bc8a4d02ce092c32b82d7059618fc15286be8597195c16b85c70b7e29e2125c5510aa6485c81f8fe9137a20dc53a416982ce05ec000817901de141c17f8329150605a440181ed8442171c2e885bf0c7a44320b4c507149a15442a99217207e2d4458640ff87be092c34640fd81ba0ecc43b40cd8c92193c2428b42813f121442740018002027c0bb817902da033452b83df01f90336000817902da295c09582250609027e000816d000203bc003835f0b8e173c2e885bf0aae027c0bb816104da0334008903517aa01d41db853109d6435c8c786b514d9033604f8a5701de000404f8177019a17442df826d01fb407c1b540cd8ba216fc0bb826d02c215442ab82b7019a0c5c0a140cd8b7e15442a985a30b8e190c5ab80ff161d02861128f4a813f05e4000c09f01420f7c00080ef0cae15442ab80cd1e0e07b416c900f14ad0336050800101de1a1c196900f1fa5028604f8001019a03f4242816903aa1e6c050890a83ab195c2a88557163e07c20b4c00101de07542df85c701fa19042988169019a1744134836b0afa2b820eac16901de1afa0b4c0cd171103f606680010aa2154c1db8f7914ad033600080ef019a03f406680ef000205a40ea817b02ce1c020eac00101de171c2df81330d7e))) (q (q (ReplayFast.packedGroup 6 0x24ca001c32903c50006000806300be016c25d80048003000c000809d00a6016c0028001002a000c09880070c92171c32a906d1e0e141422e8ba7176200d430c8aff0d7210247c18aa915960de200ad21b00022f1c2ac80030262001c1af84bb14120ecc1ff8bb10142110433080f0800b000c000800706be001457c8bbe800b000c002816b010d00160008005178e001c5dd839b00662b1c03c84770236027c0288a8907ba2ec4029863b16ba07bc00a80c500762b94057900310863c8a057c003024a087418240058002000c002809d82d62e02002c0011776001c2a885bf0aa62b1c23b811b00a22a2402981dd207e2ec45ae83dd000a264404e91a50cca265a043c0011701016e0e2800280a32be4001c00100062c6a027c55b10f1000e00186cd009a11b4024804f009600f4000800700662b945a58ba7178e044410283550ad2420c36040158002001c1af8c2d15d5000e0008b1b002a0144001800706be15442a9906d1e0e47e45e38a6500b601dc28283b3174e2ec4599804506aa12145728111015e0ffc04340af808a001c0008bc7073a00cc1af843707ba1fb454487510d82083c105837516ba074459b4087800e00045e38b1b002a0d7c2df85570142021c2f990d6810f001c1ce800100660d7c6168b3706ce082c76c405b8002154c2ab813302522dc457282e103f62d2a028c00706be000402d83d90006154c2a880b314ca3fd45e480870aae2c6c5dd8015023e14745e28051174e01140578477158e15d4806882b0512037c08081f1022902be000800714121f7c31d820f16b9016e00080030aa615440598a651fea021c00386490caa16fc58d8bbb0a3a2f1402880cd01aa0f7c02d8477158e02bc250405b800e000400185530aa229947fa8b1b177614745e28051174e0d54022811f002a2f241ce803306be282431d8b5d041e016c39f8369185a2e547ed40d58aa2001c06a866106c6199c52940d5800e000400185530aa202cc5328ff516362eec28e8bc500a22e9c1aa8045023e00545e4839d0066282431d8b5d041e016c397873f06d23c8c2bd8380819b000400185530aa229947fa8b1b177614745e28051174e011408f8015000e00cc3248655013e0a8c23b866109422b1c37f8dfb166e0b445c040b3810e00045e340878002021c0ee8bc8810f00047fa8b5500022c6c5dd811f002a0022001c0030fde000c32486550166209a001c00100062b0c4e580870a5e14fc00086490caa16fc03c849f015f46946fd40878006021c0008ac30a5a001c1af83ff0aa615444e585a30b7e1a4c5d88bc5178e02841ee8a89030e2aa421684130e4a15442a989d113aa16044e940878002000c4e585bf0d260004003835f07fe154c2a885a317622f1c03c80a107ba05d45444003810e000c29f80528143154c2a882a313460a5c4d340038002021c28c85530aaa2c6c5d8801501422f1c05980af075212241c68ae5081604440df8111000e0e6400a85510aa61c3c00187690b0a111a057c001178a173c5e3800717620e6428c85c70b7e2e9c2148355081a033430e8641088e0dfc3b185690dc22d2c13b80af155103360008bb1081a2f1c003835f07fe14642a88553137203341518a0b06c619744ea40cd800e0d542a880f106fe15ec4e940b3800214b45e440a1800215442a99217076e2d747bc834b16e1027e2a885531325021e029809f010e14bc22990b8810f000458d8bbb023e001c04f851906be171c2df83ff1762151c04380a10756190405980cd092a2b92066c0150002001c7468aff02ba2a241ee8cb7037d02ce0008007158e11dc01a80d48143154c2aa84fd0719021e0008b1b000e014c04f851906be171c2df80870166048c050864107720a9a050c0010aa2154c81f8b5d06962dc40508b808167000400a8ae51d1a00d457f4087800e00045d3835517620d7c1ff8bbb0736014c04f861d0a32171c2df8ac708ee033432080b301aa26ac0438aa914d62a2206ac001158e2c6c57f81cb0e3a2aa2066c0011776001c5638477174e01145d88b1b023e0e6c01985510aa640fc5ae80b3019a26ac04384c5155224ac5bd82010f3903360008ac7163600540c08aff16f628141038b36816700045dd800708ee0e6c22b8ae4813f014c00085530aa2168c5e3854f141101e62a985510b4600040038bbb178e2b1c23b8a0880a72f24000c00100a6017c03184bb0fde0002029c0010c92195441380010a4a1fba000c6490caa195c2a885bf0aa603bc000805300f205dc0bc816102da24941f080b307be1a34274920f207e2c3c06683df170a19245898e41013e147c5be409f81d2154c04f40b38002014c0b6807901de02cc008892d0892035407a822108a242e206ac0d50c1902ce0298177016503d67fb80d5063101e6029816d00a601e40bb80f480f301e41ef8053000203bc32485510b7e154c2d18e4101d222cc27484e102f2249434681dd163a027e18c866113b2256425289e5118e0aa44fa407980a605b404f805300f203d60bc84cb0ba216fc136836a813f01e405981dd013d02ce32b865500021924029816107c203bc581409f80f217442df805302f209b42ab8551056e154c2d1816101de171c32183170022050a03cc17700a7000407786490b8e16fc029809f00f20f7c907817109d213840b9868d0b4203f475980cd0496) (ReplayFast.packedGroup 6 0x66464c8387023e045c6968c4f038e1b6c39081f7091230f20e3cbef2072071c1c6c1791a610e1e0fe806d00ea01c42498225043a338468181cd00620d8c65d8d1d053e305c0cc8c99034e34cc0618d3500f20e1c38686db037e137428e851f07b234b469580b71f750e1e02186cf1f120e8c69384891a590a7e0618d03008634d403d80ab0dca1c840fb82e3187a31e42448d2d023e0a7a1c0c179189d048e259857b02450d8e68d81731a610b3e073848b08fe074203ccd3100f2071465d400d8422003203cc4e7070231e428c8079033232641678c4f022e038c1b1817b17de030c03e90071f9606fc12382bd08090d8e1c08c7900f206942cd42cf870231e403c81a503e305e42cd407983720e0463c8049182e07c464c838d00f20e1c695407982ee2fbc1c08c791bf605e404183630a4a34cc07c8413023a01e41678d1286c710d45f781b90a3234b4043811f15ae133409e8363038d0e3660b81f1193202f40dc84e50a32313c45c8117037e1c243708f47071a34ac2098afd1a6641fc2929164871b0e0463c8049070f14cc07641f1870231e40b381f08703071469883811a5614cc65d81110a320e1c6278acf0dee1c248ca8c17008e03b21c3c16102ee0a2464c43818702071465d80cb1a621464746816119310e060e28cbb0196044428c837f86ea313a1bed07f1a410de60ba859a859f0b3c0e34375946206fa1b5cb670e110da606580bd1a5626ec60b43658266149486e436387b20f747a98d2085070a0c6814361873e0e4c1afcd2d0902349a0f8c19b0b35008e1fa83ad223a2d8c06b83f5075a07740f885e7004508f66028be70a3a300202ac35f1ca61edc11e84bd1b6a395c45d87b90e620cdc34a851906c223ec1868f11061e0154118c23103763da21b0c32923261ae42858d70847b36d472b88bb06121a5428c899b036e26c44ca823d0cde23ec335856b134a144c35e8f0d1df2183c31a83b086bf13c4279899b235a262201fc0cb22ad00d603d803f018600b401a9092863730441708c0a862f03b42a4428f883e0a3a18ac0ed0a8d0c460248ec08607041478842fb937a08ee11d82fb1e4a256217dd15f06121fca162c3db05890b5e0bc82d68417177c14c872b0eea082a16cc5991d3e084c85542cb817a032c20c426b853209ac7278299117a3c94334889a858b18042ef822b146a0a6418887eb069a18941a882090742047438f420b8fd6076478141938182103c1be4141841633c2089c661145503b604384ff09ce044c1a2811309ce03b40a08f2512f1050608984e701da3aac50b40ed8226021c07682cb1e4a139c27282c50a06114c19c871b016e38b405a91cd0ba60f441e68881032628ec09a8141225a46d436287bd1c521d5a162cf2505890b2e0768113010e1874273851905fe0b2c29c82fb067a0ce47108a5905b10bee3378a8685b332f46a18d41023e032c31442cb89b6139c14b82c5067a0ce417f82fb1a910b16710879881db044c26d84e709ae051478c811309ce136c0438a2b05ea135c0a289a906720bfc07685290a720cf414d8d471a8206c44e48411020a2922076c2f5052e326c66189c901da18243838b6b1491044e0898114858728444f8411382260b0c32e86671c420a6c4e042c389b616c214dc1452211044e333865d152e258204ec47103f20272043d15f02260b0c04384db09ce135a043c4e7022603d4161811309ce139428c83450672180435b871b12f20adc1df85dd09da13d42a68799086a02dc06c8e0b0f761d743ba83e707c618943108a0300f2021c14d8c2b181e12b408f83608587044c26d84e7058628bc51481450efe3c6446990f312390b0e08984e70586299c0a28e212212276a161c1450226139c1a286010e8a3c6488486590c9a140424f81051c422924176890482270b1408984db0cce27aa089c2c509b6044c07f86010585044e26d81450596199c72e87b70d86044c6d690f711890b2e33389f0858b139c35b82c48593198452f42c585920b142fa8667152e257a162c2c90a320c240a280f11c9a3c640bc817b05fe142417a82c485930b2416586670c0227a44c742cb8cce292a164c519061205147268f19221205e40bd82ff0a120b1488c8e2114850b1662a8c9b17e6390c66142c38cce27a44ab42b79b861b143de91ca8547283c4ab429788a63a62144c93117dd08f6710823c84fb38844c4426d927e0b9c4ca426b93fa22a212aca5504970b9c4bb423d93ce24f210ac98d12cd000600087c0840b0004164420380020c52100c0010ac907ee00082c483e3000450a41ef800223820f6c0011c750246000809083c700047d341dd80023d3a044c00101110756000841c83a7000482e41d180020b0a0e5c0010c59064e000849081d700040754187800212320b4c0011be1053e00085d68287000432d412386aa0e0208ac65d0cce2862089c6690cce2422080ca9712d103fe2fd8a2c81fb18443a740f5942603c2077c65d0cce3c844ca40e9a17a292a06fca97239d03562f68235054a085478e40cd9c422542059c6010f6619d2057c95108722512050c41b0855027e26a84d0813b0cac56640058a7e0012043c097116901e605d9128802314cc008405b8c2a08f2029c3e910ad014612a81d2807738343c84035807e2d1a004c11f001100560178b5a800f19fc18d40058766)) (q (ReplayFast.packedGroup 6 0x834108862280b3022412040438c020cdc1628e16806300c460d805f00c20c1201ac6f501f500c602580490635008e3748f46801701e41b18cbb0062305c0058d2d02ba2fbc06180591a56008c64c81a11a6234cc28e803508420fcc690839b001100d60058d2d0062305c0118c99034234cc1b18cbb0a3a05745f780c3006a349a011c031182e0d8c65d815d17de010c36a800b1a5a008c63c80e500fa04e4498851d1a6606ac19a8d1c80b3002c696839f06c632ec290815d17de030c0044043804631e41b18cbb0df2016436c8c250086313a02cc36319762fbc061870b001634b40118c79022200c460b81bf0a3a34cc0d081ab193201b468e400b86c632ec0118c790062305c045800b1a56147c69981a10356326468e805917de01b603e83350b4e01b4383405986c632ec0188c170116002c695851f1a6606ac698817b0b35002e1b18031182e002c4dd812d0266344c5b68c4f0062305c0cf8c99004631e41b18cbb0db228fc37c82bd057e39e468d8ce100b2084c1708d028117008c63c8031182e002c0458d2b137604cc68982df1a3a0b84141408b86c632ec0118c790222032c1bf83631976032c0118c79022200c460b8079011634cc0d081ab0e0606fc3858e7906f22e62045c031182e0d8c65d808b1932067c07c408b825a0d8c65d802318f20a240118c790062305c1b18cbb0016033c3938505075e349c690906f08623092011c031182e0d8c0d28023189e34c40f88cba804700c460b81a71a660d8c65d807901ee022c06580c31a562fbc01181211a5a459428e823a82430d8c65d800b02520da2045c08b0062305c1b18cbb022e069c69981a5001606fc5b6851d0a3e049c69689bb1a55022e1b18cbb022e03dc0188c17034e34cc0cc8c990e161c3437687710116048469691650a3a198469884b51a4e41fc1ec83fd027a2fba090c031182e066464c836319761bb404581a71a66002c03c8129137634ac28f89bc806300c464c826f1a3503e60af859a81b303848764071858e050a036c36316d632ea02cc24704ca40e45f7403186c632ec5c9803106c632ec62781170dca1bbc8a5866f011500d61ca800880630e3468d401580960a1a005c015077200d46278031070634b4090800b193206240cd81a3033e32ec63c8d33182e147405e8374806b002c64c81611a6100560058c9902b2346a005c383002a0f6401882eb03fa34b4090803518f20d8c65d805917de002c698405986c632ec09e851d06bd002e1ec83f907fa05dc6958d2122ca313c0658d1f001500d600a83d9006234b41b18cbb00da39e426e8bef006a0bac03c82e11a060864767831900b20fe4698406d86c632ec37c8c0c80b301646954015806a00c417581fd00da01d403c8363197604740388bef002a34cc06c84211a56147c09e83dd06f9036665d80c300fa00b403c80d9182e03e46958463081641dc37286e31d861b3c69881791ef6313c69080e3211100560e380151a61071e0388bef06c632ec01a81fd00f210840d38d2b18f20d8484d401586c632ec0388bef005a00c408e803505d6036460b801507562adc63c4015982e036465d8ec302f2313c00a840b083e43ac2d6843d1a5500560fe806d00ea01e42318d2b002a0e846908d3501e616746fb407180620d8c65d83cd1a6100d610e8387193207dc693803105d607f4038806d00ea06e41eb8bef006a305c0e38d2b0726426c14f8c78838f01d4030806d00e207f40188d2703ee0e1c64c83d717de34c401a8c170186011403c846b038e34d410f859f19c20e041ca83911a5a3a746904381818600b408e81b905d637e476186f104a60e020e3c03103720bac0fe83971d862db40bc81a5038d00d6061802d023a00d41e88d2a806b0e4c01a43d1808a01e4231840b1e8e1b94367881307a10f360dc83cc87af34c40dc8031079b0bac0bd8ec2870f34c41c38d2702ca0f3410e43d1872234b48b48d20879b2fbc1e88d3303460f321e8cc79079a067c60b841520ee1b9437d8acf02c2313a1e6c1b9077300c41758b6c870f00c4175836319610d7e55b8d3280670114019839121250a7e0d28b6c83ef34c40fb821d86c632ea0fbc1f717de0f646938045006207f4038807500f20474061821d1a560fcc69083910fbe1c7c64c81610976459210ec0c3005a349c02283930e3e3e7464c86e1043a446c83b851f053e305a10ecd2715fa103414f41f79a4e00c417583f907fa34ac69083631976047406581f715fa103469981ab034e32ca0fbc045073200cc0fe86c10ea2427a018c03102bb34c40bd8d1a80b3147c2908d33090234b2021c15d1931008e03c8adf1fc6183c01140319a260d8c65d821d19c200c4036807500e2124c6818043044a34d45f781f700b20e1c69981a9034606ac63c8c99182e0eac1d1839706bd0eae06181fd00da01d403c86c121361c7c3708d2b07b241dc2058462870f344c1b18cbb17de030c10e8ce1006201b403a80710926340c02182251a6a07f41718d2d070701e478341c798f22da4627405999760164088811f022e31e46968c4f0352066c0d28d331932122460b8d27187a071c20a86df07050b8e08f83a30a3a424a14fc1a11a6507de68e806d00ea01c42498d0303ee0b8c63c41f783fa01b403a80710926089410e8ce11a060734018836319762fbc68e829f182e) (ReplayFast.packedGroup 6 0xabc05382c500160a6413587d509ce3b5c1b88b0884ff005c01e8283003a0174010806100c6139413f82db055e002c14c829f22821f5216dc01709ca09fc1ec804700620db426c80a505af20c416ac24505510a26162836d112d09fe1418681051209fa162c05d00c20abc3ec829900150ab602e804d008e0184157800b05321e043e442a9809a011c5798bfe853f017403084010b8a448c05287668513117c0268017008e00c428c83d909ca0a7c3c98821002e0a2214fcd9d1b2638841c980c1088a1d8c3708306851713e4195401d9112013400e801b003e0084023804f0e6e2354710850b10b50a2602680470a02235209bc04d008e04dc8674283802e458a0ffc0470062013402491c119150286144882280a3011c018804d0096342c2078d0c809f144c195403d802e00f4027805080ef217c8c2881680a30a2c44686671089013e023804d01421dbc025806100c601dc71385a8807b014414180170bd2468403b8eb900c600841b9801d00be040c0238031009a012c01e8049009e03042078aed1916342c6bf8cf5021e03841cc81ff084a11dc6c782db1b25013e162804e80ef468400f80211bc63b5c19784e92221013e010806306e63ae46c08cf7009a363402380310096018403185a91b42071c0274051802e011c018804b0092014403b829f081e32341708d0c853f013402580491899071e20785691a1901de023803100be013403083051aa2103c6a74051905a19744184017853e005c34086b90a2a01da00bc29f00ee0ab400b85150d71005e14f807705ae005c02880d58096011c308829080a3017c03184bb0d5a0354025801f0042011c03085cd0f46142c028832d0d0e0cbc0f582870c6e42842e282d50551014602f806309761ab40238061060a17a402580211dd639141b782870c6e157c02881c7045d0b56330910481ab0c9c722894f009a01243268a6e802f0b5c00b80d5045f198433187e481ab0c9c2f4805f00c24694158830505aa058478c4017853e01dc16b86ad002e0b7c2f491a509c2451c117817701a9071e02680491f5e29bc0e340d58666184406a87a305531984428880f10761ff43e582a910690b7e16b8077053e005c00e805f020608be02e804b0036011c3088197034606040be84e9045e029a00bc6ad00be017400e806100c60cb4343832f0206065c0d1817f002e20a428587f30cc61fc43f084670fcd0ab615682d780ee0a7c66842ad911a0ab444282c58c161e8a156c6ad11220a7c18c82ad105a119c6e9885e855b1ab44488605053e0c640268047105242cc40b83cf1c32217a14fc50100ed0a2e32e8661109909fe44b82198cce214203bd15f04fe0864145804d008e0c4429a8076851b011c02481c513ed0a2e023804d085620c41458823051a13dc410428d808e01342158833008e01241888543035e04d40a284230fed0a2e28c827e851313c46e988208433086413fc04d0092017c031826f8976127210cc047009a10ac02e806109ce1acc35782190a863bd41578271050609fc137828905321f4c33087ca851303c4330883e84df0134023826f1a450a0e4168661103d09fe359805d00c2139c77a82af008e013402f804900c6182427a9115035e13dc199814510be216c3e687ff1c16197c14c822b0f762154105828c84e342dc428421989ce45220fcc609236502c63018fb480ef293c491405b80ee3a4478f90dd08e2389c339861322a6016c21481f91081016e23886511e3e389c339861322a602c431786390432144402d8840843309fc0ea40b18ca23c7c713861322862a541e285f1086609fc0a740779e3e0edc71382190ce6184c8a984b9089e02c403b426f982a103c694424185ea0bb40454223865a022a0a1c87b02850876023804d065621b45934213845623cc1864211838a0bea106c53501d9071e16b82d282bb180c1de84390831055e664815717ed022e0e3891b02ba389449b808b038e246c1df87a511f5071e7128dd3126d05760ae8319041a084449c84f10f3e071a108c08b1c01083627684bf0d8a39840e3c15d063238cc4768337146d0576712893709ce022c732868a82431e9c6d78e528117022c476815d01e2048415689388243071c34a808b11da048448d820d1c42240c0a286b9038a4422106c08b064e23b20aec15d038f022c72688ec82bb187404588ed038e0c64193815d0d6d071e30e808b11da146419386be836b1eec34d408b838e24dc090891b036a0c64106808b11f508360e38937036a0c6435789390d6603c41ed88a31cca139c77941b5838e24dc090891b036a23ec10680f10d5a019c49c420d8a3219c20fbc4f10ef612fa0dac121123606d4278915f127106d60e3893709d219e4090891b036a228c11581f70d5a03c42ef8299041a240c1e08603087618941808796841b228c07882991cca145c30b83c51a5e053c13883351af107de0da88a30456048448d8939066e36dc53041f19b6a0c320dac1c7126e13a41978d6b0242246c0da80f10d5a416449c8223120506d628c81b4838f457c0e386810d71071e0ae8a971271057634a90b71225048609084f70631048628c8dd323c9022e04588a309ca399435986af01e224e407c88ed064e138a07cc6010bbe0a641158f61146a1e54145408b89b2240c4898e21216d0226043854680f30ac41908eee80db)))) (q (q (ReplayFast.packedGroup 6 0x1de00282aa80c700141504061800a2ef202fc005171d001e00280068033001400c405d800a02d2028c0050ced013e002845c809b00140e14003800a000a025c00503dd01260028340808f00140a5403d800a0aca01dc005046d00ae002809280430014263401f800a11ca00ec00510b9006e0028474802f00140154015991e31bc2908c8c800b00542808047002e0054002804d009212742a081ae802b007c18480150d2a1fcc00a801d003613a4270801f067607a402a919b10bd007e00e8005003e1ff44228079045d007e00a801d003613a42708339003e20043fa919b0ffd007e00e8017003613a459385e90042018c1b7800500ba007c03083270076468415890f721f637b486b403b845e19bc719401b802a0074002801b007607a401e8ef50fa500f600a804d008e395c8d9804f1cc617f430482930f7e3a1c73385d509da0544050403b807a00ec19e87fc807700f400e803b0cde0cf43ee403d800a007400d806100be00ec17e8dcf007a1f741768d44807b005400e800500c2017c01d82fd03d200f41978d37011500f600a81e90fa6005472b8e630f7e399c27687a880631e0c34b401d803a005434a8339111a01440f4833d101500762c9801d0062005c02e804b008e018c199829101aa00f2018c0310c22005c02e8063007b186c2344031803a001400a8695002e3a1c149878f006200f40278a970fa9013e02380491cae21f473181b90f7e468c0d74031808e00c400b805d00c6091c15283a508d611a40528a8f03c500f601e880b002a005c02e804d009601843e382af009e18e43db857301bd007611a801c80a3017c025804900c21ae41828ae2803b00f400a8051003a202a028c051044e00f400a80df0f6e36d40278dc50f8d01462e687a2809f1b0c6d6403d800a3c6201dc0170b6e451c8d28631164d00760f4888c800b05140a3800509da04d400a801d1b721ffa00ec4ed0ef2394a002c005037205540ad801b03120134023804902ae316c6bc8c851aea307c03d80bb01c2043c20a8f550159006e19c8014800b05144029115028e04d402f804d0092018c002801b09ce09ba00dc015002e0134024803d009e14cc24e4005a22a0ccc00a80511cc61efc002801b009e214c7148db90166216200dc0051cc61ec439d86c5002a005c0268047003a3ac422d801b10ca3c84408401b8986006a00ec519000a398c3d880150d2a00ec35b801c8077219433a885a800b005c02680490076396c00285488077398c3df8015002e01dc4298e2910b202cc8e58da70076216a059c04b09e6389c41040779cc61efc39d86c50096130c03b84f11046389c714886880ef130439d4051a22a0ccc187404f8666108c5318872807b2a5c432401d802a011c024803119b6369c64880bd09ea0444313401b884620c2002c05d0d1616f400240158036007400a82708077013402586350ae5007600a801b002e012c02386b90d7a18ec3158635237e214400f802100c2018c33588831c0e3b4c0f5914706dd005600d8017008e012400a852f0a8a244200ac015002e01740318469043a185c350803a802b005c31d8343008e005200dc01d2206006a01dc04b008e01841438291046a444a00ec01b002e01740318de70cf611a200dc8910cc2214200bc04d008e005c141801b009e20cc46a850b002e00f4141804d008e006c027883311aa13b401d8875003a10ec16282470062219c1d28bff014a206c2ee875a803700ec00b803d050600740268047038e006c3c0805100ee02cc4108823036e1dfc3fb40b38036005c01e8283003a071c03b80a5008e0f6416a803080ef017403082af055a002c14c8e210f99014600d8017007a0a0c00e805d00c2014405282af00160a643d287d480a3011c026801b0f020f6400b803100c607fc16b401b8076005c01e8283003a006c03b804f0166014440c85f723d2206203bc01b038e00ec00b803d0506007410c80b3065604dc27683330cba01da059c0b3101908660e38e2100a220420ffc4e9078d071e00b803d05060134023801d038e07fc28588d483ff013402381ff0f8620320ffcef70559071e01d8017007a0a0c00e804d008e0f6400d80510f8602ce2ee8601009a012c41184411a1a36340598293006e1892059c6010096011c6f58287104a0ccc71485691f51014600b803d0506007401b89bf002e00f4141804d008e2354276801d087201440ff83d90036091c2ee803100960a4c14e82870666065c8e58cd50f760e9408887750552359489f8265014f160c67b401b802e00f4141801d008e00c402e804d0096006c03082af014e002c14c89d70f920e94154403b802e00f4141801d00ba0134025804700c200ec15782c500160a644eb87c91c4209ac3e6403b802e00f4141827f038e086400b803d050609fc00e81c7007607143bf854b100a13b419b80b284d713ec146403b8432180426d89e900761dfc3ff403b9c4209ac01d8667101d09ae026804709da10ac3fb81c5067a44520e3c01d038e139c26d8897103221941358293051509ae026804b008e275c7108830838f09ac00e804700620134025828906da20642ee828b052637ac4eb8287110e20c41998e2908721eec6c68775038e44fa145c601051620c44df87951b5e397a145c32b051604dc276886506660ada135c01d00ba006c010806100c6) (q (ReplayFast.packedGroup 6 0x3a746ae87ed15821f6c6e587868023331c6b880110012320c66380131d1a3274022c1611add004e06580a11ac900260048d710026331c0228d690a3a014a022c129008a004c66380091ae2014c28f84a31ac9014e17d80458026331c0228c59022e0024055854d091235846b285190726014c0098cc7001235c40ae8fa50e120f643a8909f20f63574053c353224901160558d650012004c2a684891ac20e4c022847f0916331c065854b0a322e2c07381d11bf605dc69f820517ea029c678802d039502ae0098009016a14cc6b740a78026331c5c5811d022e34fc1678c5880a700246b88053014e02ac05f84890a66358420a8c1d033202b205fc013014e002405a40ad80260602055c013014e00246b88d650a9a103406740a780a6102c0098cc7001235c417d851f0a3a35946b78d6907662b8406c8aaf183902865c580c9018602f468d8bf5183a077c019405380a6004c00480a1016a0bea050c013001235c45c584891ac2105460e81a5059e237a029c013198e00246b880118a3e14746b28d6f002235a2009c1c7038a004c0298009014e35a462c8d65073e35c428d80e3137a3a2a029c0131ad2002406d81c5030a32746b7818d02da3164029811b01c608ec07d86ef01ba00246b8818d01423072053c1851939014e8b78053075a0fcc39e846320fe1442050c0830dca1c1c83b84ef0275004e06083b31116061464e8489024a00246b8818d031e30746ac80d90026071c62c4013983a020c06d83b31ac2029c00580bf0156004c37283970dde35cc050821f1a7e094c67840a784421d2c69f82dd1a0d004e0178c1d010607f402280ad014e1b9400986cf023234fc11282171ae60aec68340c1830a32742448d61001235c46b28393031a307406090650812029c3718d5d06a639e46b7817117ea426489240dd82e22fd206cc0091ae21054067c4891ac100260c8800880570d2c0054009819e049c0798c59090a35a424a8d61072a0114663811f01b206740d48c9d1ab2002407183491d8e346c06e802b1aba45bc6b98035140a163c25940f3892e123c5c580e703a2033a06cc0bd034e3072067c1a911bd02361cd83a3072a070c28e8d5d1ae635846b883f301e6107c1478839233e1182043c0870a9100ce06c80b71ea217b40468d61039a002c042826719e2081c06789f308ca11840198d5c81b33d4411a81cd0016033c5c5826903aa07746ae80d91ae63f44107808d08ca11846b080339ad214640e28cc70192047c01940d9839a002c06783b5043e46bc02687270a32331c08680c9069606fc69f870b026604ac09386ed18b245bc06c8c8283bb0eb44f98fd103ba157483441cd9ea2091c04280cf17162d1412c826319e2075456982a504ee35cc4f9808d1a0e35746b081cd21aa3db47d041df87da0fec0e941cf9da214ac6b28393090235820e5c2092125071e0b68d6e80a3014441c81e31f9d070e1ca839b1ac20d5c6ae41bd8c3a2a520ddc21f0aba430c7be419784e6072a06ec221075a0374192415d8196249a053c415004501fe1528461000e1dfc17d915f0d7601fc053815d12fa199c4af415d800e0a940ae8a6713b618242798437066e367c6bb869d03461edc6528db5038e0c320aec2a502ba2a5c4ee415d9e421eb43ae85e1048e10dc6ee8097038609e40ff40a7800e05644d7407f80fe1dfc00382a5048e0a4c0ae815903d626d44c5833709e628846bb869d1b3e09d413c81970f7634340e18cd70eea09740dd81bd014e16ba0aec94702b3199c076407f8efe001c10187970f2a1b0c3af820d02b201fc4a98667129101fe2ee877f000e0ef41808441048e359412d825f19ee070c5ff81cf015209dc03f815d1a1a08cc2798713130a19940ef4159800e080c3cb86c3041a11042ee824703de35dc10c83bd06020c2c6b28ca504be059c0ac81c3034226b210cc5dd066e1a0c4f1420d8bba1a0c0f5420388821dfc14989bf1e2a18044aa81ef03ff0cd46bb41ef8882091c13c81c304be35920f5c6010c06278a0e3c247061635946bb825f04f2070e6258bfe829305245034189877a180c2ee875d0ec21dd42dd83e31d7e0924058415785f206ec1a7401f82a6007a0a5ce8d149105263368916828705140a4405b89fa016c6d241378cc2198c32f890c80cf458480580b0800f44ac17d8143000e052c033814b026e0546330866b14a904de0a58679026e0d643378a5a826f052c033c77f1495001e0a18dd3000e0cdc0338661026e19bc04541378cf2451c02a919b06b219ac51140078286374c03380070efe19844b440078286374c033832f0bee04dc6d990f5000e0ccc8cd866104f904de0a18dd300ce198419c919b146e251436281511d6a2542033c067026e055c87c867906b2197c4ad41578efe055633188e8826f019c3bf896080cf04bc88f8067026d001e0a28239000d0546274905882970cbc7d54143a2be3762075c0eb020503b6076893f026e050a076c9950296197407689968297265433188f48287457c4cc401d8562007478b413786121a54136412f825e457c4f8412f8546393419389ef0cba27b2076c3211be5016e27e838b00b5022629485390a7a14d40444005800a050a06fc005041903560028314816b001418b40b3800a03b2050c005025d027e002809e8127001430f407b800a080a03cc005054d) (ReplayFast.packedGroup 6 0x1c458405f800e245202dc00711990166003896280ab001c4e1401b800e211a00bc01b0486027c18e83d307aa0ae400b404d800e3aac045404988a6016c713838b09fa0272007c007001d00ce08b86e68053001c048401d800e292c3338344800f457c01982fb009200a40038337146e1b142788a61097e1edc2dc81f0800f00740038e4f115e19844554049805200740038dd311a2198c44f832d009239344564049800e374c0f488d0808f02c414e80da8053007400388e50cc6229c1968e4d0b11007600e802922be0222014c01d0052374c09784f100921cd40234049803a451c0768dd3003a393c014812f0d2a44148cd40479c9e041a014c01d006608ea013cc9302d2005200ec01d228e047a00ec01d004e00a41968033008e378c8af86bd07e219846e98969145a1c645124047a2be374c023866b12cd011e6e980ff0cd62632014c01d1e4a009e3378dd3147100768af811f1e4a007402a806d023e45fc09382c9004e07646f2866b04aa079c33085e5130608ac72b80af06261ce44b78513016e04d4395824f05260dec6f083850932013451d4027865a19340648e0702a1007602a806d023e45fc013866b14aa0074125402780aa01b408f917f024e011c16485ef0cf2009c3308982804f179411580af12de144c05b80590092009c014838900bd012600284710091049e02a806d023e45fc093915f1ba600cc33089831cae1cec3628dc300ba0342093c1e50cd619cc023866114a9047e337811e808f17bc02340559c9e00cc25281250d2a198402a4125a2be487208fc6610115046603e876c81b710ec20c841701b6429a087c0e3239203ea086cd7d19ba0d24005410782aa258202ac94500aa26ca07cc22b0c0610ec8bc81f10f2d007e00f917a81c30bfc6a98ab11b4d033e0b5800881370ccc66d897b068e44846a940398bbe0a6419c80690c0239743dd877522f20e843df86c70f721cc439590f3007227ec0a68351045a08a417982f101960ba43658e790e2a026c07040c78c3a033a040c44105f500e614c85df0c0200e40a68e5d06720bcc3dd87b90e561dd439889fb221e45e417480c7150a02045978f9281e73974078c7b70d8619d2057c60703b502265138e4f12c901b617d8033811200cc0368e3c81133c6c036ce4f00da42dc8af8a4a80db1acc07980f100da02bc19690f30115019614c86010f761efc3ba86c722f24554032406d80da02bc00380f3064e22ba036c0f30d6603c405780070112041c07c8759011619bc465403f86a20d343118625023a01b401f40f9866e1a14300822b1ec20f6c07c820b1ec61ca43ca88150e72010a083c0af000e1acc07980f1020e0a64464832d0cda022a083c0f30d6603c4057860120be088a057c6b3011203cc07881071c9a1804879808b234a451c72e87bb0f6e1dd46da91791cae10d40578503016e25c2083c0070d66022485a88c901e619ac46540f3800e1acc0448107216a03cc32f88c8820f0cb4073832701e6198c003889881e703cc1938e4d01e7197c07386b315ce03cc33188ea81e7039c3598ae701121d644ba40e7a2be0b9a070c1e10499037e8af86b681bb18241dd4085810a0a14140820081b702c447886b081b325b4277895481a30c6453d89e080b3186c02c40cf8d7a0022064c2d3044a43ea03bc077220d01ae30e806a81832f7c15f8bea817f17ac20140ad92f20d12055c5010a99021e0e28501010d02461988008811b0cec54c407b8ca601ea03ac1fb04350166048805880a7071414d40458a7a037a019c1371251004e33388b6801f0ce41a2400d89e2252a004c0091ad2004462c8479001d00260068033198e004c28c80091906004462c810f06e900ce0e2800c801f004462c80091ee2320a006c0330012320c0088c59008a01cc03a83a9076e35846b786d91ae635940048c8300223164087802f0df21bf43768053001a34fc177800e80a7032c06380dd198d01168458d6f008a32740198d65198e032c029808d0fa2068c6ac40a18726064a046c0331aca0024641801118b20384087802f008204cc1b281cf090235cc6b081070dfa37e40c981fd041e30740688d1a80a700cc6b280091906004462c810f1ae20dac0ae4045998e004462c80331aca032c0048c8301c2043c0178107147e3a3437e82bd0a3e35c42408d6100ae0bdc8c440338012320c00883b3008a3274029808d037205f457083f9081600cc7ab8c1c811b0ecc8458cc680a701140088ccf03010116022815b1add01166638045011a014c5fa408d87b20024641801118b2038408781070df239e45c590a5183a35bc1f583f7033e074c2cd4045808a35bc0a384ea80a705946b740459b920024641801118b2038408783b3097604c408386f7147e04cc69f8cc720da378c21a802f00822e2c5f183770d2205945fa80c31d860bdc02886c1073a35ca008c1c70012320c6638045193a004428c80131d1900466638011008a32746b78009190635a4088804102ee2fd401680c300fa0bec763808d184a3da437c86fd097a39e46fc84dd207207f41ec8247052a13ac68d8de3222620e48f58d7303e60502008c01100a614946b7405385f635bc66380091906058464e80e5002212046b084a709da044461286f90dfa05dc73c86d50eaa2fd403e84dd20723da409c83d90bca12f411584eb1bc6))) (q (q (ReplayFast.packedGroup 6 0x134c05740178016095c130875300d613dc33e85fd029e0f3c03f40138026037c014401389ee051c25e808f23ba031c089801f067a143401080170c8e05cc0bd8179013e004c84884550f5a2ffc66b8c61194a1d743ba84431f15024e01f8f2a80d73bdc87f83ad014a0f2426f867d028e13dc3238dbd0c960d6c049806b0076033a037c09f088214640378d9d020a4244869851304161b42092d15f03b9027e04f8124815f42446ce409f82b21a540f0804b0d2a07843bf809f21e63c9405741d78a0203220d9c65d030b199c4e0403183ba07a430484f3006106060b9809a82bb457c0adc17b0135050602e81d68257073c6be4127828e032208fcbd1164614745e141138226091c014808f06723cec0f24113848e0a6400581b31c9200a419e82411a9103fe098806d02b60574300833900ca397a07ac51900d301a445587fb12ca1fe488280fe80d301a48de865d119501a68828213119d00fe034803f067a267a078c66712c903ae05b861b0856121c07a4069807e0d0c06f833d01d601b419985df053201a42bb800b04f609d42b8895d0b020602075c33d026100fe1a1833301d600fc8ee8113001606cc13c80f1086a086408f814101f20024220887d0256049c0dc85210f02404c0c24219a37a07320f5c3db048a28d20e6c435011210ec2208091013e144c34740f183ba03c430085df0c4a3d843ca41c3823e022404e919b013d044e1a180eb053203c201fc2190532086411585df0a3203ac1a18333043607340e18e570d9221f439c8ddf0eba1cac3ba874104a20d3406182f3041200fc0939093087e053431285b5022500fe28c845f08960b0c0e181cd03d604ac11585df07820c043a18797007d086e8de821981d60d0c078c2e7033103ae184834301d62c44199821281d70ccc0788e0a819f03ac0bf40b9865202e2047c61d011d02e630e80ce812718740494049809202e2025c04b017103f607e80b8832f065c05c40bf817e02e203bc0770171021e30e8086842f0a5c05c4211928202e2106ca770171082e30e83a6840f170c05c4205a2ee02e2000c0010171080e30e876480f301e405c4019803202e2027c04f0171000e00180b884031c8c05c41ff8e5a02e20fed1bb017107ee2b080b883eb166405c40df8c3a037a0f9c635017107b630780b883ab17ac05c41b38c3a16920a9c63b0171052622980b88287116405c413d8c7a02e2091c4cd017103fe0328e0a81f7457c71a40f5885e11f2070c3390b95033e06f800881733c2c07a40938bf22de45208406811f033c06f86a480f703fc0ef8164806b046c23b80fb0dd61d4401a839b0245012e0258e4d0efe3c940a181450e8a0cf4121807b05fe07540478519038a024c022817902f602cc64d8cc318da2fcc74e85330de604f2049c33d011e05143a2864d0efe19fc32c814301720714280815303663d44070408f80963c940ea82ff012605143a2864d028603246a99135039d012e0a2833d0486012c0a4808f012639343bf8f25028605143a2833d048601ec11f81ed0cca07cc48c41ed8cca07b40f9ce5305da07ca0f6ce2112010526334877f1c9a3c940a181450e8a0cf4121807b0126052433289188293023c726877f1e4a050c0a28745067a090c03d84f500961994480404b847e02e433f804b1bfa02dc289863312e1023e726877f1e4a050c0a28745067a090c03d864d0cce44d40a4407b8c9a0cf4308823f15f60b642f38e23128607b403d808f052107ce19c87b90f7e1cc436382e5069a07d41498e3e82a704240d8401782a6005a09bca190cce04da0f2c1e500120c7c79e41f189e2042c0db87b710d507be0cd8f250cd2229a0cdd15f1621036632e8f04801b003406c4063897212dc031418f81920e94601418599b23664065899d0b16059c0bc817b10fe318c600818f09ba1b5c0c286e1002a41540d38c2a831f0f6483f8b06830b045c36d86fb0db9044e2ee82b4821f39646d6410b8f56042a081c113025d03860bf818300e2040a067c64d028a0cfa056c7750e560a642dc85b507820f0c88791791cf6385a04dc1cf001101be6488011815a368c04d8d7b031e066c0d288d919b632a46178319017a19840378c65019e0e7c1d183951b3a36a46c987a100160d2c6a985950021033e56e8cda813702b40848211013502b628c8da303de06440c2818f031a1aa46548d7b185e020c0678c650236043c25481f1015a0af407041f186120cdc582410f866a043a0f7c1090da206a404d8d7a815b038c8e4914a800f001c05641eb800e07aa07ac00701e907a600387988227001c08941e7800e28720f2c00711b90786003871a81d3001c07441df800e25fa0eec0070689076e00382c083b3001c61b41d5800e29620e9c00713990746003882e839f001c35c40df800e037a0e6c0071129072e0038862838f001c43041c3800e224a0d1c00712a5067e0038a528333001c4714193800e277a0c0c007130105de003887082e3001c4374165800e23ba0aec0071011056e003880682ab001c5154151800e25aa0a6c007143505060038a448277001c4b94137800e29a2098c007130904ae00389e2824f001c4da411f800e239a083c007066103fe003893a81db001c48e40db800e2292064c00709d502be00388fc813f001c45e409d800e234a048c0071181022600388d680db) (ReplayFast.packedGroup 6 0x125c24780710041008e00f81a7035200f40ae915f039e004200ac023002a457c0e781a7003e303c0d4803702120d241a3800b2242306a00ac50b22be073c00a803b013500568af81cf0046302c0d58c8701ee007c637803518d60bec0bf8be102fa0d1c63f80270db61bbc46d82bd201e0324647802b0029009e8af8023039e302c00f8c6f018600d46358ae909da004c17d903920c6091c1ec804b03b6009c7cc90c0807f01f40718e790dda1b5481c88db0272091c15e8309005100d60ce81a11815008e8af81cf0046067464881670135008e8af80a9003e073c04d8023035a00d40bd8011007b12140d640358152007c60c915f003e073c01a8c9719962f9c66c80e30236003c51986e50cce1e2201ad15f01ee007c0bf80a9035a073c01a8c9f0692002c0849121068e326a01ad15f039e02a400f8a9b00260bec071803d151e2fe460087d70692002c0288c07092a04245fe803500f20eb45fd403da2be038c0418117039e004c01e84bd1eca1ed412382bd009600a201ec1d707b20912011d15f013603dc00f81cf00260bec0d48c6f18d600ec0bf8be10046323c00a802b0a16075a015c3d907e6025423b8c88804702f40d4850b0902322c0118c8d076600aa011c40f07261024875802319120f64053402b95d2032476883eb000200ac63f403b82f6324200fd15f0302457c0ca81cf007630bc8af81cf032232448af81cf031632a404180e5013605bc01e8da321de1be473c86d502720c246328c03147e02ec04c82bd003d00f60c881950382120425189208077457c0b5809a807337440b68173007a478a01bd15f039e3082019c1c503fd00962e085c902790086120883c803f091c014401b83da3d442b7820c802f012c009c0170026006c06f800b00c6021a00bc01f137a005a009c02100361dfc0128017002600cc33781648067009400981df01c20a7400f834b0c02052c046402580360ca41498017002646ac0128661033d009633580168037037c010801b1cba0cdc00f8013004a05c40bb8065011100963dd8601003e005c00984f7004a00cc1ed80ad130d00ce3308198804b0cdc00f8013038e072c032809c8037004c00f915f002e006c07f40218026049200fc013024a007c28c8013066e00dc01081d323961edc6da8dbf002e007c19b8519006e004c01081d323961edc3d587bb006600e48b0877501620a4c01d913d004900ee194866f01d900e6330819280670cdc28c81d323961efc36387b71b6a1eac3dd87750e5600e414c85df008600cc0e840398122458404e4021806e007c19b915f0a3247740098021007e02dc61081eb038607341d28d7b1aee0fe45fc4021804200dc8af851923ba027c06484411b3a06f4251806e806f051c6dd8013003e00dc18481e8806f007c19b84f31c621eec2798dd5004b10ec0c4809e803f457c28c91dd0026007c0988037004a01ac399809f079e080c22081a31b3a13cc2648d9e804b457c009801f026205440128e210345009600f801302a200dc123915f026214648ee8021016e027c1df8024806f457c009801f026201b401b85df053218048bc8f15016210d404f8ebb0345007e8af851923ba005c009801b803e19bc00d403380ce03e404e40258bba054409d84f1088207dc3ae851322a20e946184021848e02dc8af844b23ba009200dc1650efe044c06d40178026005c019805f00aa006c02c808f029a1dfc879805a80370084301801b066e00e411d84f3109606d447c87b70f7e1d843ba8db50d8e0c340ab85b30b72011a01cc3370a3213dc09783c109ea037434f87b90e620cdc0da876101c23c441658e8c8067004c00b805f22be05343008033038a140c879805b0efe016419b869922e604d439880b7060606ba019d15f0066091c8ee823b00260534300801700be1dfc02c8337016e009404f82ed1e720384046919b04622922019d1dd002e004c089805a8043457c0a640178026007c003d15f000d004e00b915f0bb6199c00987af004201a401080170bb6004c3d786650cce180c8af8593065208ec0048033013e10e47108753140e0a4c8d540338cca440401d813501f603744a640218efe007c00b80130cd21994333915f0042245c01c889c8043180c21c8e210e8e229a009c667002604ba00bc0130b62005c0798021006602e4029407f9f5a2b72029c05322be199c07a4033a2be079a010d15f01e6199c4e2401fa1f2024a00bc5db0d061e9c6d7915f018e477400b877f063e37fc0898e5d118637f40a085d8802f005c8af80f301e1005e8af80c723ba004c1848017003e044c0148021016e009403f817b02c605bc0ba8c2f1952336c0198c6480ff063c0648c2e8043007c0108016804b02945af81e28043457c18491dd0052031c00980250a2602dc01086d1023e078c064402182de05cc5f2806e803f457c063832905f606dc0f785db230e1a0a00bd15f018e005c194801f139e46f445f401fa2be031c00b83290bb606dc34191871185005e8af866911fe06dc4834013a2be465c27b91dd0026031c194803f057a051c25e84df02e605ec0bc8017003e3f0c848401f994a335c5ff811918c1005e26f809f09ee0202009c4f7002601ac04f808109ee457c06391dd002601ac1238147097a005c14e801f02f605e40108ca51f1a2ffa010c4f704061cca00fc4f7028e)) (q (ReplayFast.packedGroup 6 0x14026400b89ee000a004c4b900010016009804b0026002c00482bd04820bfc00280fd020e34f2005c0130096000415e804500120014013802880130004004853b0a6602ca004c2bd04820bfc6a9800109ee19a400340058cc6008c33480010cc613dc00282bd000e05540c984f50002140400a40058002004c15e80050012027c4db8007029207b427e82ff04820ec40e28fbd0156012c1db80770036041c5238d3a8013004c00089b7000e13940194005857a164a000c00b000246b40028017005a009417d8001020201740154005804a005c0168009000a0034017819b0652164a017c10f1f6100b632e80258002009417d8513001e004c092810309e228dc36282051b86027a012d1ad0001008600380030b25001e0018017004a19bc00340038006040c0018031001e004c0258003002304942c381e8800716c40018f250021000e010802d01b2199c0098e210006027c07787ad0eba00bc0e28519006a14d429480d4806b004c04f82bd1706358c66280cb027e315c03f8d67006a111c3a48711037e04740888d3d059e320201ac3990726356c83f8d5e805f004c1f281c5086a05240f981530a7214bc29f91ed1ada34643338d6b198a359c062820f103a0b8a016c0130096004c0e28501133e039c01a81490059008618f80110026197419480d900420c7c0178035819a07e40c24031802600be0e281490a0600b607580d48043004c016814903da0ca406c85e300420c7c32e896904561c6451286650fd20854394801303ea07ea016c329063e1974010896911a207e44e3402b8026012c0f84027802603f2012d15f00f5008e8af81368043457c161401da2be0072007d15f001d007e8af81148023457c074400da2be2c12005d15f039d00168af89828003457c0e78005001a369c8af800b039e00340028001024e32ac03e80c922be073c65584bd002a0af401c8cdd0eda00ac6334001801a002c00280210002457c0e780970026007c00881c1021204b466e8c9318ce1b6400486f902ce00fc6554011a1ba45a4008401fa2be073c17d81810b1500068af802107b200340058005039e004c0a183eb07e60004012816d0046324c0c6801e804b457c0e783f30026050c1ec80251926042401380790219009e0d2801e804b457c0e7802b0047319c6c38f708003457c0e78bd1002642347688cdd1aaa0d1c0958001143d00868af8005039e00346d3401f848a30c200ac2ff004100368af800d0026012c00e400d85f6003427981b2801b13cc009804b03d1002e8af8005039e0bec005801f004a009c66e8be7135a1b4406b8fbb21c6034400a8f2505ce003200ad15f05f600140e786d1135a035c7dd80a5004600a40a28014804f457c00f81cf004d00968af801f039e0094013cc0322be05bc04d4025a2be007c00281cf05f626b460986d0803f457c005815b22be073c0c08be68017457c00281cf05f606e4005801f02ba30145f0823d0a3e04a42518bfe804309046aa401fa2be001417d81b9039e1b444d683b30c8a3242005d15f039e002c04d816702c6300a005d15f020a06e400281cf00260bec0d7809b001600540bd8c0517be08f4547851f147e2ffc15e906d153a0fac0cb900f184d00568af8005035e06c40e782fb135a1b440bf80d3014a0cf40ec8085057a2e72005c17902ea300a002d15f002a00ac8af8005002a002c00f81cf05f6008428580c907b2026c0b3817b004a2f7c2b18c3a804b3dc436c86f9004e0fcc0128477194e00fc60040278fae00fc43f4025994200fc5fd4021a2be001400a800b003e073c62082fb0a163dc436c80c922ba1be41ec83f307fa39e43eb8cd7214a2a0460781a1192d00168af800b003e073c0028c41147e0af48078241198500168af80150a1611ec24184810016073c00980c91e0e009c010802d006200bc0028123004a01d404d4031814605ec1fe835d00c20902002c013000a00bc10881ba805f04146398a01005e00240b3803118be318461d8c490726082484d4031947e1b6415f82f70dfa33dc02b8cf4805f2f7c0608a3e800b004c0ea835d0806159c1e58005048100b68af81cf002a142c78380270042129c17d843509da09048af85230f0a3c94018810b0b61009e00983650266013c0134021a2be005428580c907b2002c08281cf18e6120400f801318aa353c36c86f91cf20084039802d1aa22b845f9803f214a326c0d08c1a805b1b6437e86f90142306c0d081ab1936352401f87d102f62fca010c6d90dfa1d5437c8705005e3c1c8b484bb21ba013c6a6838f1aae35441aa8ac100ae15fc1b34015a2be005400581cf18ca28fc15e8020802b007c00a915f039e336a011d15f0045009e0099121024500568af8015004705d404d4015a2be073c011801f0306165400a8c2f03560c8a00ad15f039e00547928020802b457c0e7800b0046300c00f818322be02f40e78015005a044402082d1059a0b1c5e58ca919f2354c0b4818701ca08246d18d93072a3dd2011d15f02be026a00aca7d0051002e8af81cf002a002c0ce8c3902c23242005d15f002a073c0058c3900563242008c207017d002e8af801f039e069c0d4803d0022457c01181cf0352009c0bc8c5d0692002c0849121068e3152013d15f0135008e8af8023039e007c6208027005705e404d4027a2be073c00f8b230306) (ReplayFast.packedGroup 3 0x427b80030206004c0008003000a0524092801706720042002c013000207140018007002e001405584b7001207b403b80290002071400380ab0a0203aa002c0030206004c001804b001e0042001c01f0002004c28081c50006027c01081fc8007000c333865d0b6238844e040038002004c00183330031000e0008013000a01242f086830f4e36bc7148003121e022a001c0130002052428081c5000603ac10b4009800213dc0098001001604940e48009001a000c79280b501560804007810309da052404f81e91c1a38c2005c001001a00240e48001001600040098015016a0804276812101dd0056792801c801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26236 : (runProg 6 (evenMask 217) (s26236,get4 s26236 0) p26236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  intro h15 h27 h30 h32 h46 h58 h64 h78 h79 h87 h91 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s26236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4396,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z5775 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1972,(R Z6877 u64 64),Z1972,Z1972⟩,(R u53 Z2808 53)⟩,⟨⟨(R u1 Z182 1),Z4691,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1169 87),Z5998,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u107 Z2220 107),(R (R Z7253 u30 30) u46 46),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3158⟩,⟨⟨(R u78 Z472 78),Z5367,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6286,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u107 (R u79 Z2434 79) 107),Z7576,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,Z3430⟩,⟨⟨(R u78 Z701 78),(R Z5584 u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1789 u43 43),(R (R Z6554 u30 30) u46 46),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2671,(R Z7807 u64 64),Z2671,Z2671⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z5823,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,(R Z7008 u64 64),Z2010,Z2010⟩,(R Z2880 u64 64)⟩,⟨⟨(R u78 Z262 78),Z5081,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1209 87),Z6070,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u107 Z2239 107),(R Z7376 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3247⟩,⟨⟨(R u4 Z566 4),Z5399,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,(R Z6346 u64 64),Z1533,Z1533⟩,⟨Z2472,(R Z7666 u64 64),Z2472,Z2472⟩,Z3501⟩,⟨⟨(R u79 Z746 79),Z5693,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1837 4),(R Z6626 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,(R Z7842 u64 64),Z2705,Z2705⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4578 u106 106) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5850 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2044,(R Z7081 u64 64),Z2044,Z2044⟩,Z2908⟩,⟨⟨(R u4 Z341 4),Z5146,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1315,Z6138,Z1315,Z1315⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7442,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5525,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1595 79),(R Z6410 u30 30),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,Z7699,Z2498,Z2498⟩,Z3614⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5714 u106 106) u124 124),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u53 Z1885 53),(R Z6686 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2739 117),(R Z3963 u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4641,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,Z5868,Z1117,Z1117⟩,⟨Z2077,(R Z7162 u64 64),Z2077,Z2077⟩,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u1 Z389 1),Z5189,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1349 27),Z6210,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u78 Z2384 78),(R Z7511 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3382⟩,⟨⟨(R u78 Z685 78),(R (R Z5548 u106 106) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1723,(R Z6490 u64 64),Z1723,Z1723⟩,⟨(R Z2608 u122 122),(R (R Z7753 u30 30) u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3684⟩,⟨⟨Z888,(R Z5751 u124 124),Z888,Z888⟩,⟨(R Z1945 u46 46),(R Z6763 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2761 53),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R Z5779 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1976,(R Z6900 u64 64),Z1976,Z1976⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z207 65),Z4720,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1177 87),(R Z6014 u46 46),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2224 107),(R Z7271 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3204⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R Z5374 u106 106),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1447,Z6298,Z1447,Z1447⟩,⟨(R u107 Z2439 107),(R Z7604 u64 64),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3469⟩,⟨⟨(R u79 Z734 79),(R Z5660 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u107 Z1802 107),(R (R Z6566 u30 30) u64 64),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2677,(R Z7817 u64 64),Z2677,Z2677⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),Z5833,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2024,(R Z7026 u64 64),Z2024,Z2024⟩,(R Z2885 u64 64)⟩,⟨⟨Z281,Z5103,Z281,Z281⟩,⟨(R u87 Z1218 87),(R Z6086 u46 46),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2254,(R (R Z7394 u46 46) u64 64),Z2254,Z2254⟩,Z3261⟩,⟨⟨(R u68 Z581 68),(R Z5405 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1543 78),Z6358,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2483,Z7675,Z2483,Z2483⟩,Z3527⟩,⟨⟨(R u79 Z750 79),(R Z5699 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1853 68),Z6642,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2716 u124 124),(R (R Z7851 u46 46) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4582 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,Z5855,Z1079,Z1079⟩,⟨Z2056,(R Z7094 u64 64),Z2056,Z2056⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z351 4),(R Z5151 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,Z6162,Z1322,Z1322⟩,⟨Z2323,(R Z7457 u46 46),Z2323,Z2323⟩,Z3341⟩,⟨⟨(R u78 Z631 78),(R Z5532 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1614 32),Z6430,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2503,(R Z7704 u64 64),Z2503,Z2503⟩,Z3633⟩,⟨⟨(R u78 Z797 78),Z5730,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1905 117),(R (R Z6698 u46 46) u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2743 117),Z4148⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4656,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1124,(R Z5872 u124 124),Z1124,Z1124⟩,⟨Z2081,(R Z7172 u64 64),Z2081,Z2081⟩,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u65 Z418 65),(R Z5330 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u27 (R Z1367 u25 25) 27) u59 59),(R Z6232 u64 64),(R (R u27 (R Z1367 u25 25) 27) u59 59),(R (R u27 (R Z1367 u25 25) 27) u59 59)⟩,⟨(R u78 Z2394 78),(R Z7521 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3390⟩,⟨⟨(R u78 Z689 78),(R Z5563 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1736,Z6502,Z1736,Z1736⟩,⟨Z2623,(R (R Z7762 u30 30) u64 64),Z2623,Z2623⟩,Z3692⟩,⟨⟨Z908,(R Z5763 u106 106),Z908,Z908⟩,⟨Z1951,Z6798,Z1951,Z1951⟩,(R u117 Z2781 117),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4484,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z5783 u106 106) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1985,(R Z6970 u64 64),Z1985,Z1985⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R u65 Z218 65),(R Z4728 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1181 87),Z6030,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2230 107),(R (R Z7289 u46 46) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3208⟩,⟨⟨(R u4 Z551 4),(R Z5378 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6314,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2444 107),Z7641,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3475⟩,⟨⟨(R u79 Z738 79),(R Z5666 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1822 4),Z6594,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,(R Z7827 u46 46),Z2684,Z2684⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4548,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),Z5838,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2028,(R Z7035 u64 64),Z2028,Z2028⟩,Z2899⟩,⟨⟨(R u79 Z316 79),Z5113,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1268 121),(R Z6100 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u43 43),Z7416,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3298⟩,⟨⟨(R u68 Z590 68),Z5411,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1548 u96 96),Z6374,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2490,(R (R Z7684 u46 46) u64 64),Z2490,Z2490⟩,Z3575⟩,⟨⟨(R u79 Z754 79),(R Z5705 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1860 68),(R Z6658 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2724 53),Z3879⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4588 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),Z5859,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2062,Z7119,Z2062,Z2062⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z366 68),(R Z5169 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,Z6174,Z1331,Z1331⟩,⟨Z2344,(R Z7467 u64 64),Z2344,Z2344⟩,Z3355⟩,⟨⟨(R u79 Z640 79),(R Z5539 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6450,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩,⟨⟨(R u65 Z840 65),Z5738,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),(R Z6708 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2748 117),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4667,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1157 87),Z5966,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7214 u64 64),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u65 Z427 65),Z5339,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z6246,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2404,(R (R Z7530 u30 30) u64 64),Z2404,Z2404⟩,Z3417⟩,⟨⟨(R u78 Z693 78),(R Z5569 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1761,(R Z6518 u46 46),Z1761,Z1761⟩,⟨Z2661,(R (R Z7767 u30 30) u64 64),Z2661,Z2661⟩,Z3727⟩,⟨⟨Z915,(R Z5767 u106 106),Z915,Z915⟩,⟨Z1957,(R Z6829 u30 30),Z1957,Z1957⟩,(R u117 Z2785 117),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R Z5787 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2001,(R Z6988 u46 46),Z2001,Z2001⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R Z249 u14 14),Z5074,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1197 32),Z6050,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u107 Z2235 107),(R Z7342 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u4 Z560 4),Z5391,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,Z6330,Z1497,Z1497⟩,⟨Z2454,(R (R Z7648 u30 30) u46 46),Z2454,Z2454⟩,Z3493⟩,⟨⟨(R u79 Z742 79),(R Z5671 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1831 4),Z6610,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,(R Z7836 u64 64),Z2693,Z2693⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4566 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z5843,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2033,(R Z7052 u64 64),Z2033,Z2033⟩,Z2904⟩,⟨⟨Z334,Z5131,Z334,Z334⟩,⟨(R u121 Z1280 121),Z6118,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2275 107),Z7429,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5416 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6394,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2494,(R Z7689 u30 30),Z2494,Z2494⟩,Z3594⟩,⟨⟨Z758,(R Z5710 u106 106),Z758,Z758⟩,⟨Z1865,(R Z6672 u64 64),Z1865,Z1865⟩,(R u53 Z2735 53),Z3883⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4632,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,Z5864,Z1105,Z1105⟩,⟨Z2068,(R (R Z7136 u30 30) u64 64),Z2068,Z2068⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z377 68),(R Z5180 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u122 122),Z6190,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2376,(R Z7482 u64 64),Z2376,Z2376⟩,Z3373⟩,⟨⟨(R u78 Z681 78),(R Z5544 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1692 65),Z6470,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u58 Z2575 58),(R (R Z7740 u30 30) u64 64),(R u58 Z2575 58),(R u58 Z2575 58)⟩,Z3651⟩,⟨⟨Z864,(R Z5747 u124 124),Z864,Z864⟩,⟨Z1924,(R Z6730 u64 64),Z1924,Z1924⟩,(R u53 Z2754 53),Z4188⟩⟩,⟨⟨⟨Z175,Z4676,Z175,Z175⟩,⟨(R u87 Z1163 87),Z5982,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u58 Z2152 58),(R Z7237 u64 64),(R u58 Z2152 58),(R u58 Z2152 58)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z461 u14 14),Z5357,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1406 32),Z6262,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2429,(R (R Z7563 u46 46) u64 64),Z2429,Z2429⟩,Z3424⟩,⟨⟨(R u78 Z697 78),(R Z5578 u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1765,(R Z6538 u30 30),Z1765,Z1765⟩,⟨Z2667,(R Z7791 u46 46),Z2667,Z2667⟩,Z3735⟩,⟨⟨(R u87 Z956 87),(R (R Z5771 u106 106) u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1965,(R Z6855 u64 64),Z1965,Z1965⟩,(R u117 Z2789 117),(R Z4381 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4410 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R (R Z5776 u106 106) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,(R (R Z6880 u46 46) u64 64),Z1973,Z1973⟩,(R u53 Z2809 53)⟩,⟨⟨(R u1 Z186 1),Z4692,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1172 87),Z6002,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u107 Z2221 107),(R (R Z7256 u30 30) u64 64),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩,⟨⟨(R Z490 u106 106),(R Z5370 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6290 u64 64),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u79 Z2436 79),(R Z7577 u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3441⟩,⟨⟨(R u78 Z702 78),(R Z5585 u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1790 u43 43),(R (R Z6556 u30 30) u46 46),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2672,(R Z7811 u64 64),Z2672,Z2672⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z5825 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,(R Z7018 u46 46),Z2012,Z2012⟩,(R Z2881 u64 64)⟩,⟨⟨(R u78 Z263 78),(R Z5085 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1211 87),Z6074,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u107 Z2240 107),(R Z7382 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3258⟩,⟨⟨(R u68 Z574 68),(R Z5400 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1534 78),(R Z6348 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7670,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R u79 Z747 79),Z5694,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1838 4),Z6630,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2713 u124 124),(R (R Z7845 u46 46) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4579 u106 106) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5851 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,(R Z7085 u30 30),Z2046,Z2046⟩,Z2909⟩,⟨⟨(R u4 Z345 4),Z5147,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,Z6146,Z1317,Z1317⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7443 u64 64),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3331⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5528,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6418,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2499,Z7700,Z2499,Z2499⟩,Z3615⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5715 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u53 Z1891 53),(R Z6688 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2740 117),Z4126⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4643,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,(R Z5869 u124 124),Z1118,Z1118⟩,⟨Z2078,(R Z7166 u64 64),Z2078,Z2078⟩,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u1 Z392 1),(R Z5190 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1358 27),Z6214,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2388,(R Z7512 u30 30),Z2388,Z2388⟩,Z3384⟩,⟨⟨(R u78 Z686 78),(R Z5549 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1729,(R Z6492 u64 64),Z1729,Z1729⟩,⟨Z2609,(R (R Z7755 u30 30) u46 46),Z2609,Z2609⟩,Z3689⟩,⟨⟨Z895,Z5752,Z895,Z895⟩,⟨(R Z1948 u46 46),Z6781,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2762 53),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4416,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R (R Z5780 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1977,(R Z6916 u64 64),Z1977,Z1977⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z208 65),(R Z4722 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1178 87),Z6022,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2225 107),(R Z7277 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R Z5375 u106 106),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1461,Z6302,Z1461,Z1461⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z7617 u64 64),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,Z3470⟩,⟨⟨(R u79 Z735 79),Z5661,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u107 Z1808 107),(R (R Z6568 u30 30) u64 64),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2678,(R Z7819 u46 46),Z2678,Z2678⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4542 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5835 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2025,(R Z7030 u64 64),Z2025,Z2025⟩,Z2893⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z5105 u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1221,Z6090,Z1221,Z1221⟩,⟨Z2255,(R Z7396 u64 64),Z2255,Z2255⟩,Z3263⟩,⟨⟨(R u68 Z586 68),Z5407,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1544,(R Z6362 u30 30),Z1544,Z1544⟩,⟨Z2485,(R Z7677 u64 64),Z2485,Z2485⟩,Z3531⟩,⟨⟨(R u79 Z751 79),Z5701,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u68 Z1854 68),Z6646,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2717 u124 124),(R Z7852 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4583 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5856,Z1088,Z1088⟩,⟨Z2058,Z7107,Z2058,Z2058⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5154 u106 106) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R Z6166 u64 64),Z1325,Z1325⟩,⟨Z2325,(R Z7460 u64 64),Z2325,Z2325⟩,Z3351⟩,⟨⟨(R u78 Z633 78),Z5534,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1623 32),(R Z6434 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2504,Z7710,Z2504,Z2504⟩,Z3635⟩,⟨⟨Z811,(R Z5735 u124 124),Z811,Z811⟩,⟨(R u117 Z1907 117),(R (R Z6700 u46 46) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2744 117),(R Z4152 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4662 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,Z5954,Z1125,Z1125⟩,⟨Z2082,(R Z7187 u64 64),Z2082,Z2082⟩,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u65 Z421 65),Z5336,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z6234,Z1394,Z1394⟩,⟨(R Z2395 u106 106),(R Z7523 u30 30),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3412⟩,⟨⟨(R u78 Z690 78),Z5564,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1738,Z6506,Z1738,Z1738⟩,⟨(R (R Z2634 u49 49) u59 59),(R (R Z7763 u30 30) u46 46),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,Z3696⟩,⟨⟨Z911,(R Z5764 u106 106),Z911,Z911⟩,⟨Z1952,(R Z6805 u64 64),Z1952,Z1952⟩,(R u117 Z2782 117),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4502 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z5784 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,(R Z6972 u30 30),Z1986,Z1986⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z219 65),Z4729,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z6034,Z1182,Z1182⟩,⟨(R u107 Z2232 107),(R Z7291 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u4 Z554 4),(R (R Z5379 u106 106) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6318,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u107 (R u79 Z2445 79) 107),(R Z7642 u64 64),(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,Z3488⟩,⟨⟨(R u79 Z739 79),(R Z5667 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1825 4),(R Z6598 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,(R (R Z7829 u46 46) u64 64),Z2690,Z2690⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4552,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1044 u23 23),Z5839,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2029,(R Z7036 u64 64),Z2029,Z2029⟩,Z2901⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z5114,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1270 121),Z6106,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u43 43),Z7421,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3304⟩,⟨⟨(R u68 Z592 68),(R Z5412 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,Z6378,Z1553,Z1553⟩,⟨Z2491,(R Z7686 u64 64),Z2491,Z2491⟩,Z3589⟩,⟨⟨(R u79 Z755 79),(R Z5706 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1862 68),Z6662,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2725 53),Z3880⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4624,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1102 u30 30),(R Z5860 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2064,Z7123,Z2064,Z2064⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z367 68),Z5170,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1336 u122 122),Z6178,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2345,Z7472,Z2345,Z2345⟩,Z3357⟩,⟨⟨(R u79 Z641 79),Z5540,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1659,(R Z6454 u30 30),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7729 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3645⟩,⟨⟨(R u65 Z843 65),Z5739,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R Z6710 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2749 117),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4668,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1158 87),Z5970,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u121 Z2126 121),Z7220,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u65 Z428 65),Z5352,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z6250,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2409,(R Z7545 u64 64),Z2409,Z2409⟩,Z3418⟩,⟨⟨(R u78 Z694 78),Z5570,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1762 u106 106),Z6526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,(R (R Z7768 u30 30) u64 64),Z2662,Z2662⟩,Z3729⟩,⟨⟨Z916,(R Z5768 u106 106),Z916,Z916⟩,⟨Z1961,(R Z6838 u64 64),Z1961,Z1961⟩,(R u117 Z2786 117),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z5788 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2005,(R Z6991 u64 64),Z2005,Z2005⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R Z250 u14 14),Z5076,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1200 32),Z6054,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u107 Z2236 107),(R Z7352 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z5394 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R Z6334 u46 46),Z1498,Z1498⟩,⟨Z2459,(R (R Z7651 u30 30) u64 64),Z2459,Z2459⟩,Z3495⟩,⟨⟨(R u79 Z743 79),(R Z5684 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1833 4),(R Z6614 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2695,(R Z7837 u46 46),Z2695,Z2695⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4572 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5844 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2038,(R Z7067 u64 64),Z2038,Z2038⟩,Z2905⟩,⟨⟨(R u4 Z335 4),(R Z5135 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),Z6122,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7433 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3314 u96 96)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5417,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u27 Z1566 27),(R Z6398 u64 64),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2495,(R Z7691 u30 30),Z2495,Z2495⟩,Z3595⟩,⟨⟨(R u32 Z777 32),(R Z5711 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1871,(R Z6674 u46 46),Z1871,Z1871⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),Z3884⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4636,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,Z5865,Z1113,Z1113⟩,⟨Z2070,(R Z7141 u46 46),Z2070,Z2070⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u68 Z378 68),Z5182,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u122 122),(R Z6194 u30 30),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u78 Z2378 78),(R (R Z7485 u46 46) u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3375⟩,⟨⟨(R u78 Z682 78),(R Z5545 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1694 65),Z6474,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R (R Z7744 u30 30) u46 46),Z2576,Z2576⟩,Z3671⟩,⟨⟨Z882,Z5748,Z882,Z882⟩,⟨Z1928,Z6734,Z1928,Z1928⟩,(R u53 Z2755 53),Z4258⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4682 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1164 87),Z5986,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u107 Z2216 107),Z7242,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z462 u14 14),(R Z5360 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1407 32),Z6270,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u79 Z2431 79),(R Z7565 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3425⟩,⟨⟨(R u78 Z698 78),(R Z5581 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1771,(R Z6542 u30 30),Z1771,Z1771⟩,⟨Z2668,(R (R Z7793 u46 46) u64 64),Z2668,Z2668⟩,Z3738⟩,⟨⟨(R Z967 u91 91),(R Z5772 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,(R Z6862 u64 64),Z1966,Z1966⟩,Z2805,(R Z4383 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4412 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z5777 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1974,(R Z6882 u64 64),Z1974,Z1974⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z202 65),(R Z4700 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1175 87),Z6006,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2222 107),(R Z7261 u46 46),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3199⟩,⟨⟨Z493,Z5371,Z493,Z493⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6292 u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u79 Z2437 79),Z7586,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3443⟩,⟨⟨(R u79 Z732 79),Z5586,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u107 Z1796 107),(R Z6558 u30 30),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2673,(R (R Z7814 u46 46) u64 64),Z2673,Z2673⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z5829 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,(R Z7021 u64 64),Z2013,Z2013⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z274 78),Z5086,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1212 87),Z6078,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u107 Z2241 107),(R Z7387 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3259⟩,⟨⟨(R u68 Z577 68),Z5403,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1535,Z6350,Z1535,Z1535⟩,⟨Z2481,Z7671,Z2481,Z2481⟩,Z3506⟩,⟨⟨(R u79 Z748 79),(R Z5695 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1848 68),Z6634,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2714 u124 124),(R Z7847 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4580 u106 106) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5852,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2052,Z7087,Z2052,Z2052⟩,Z2910⟩,⟨⟨(R u4 Z346 4),(R Z5149 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1319,Z6150,Z1319,Z1319⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R Z7449 u30 30) u46 46),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3337⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5529 u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1611 32),Z6422,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2500,(R Z7701 u46 46),Z2500,Z2500⟩,Z3619⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5716 u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u117 Z1900 117),(R Z6690 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2741 117),Z4134⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4644,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,(R Z5870 u124 124),Z1119,Z1119⟩,⟨Z2079,(R (R Z7169 u46 46) u64 64),Z2079,Z2079⟩,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u1 Z398 1),(R Z5191 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u59 59),(R Z6218 u46 46),(R (R u27 (R Z1363 u25 25) 27) u59 59),(R (R u27 (R Z1363 u25 25) 27) u59 59)⟩,⟨(R u78 Z2389 78),Z7514,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3385⟩,⟨⟨(R u78 Z687 78),(R Z5550 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1734,(R Z6494 u30 30),Z1734,Z1734⟩,⟨(R Z2610 u122 122),(R (R Z7758 u30 30) u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3690⟩,⟨⟨Z899,(R Z5761 u106 106),Z899,Z899⟩,⟨(R Z1949 u46 46),Z6787,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2763 53),(R Z4276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4472,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z5781 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,Z6940,Z1982,Z1982⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z212 65),(R Z4724 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1179 87),(R Z6026 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2226 107),(R Z7282 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3206 u122 122)⟩,⟨⟨Z546,(R Z5376 u106 106),Z546,Z546⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6306,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u79 Z2442 79),(R Z7622 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3471⟩,⟨⟨(R u79 Z736 79),Z5662,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1814,Z6570,Z1814,Z1814⟩,⟨Z2679,(R Z7822 u64 64),Z2679,Z2679⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4544 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5836 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2026,(R Z7031 u46 46),Z2026,Z2026⟩,Z2895⟩,⟨⟨(R Z303 u15 15),Z5107,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1224,Z6094,Z1224,Z1224⟩,⟨Z2256,(R Z7397 u64 64),Z2256,Z2256⟩,Z3292⟩,⟨⟨(R u68 Z587 68),Z5408,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1545 78),Z6366,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2486,(R Z7681 u64 64),Z2486,Z2486⟩,Z3547⟩,⟨⟨(R u79 Z752 79),(R Z5702 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1857 68),(R Z6650 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2718 u124 124),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4584 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5857 u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2059,Z7109,Z2059,Z2059⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z353 4),(R Z5155 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R Z6168 u64 64),Z1326,Z1326⟩,⟨Z2334,Z7461,Z2334,Z2334⟩,Z3352⟩,⟨⟨(R u79 Z637 79),Z5535,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6442,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2505,(R Z7711 u64 64),Z2505,Z2505⟩,Z3637⟩,⟨⟨(R u1 Z814 1),Z5736,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),Z6702,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2745 117),Z4160⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4664 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,Z5958,Z1126,Z1126⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7191,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u65 Z422 65),(R Z5337 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z6238,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2401,(R Z7526 u30 30),Z2401,Z2401⟩,Z3413⟩,⟨⟨(R u78 Z691 78),Z5565,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1744,Z6510,Z1744,Z1744⟩,⟨Z2649,(R (R Z7764 u30 30) u46 46),Z2649,Z2649⟩,Z3725⟩,⟨⟨Z913,(R (R Z5765 u106 106) u124 124),Z913,Z913⟩,⟨Z1954,Z6823,Z1954,Z1954⟩,(R u117 Z2783 117),(R Z4302 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4503 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5785 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z6979,Z1995,Z1995⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨Z225,Z4731,Z225,Z225⟩,⟨(R u32 Z1193 32),Z6042,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u107 Z2233 107),(R Z7292 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3211⟩,⟨⟨(R u4 Z555 4),(R Z5380 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,Z6322,Z1478,Z1478⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z7645 u30 30),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,Z3489⟩,⟨⟨(R u79 Z740 79),(R (R Z5669 u106 106) u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1827 4),Z6602,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,(R Z7831 u64 64),Z2691,Z2691⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4560 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5840 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2030,Z7038,Z2030,Z2030⟩,Z2902⟩,⟨⟨(R u79 Z322 79),Z5127,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1271 121),Z6110,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2267 u43 43),(R Z7422 u64 64),(R Z2267 u43 43),(R Z2267 u43 43)⟩,(R Z3311 u124 124)⟩,⟨⟨Z599,Z5414,Z599,Z599⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6382,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2492,(R Z7687 u64 64),Z2492,Z2492⟩,Z3591⟩,⟨⟨(R u79 Z756 79),Z5707,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u68 Z1863 68),Z6666,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2728 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4626,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z5861 u124 124),Z1103,Z1103⟩,⟨Z2065,(R Z7127 u64 64),Z2065,Z2065⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z372 68),(R Z5175 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u122 122),Z6182,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2346,(R Z7473 u64 64),Z2346,Z2346⟩,Z3359⟩,⟨⟨(R u78 Z679 78),Z5541,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),Z6458,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7731 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩,⟨⟨(R u65 Z845 65),(R Z5740 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),Z6716,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2751 117),Z4184⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4672,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1160 87),Z5974,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2128 121),(R Z7226 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3072⟩,⟨⟨Z436,(R Z5353 u106 106),Z436,Z436⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z6254 u30 30),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2415,(R Z7551 u64 64),Z2415,Z2415⟩,Z3420⟩,⟨⟨(R u78 Z695 78),Z5573,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1763 u106 106),(R Z6530 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R Z7778 u46 46),Z2665,Z2665⟩,Z3732⟩,⟨⟨Z917,(R Z5769 u106 106),Z917,Z917⟩,⟨Z1963,(R (R Z6847 u30 30) u64 64),Z1963,Z1963⟩,(R u117 Z2787 117),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4515 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z5820 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,(R (R Z7000 u30 30) u64 64),Z2007,Z2007⟩,Z2859⟩,⟨⟨Z251,(R Z5078 u106 106),Z251,Z251⟩,⟨(R u32 Z1202 32),Z6058,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u107 Z2237 107),(R (R Z7361 u30 30) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u4 Z563 4),Z5395,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,Z6338,Z1499,Z1499⟩,⟨Z2461,(R Z7659 u64 64),Z2461,Z2461⟩,Z3498⟩,⟨⟨(R u79 Z744 79),(R Z5690 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1834 4),Z6618,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,(R (R Z7839 u46 46) u64 64),Z2696,Z2696⟩,Z3854⟩⟩,⟨⟨⟨Z88,(R Z4574 u106 106),Z88,Z88⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5846,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2041,Z7071,Z2041,Z2041⟩,Z2906⟩,⟨⟨(R u4 Z339 4),Z5136,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z6126,Z1288,Z1288⟩,⟨Z2295,Z7435,Z2295,Z2295⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5521,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6402,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2496,(R (R Z7693 u30 30) u46 46),Z2496,Z2496⟩,Z3596⟩,⟨⟨(R u32 Z778 32),(R Z5712 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u53 Z1874 53),Z6678,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2737 117),Z3885⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4638 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R Z5866 u124 124),Z1114,Z1114⟩,⟨Z2073,(R Z7144 u64 64),Z2073,Z2073⟩,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u68 Z379 68),Z5186,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1346 27),Z6202,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2382,(R Z7487 u64 64),Z2382,Z2382⟩,Z3376⟩,⟨⟨(R u78 Z683 78),(R Z5546 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1706,(R Z6478 u46 46),Z1706,Z1706⟩,⟨Z2602,(R (R Z7747 u30 30) u64 64),Z2602,Z2602⟩,Z3675⟩,⟨⟨Z885,Z5749,Z885,Z885⟩,⟨Z1937,Z6740,Z1937,Z1937⟩,(R u53 Z2756 53),Z4260⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4683 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1165 87),(R Z5990 u30 30),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u107 Z2217 107),Z7246,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z464,Z5361,Z464,Z464⟩,⟨(R (R Z1441 u91 91) u96 96),Z6274,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u107 Z2432 107),(R Z7566 u64 64),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3427⟩,⟨⟨(R u78 Z699 78),Z5582,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1787 u43 43),(R Z6546 u30 30),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2669,(R Z7795 u64 64),Z2669,Z2669⟩,Z3739⟩,⟨⟨Z970,(R Z5773 u106 106),Z970,Z970⟩,⟨Z1968,(R Z6868 u64 64),Z1968,Z1968⟩,Z2806,(R Z4384 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z5778 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1975,(R Z6883 u64 64),Z1975,Z1975⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z206 65),Z4704,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1176 87),Z6010,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2223 107),(R Z7264 u64 64),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3200⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z5372,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6294,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u107 Z2438 107),(R (R Z7596 u30 30) u64 64),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3445⟩,⟨⟨(R u79 Z733 79),Z5657,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u107 Z1799 107),(R Z6562 u30 30),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2674,(R Z7816 u64 64),Z2674,Z2674⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5832 u124 124),Z1023,Z1023⟩,⟨Z2021,(R Z7023 u46 46),Z2021,Z2021⟩,(R Z2884 u64 64)⟩,⟨⟨Z277,Z5087,Z277,Z277⟩,⟨(R u87 Z1215 87),Z6082,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2242,(R Z7391 u64 64),Z2242,Z2242⟩,Z3260⟩,⟨⟨(R u68 Z580 68),Z5404,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1536 78),Z6354,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2482,(R Z7672 u64 64),Z2482,Z2482⟩,Z3517⟩,⟨⟨(R u79 Z749 79),Z5698,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1851 68),(R Z6638 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,(R (R Z7850 u46 46) u64 64),Z2715,Z2715⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4581 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z5854 u124 124),Z1076,Z1076⟩,⟨Z2055,(R Z7091 u46 46),Z2055,Z2055⟩,Z2911⟩,⟨⟨(R u4 Z347 4),(R Z5150 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,(R Z6154 u46 46),Z1320,Z1320⟩,⟨Z2322,(R (R Z7452 u30 30) u64 64),Z2322,Z2322⟩,Z3339⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5530,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1612 32),Z6426,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2502,Z7702,Z2502,Z2502⟩,Z3620⟩,⟨⟨(R u79 Z791 79),(R Z5729 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u117 Z1903 117),(R Z6694 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2742 117),Z4136⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4648,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,Z5871,Z1121,Z1121⟩,⟨Z2080,(R Z7171 u64 64),Z2080,Z2080⟩,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u65 Z415 65),Z5192,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u59 59),Z6226,(R (R u27 (R Z1364 u25 25) 27) u59 59),(R (R u27 (R Z1364 u25 25) 27) u59 59)⟩,⟨(R u78 Z2390 78),(R Z7518 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3386⟩,⟨⟨(R u78 Z688 78),Z5560,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1735,Z6498,Z1735,Z1735⟩,⟨(R Z2611 u122 122),(R (R Z7759 u30 30) u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3691⟩,⟨⟨Z905,(R Z5762 u106 106),Z905,Z905⟩,⟨(R Z1950 u46 46),(R Z6792 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u117 Z2780 117),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4476 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5782 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R Z6945 u64 64),Z1984,Z1984⟩,(R u117 Z2835 117)⟩,⟨⟨(R u65 Z214 65),(R Z4726 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1180 87),(R Z6028 u64 64),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2228 107),(R Z7286 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u4 Z548 4),(R Z5377 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z6310 u30 30),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u79 Z2443 79),Z7638,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3472⟩,⟨⟨(R u79 Z737 79),(R Z5665 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1818,Z6574,Z1818,Z1818⟩,⟨Z2681,(R Z7826 u64 64),Z2681,Z2681⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4547,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z5837,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2027,(R (R Z7033 u46 46) u64 64),Z2027,Z2027⟩,Z2897⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z5112 u124 124),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1234 u96 96),(R Z6098 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2258,Z7412,Z2258,Z2258⟩,Z3293⟩,⟨⟨(R u68 Z589 68),(R Z5409 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1546 78),Z6370,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2488,(R Z7682 u46 46),Z2488,Z2488⟩,Z3550⟩,⟨⟨(R u79 Z753 79),Z5703,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1859 68),Z6654,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2721 53),Z3878⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4586 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1098 u30 30),Z5858,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2061,(R Z7117 u64 64),Z2061,Z2061⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z361 68),(R Z5156 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z6170,Z1328,Z1328⟩,⟨Z2342,Z7466,Z2342,Z2342⟩,Z3353⟩,⟨⟨(R u79 Z638 79),Z5538,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6446 u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2506,(R Z7717 u64 64),Z2506,Z2506⟩,Z3641⟩,⟨⟨(R u1 Z817 1),Z5737,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1911 117),(R Z6706 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2747 117),Z4175⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4665,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,Z5962,Z1127,Z1127⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7201 u64 64),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z424 65),Z5338,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1398 27),Z6242,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,(R (R Z7527 u30 30) u46 46),Z2403,Z2403⟩,Z3415⟩,⟨⟨(R u78 Z692 78),Z5568,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1760 u106 106),Z6514,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2660,Z2660⟩,Z3726⟩,⟨⟨Z914,(R Z5766 u106 106),Z914,Z914⟩,⟨Z1955,(R Z6828 u64 64),Z1955,Z1955⟩,(R u117 Z2784 117),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4504 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R Z5786 u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,(R Z6981 u64 64),Z1998,Z1998⟩,(R u117 Z2846 117)⟩,⟨⟨Z228,Z4732,Z228,Z228⟩,⟨(R u32 Z1196 32),Z6046,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u107 Z2234 107),(R Z7306 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z5381 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,Z6326,Z1495,Z1495⟩,⟨(R u79 Z2447 79),(R Z7646 u30 30),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3491⟩,⟨⟨(R u79 Z741 79),(R Z5670 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1828 4),Z6606,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2692,(R Z7832 u64 64),Z2692,Z2692⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4563 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z5842,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2032,Z7042,Z2032,Z2032⟩,Z2903⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z5128 u106 106),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1279 121),Z6114,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2273 107),Z7428,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z619,(R Z5415 u124 124),Z619,Z619⟩,⟨(R u32 Z1557 32),(R Z6386 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2493,(R Z7688 u30 30),Z2493,Z2493⟩,Z3593⟩,⟨⟨(R u79 Z757 79),(R Z5709 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1864 68),(R Z6670 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2729 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4628,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R Z5863 u124 124),Z1104,Z1104⟩,⟨Z2066,(R (R Z7133 u30 30) u46 46),Z2066,Z2066⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z373 68),Z5176,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1338 u122 122),Z6186,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2347,(R Z7478 u64 64),Z2347,Z2347⟩,Z3372⟩,⟨⟨(R u78 Z680 78),(R Z5543 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),Z6462,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3649⟩,⟨⟨(R u65 Z851 65),Z5746,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6725,Z1919,Z1919⟩,(R u117 Z2752 117),Z4186⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4674,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1161 87),Z5978,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2151,Z7227,Z2151,Z2151⟩,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z440,Z5356,Z440,Z440⟩,⟨(R u32 Z1405 32),Z6258,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u107 Z2428 107),(R Z7556 u64 64),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3422⟩,⟨⟨(R u78 Z696 78),Z5576,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1764 u106 106),(R Z6534 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z7786 u64 64),Z2666,Z2666⟩,Z3733⟩,⟨⟨(R Z940 u23 23),(R Z5770 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1964,(R Z6852 u46 46),Z1964,Z1964⟩,(R u117 Z2788 117),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4516 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z5821,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2008,(R Z7005 u46 46),Z2008,Z2008⟩,Z2878⟩,⟨⟨(R Z254 u14 14),Z5080,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1205 u23 23),(R Z6062 u30 30),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u107 Z2238 107),(R Z7369 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u4 Z564 4),Z5397,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1532 78),Z6342,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2463,Z7662,Z2463,Z2463⟩,Z3500⟩,⟨⟨(R u79 Z745 79),Z5692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1836 4),Z6622,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,(R Z7841 u64 64),Z2704,Z2704⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4576 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5848,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2042,Z7077,Z2042,Z2042⟩,Z2907⟩,⟨⟨(R u4 Z340 4),Z5141,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z6130 u30 30),Z1302,Z1302⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7439,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5522 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u87 Z1594 87),Z6406,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2497,(R (R Z7696 u30 30) u64 64),Z2497,Z2497⟩,Z3613⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5713 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u53 Z1879 53),Z6682,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2738 117),Z3886⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4640 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R Z5867 u124 124),Z1116,Z1116⟩,⟨Z2076,(R Z7157 u64 64),Z2076,Z2076⟩,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z387,(R Z5187 u124 124),Z387,Z387⟩,⟨(R u27 Z1347 27),Z6206,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u78 Z2383 78),(R Z7488 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3380⟩,⟨⟨(R u78 Z684 78),(R Z5547 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1712,Z6486,Z1712,Z1712⟩,⟨(R Z2607 u122 122),(R (R Z7750 u30 30) u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3680⟩,⟨⟨Z887,(R Z5750 u124 124),Z887,Z887⟩,⟨Z1943,(R Z6747 u64 64),Z1943,Z1943⟩,(R u53 Z2757 53),Z4266⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4690,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1167 87),Z5994,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u107 Z2219 107),(R Z7247 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z466 u14 14),Z5366,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6278 u46 46),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u107 Z2433 107),Z7567,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3428⟩,⟨⟨(R u78 Z700 78),Z5583,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1788,(R Z6550 u30 30),Z1788,Z1788⟩,⟨Z2670,(R Z7802 u64 64),Z2670,Z2670⟩,Z3741⟩,⟨⟨(R u4 Z973 4),(R Z5774 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1971,(R Z6873 u64 64),Z1971,Z1971⟩,(R u53 Z2807 53),Z4392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26236 ok26236)
