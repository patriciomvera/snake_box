import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31653 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 1144040760732860460) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 1022401787338113038) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 1044916484390223892) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 8265123228703135580212) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939791) (lf 1022435873407041568) (lf 14966939791) (lf 14966939791)) (node (lf 16040911023) (lf 1044957169676255258) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1035940073541779532) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 8265105227498765598796) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 124809469526084) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 8560262118987189125158) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 1135039055815114757) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 1080983764853358682) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621479638) (lf 720654009731645454) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326229) (lf 990906280519008326) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 837765194913890350) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 1022405086275698708) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 720658407778156566) (lf 893003) (lf 893003))) (node (node (lf 11476885643) (lf 1008900883457245228) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 1080962874669400116) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 1022413883576811558) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057660081) (lf 7969849211738563002400) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838675991) (lf 1080981567373705302) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 1035940071327170636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1044959922616074328) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 990910677089189936) (lf 1007707) (lf 1007707))) (node (node (lf 4228079639) (lf 139654889177095) (lf 4228079639) (lf 4228079639)) (node (lf 12819308721) (lf 1035951067651424352) (lf 12819308721) (lf 12819308721)) (node (lf 15101305041) (lf 7305739393590442262542) (lf 15101305041) (lf 15101305041)) (lf 3211559))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 8855446057362144362542) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1022407285433204758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958059) (lf 972859988790181910) (lf 1958059) (lf 1958059))) (node (node (lf 3154255887) (lf 1080959577006932014) (lf 3154255887) (lf 3154255887)) (node (lf 11216124826914660876304) (lf 8855401027962940342330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579089) (lf 138003608895536) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 999895885305741348) (lf 2023669) (lf 2023669))) (node (node (lf 5973155865) (lf 123152013983751) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675349635222) (lf 981902373222563926) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1558312547387064394) (lf 999895883695128588) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114587327) (lf 8560262128882793775160) (lf 17114587327) (lf 17114587327))) (node (node (lf 87650737709102135901454371) (lf 8043618180232095678508) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 138546787582052) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 8560226076996030562318) (lf 57731139018789) (lf 57731139018789)) (lf 3195187))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 7896044232040197341236) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 972862188551864346) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 720660606801412122) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 1135006070465789959) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 1035930175722520634) (lf 3959840803) (lf 3959840803)) (node (lf 5973368853) (lf 16846127164) (lf 5973368853) (lf 5973368853)) (node (lf 8389599349) (lf 999917875538624548) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707987) (lf 131948912345095) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399027) (lf 1035945570093285462) (lf 34638710399027) (lf 34638710399027)) (node (lf 139103053766861) (lf 6124994650483552600078) (lf 139103053766861) (lf 139103053766861)) (node (lf 3383707) (lf 7969930293024530235454) (lf 3383707) (lf 3383707))) (node (node (lf 774711505958748292) (lf 981879284820557868) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14430052551) (lf 1022405085738827788) (lf 14430052551) (lf 14430052551)) (node (lf 8781695141208057757862) (lf 990882087907393556) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195197)))) (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 139649520435244) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1022413881966198798) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 990910675210141716) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 1144034164199866420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845455) (lf 1044959918857977888) (lf 16040845455) (lf 16040845455)) (node (lf 1974385) (lf 7010555469509138186272) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1135019265209892940) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 9298122895628379537484) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 124809335324742) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 8560118009296671146032) (lf 2023655) (lf 2023655))) (node (node (lf 87971266199692) (lf 139654083772421) (lf 87971266199692) (lf 87971266199692)) (node (lf 1423205656064065580) (lf 9298194960918998990938) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 193520556769312) (lf 990879888481452046) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359007) (lf 1044956073788506192) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 1144016571610906670) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 1022418280415428628) (lf 1679563) (lf 1679563)) (node (lf 811083) (lf 990879889018322966) (lf 811083) (lf 811083))) (node (node (lf 9887652990688889487364) (lf 1080958477495304236) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 139650057306164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206733) (lf 1022425978204897318) (lf 15101206733) (lf 15101206733)) (node (lf 16174948529) (lf 990906277968871456) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429642899) (lf 1135024762768031830) (lf 14429642899) (lf 14429642899)) (node (lf 12819308711) (lf 139651667755084) (lf 12819308711) (lf 12819308711)) (node (lf 8120901705) (lf 127558584352872) (lf 8120901705) (lf 8120901705)) (node (lf 2056411) (lf 936849882932019256) (lf 2056411) (lf 2056411))) (node (node (lf 1288063580436086798) (lf 7527082324569524437036) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1564849) (lf 9298240000213807661152) (lf 1564849) (lf 1564849)) (node (lf 123709622460577) (lf 855761998687207438) (lf 123709622460577) (lf 123709622460577)) (lf 3440941))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1035923578652753966) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1022431474689376278) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 990896381692985366) (lf 2056363) (lf 2056363))) (node (node (lf 783705509597364358) (lf 139649654046725) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702673) (lf 8265123232001670463546) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1022425979412856888) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 7674674287159932289060) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 1080987063388209159) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119897) (lf 9298140915524447191126) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610379350227) (lf 122055186415628) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089201) (lf 120959030247484) (lf 2089201) (lf 2089201))) (node (node (lf 12013887651) (lf 9297996777246626889772) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1144046262183395430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 122060555796494) (lf 1892455) (lf 1892455)) (lf 3473717))) (node (node (node (lf 598057) (lf 3391859) (lf 598057) (lf 598057)) (node (lf 130304007577765) (lf 837768494790950964) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 124809469181978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 999887088541499418) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 963872583764852794) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 139650459795514) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257321074708) (lf 1022424880303865918) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8389566565) (lf 8560081975002093977638) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 138547391594596) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9298239994716249522262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 7305586271203111387150) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 990910678028714046) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 8486511174787770613804) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 1022418279878557708) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 792714902304587796) (lf 62129454243941) (lf 62129454243941)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 8855247898978539700270) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 131957033582760) (lf 1044956069761974292) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510351) (lf 1144037462734798900) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 124805576097828) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312605488510795824) (lf 999895885037305888) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 139651667558407) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 981896877006602316) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 124809335406672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 990896383437815856) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120957017686156) (lf 138547391594616) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819325103) (lf 1144046261378089050) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 7305649321597894688782) (lf 15101321437) (lf 15101321437)) (node (lf 3277089) (lf 127558248792168) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 8855401021365870575662) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 1022431474555158548) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 7969741119849947774998) (lf 1958125) (lf 1958125))) (node (node (lf 11610988683) (lf 1135001673023848492) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 8486421110491804434490) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 1044959919260631078) (lf 16174948553) (lf 16174948553)) (node (lf 958515) (lf 8560262115688654241824) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 1080983766396960858) (lf 2214797335) (lf 2214797335)) (node (lf 12819259543) (lf 1144040762880344140) (lf 12819259543) (lf 12819259543)) (node (lf 123709622509769) (lf 639588116927201292) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347516) (lf 1044936275599523896) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 810742497637990444) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515681) (lf 1144052858850607200) (lf 1515681) (lf 1515681)) (node (lf 1859683) (lf 7969849201842958352398) (lf 1859683) (lf 1859683)) (lf 3408175))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 9298194936729743179822) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 138003608682518) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 999907978994302998) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 1008905281503756340) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 981886981401952314) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 124809469427768) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 882795691481989156) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 1135030260326170720) (lf 12416458905) (lf 12416458905)) (node (lf 1515701) (lf 8855446079352376918102) (lf 1515701) (lf 1515701)) (node (lf 122610245001371) (lf 8560172032700990390284) (lf 122610245001371) (lf 122610245001371)) (node (lf 1974497) (lf 122059749982268) (lf 1974497) (lf 1974497))) (node (node (lf 55528357437477) (lf 963864884968865836) (lf 55528357437477) (lf 55528357437477)) (node (lf 112163408068740) (lf 1135039055815180400) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798886) (lf 7969714097152671875092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227961))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 918833288083767348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027415695) (lf 1022408385615937568) (lf 14027415695) (lf 14027415695)) (node (lf 7584211047) (lf 972862187813437466) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 102263507845178) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1144040761672384570) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1022435875420307518) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 120957419618342) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868939) (lf 17046757476) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 1144052858179518550) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 999881590177972238) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 1044956072580546622) (lf 3244301) (lf 3244301))) (node (node (lf 10847144904496058220550) (lf 1144037462197927980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 1022431474018287628) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 7969822183543728963604) (lf 66528037642343) (lf 66528037642343)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 7527109347266800336942) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 124809469083662) (lf 15638143177) (lf 15638143177)) (node (lf 131957033337000) (lf 7969687076654419230742) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 13624254603) (lf 837764092583575559) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 139650057142324) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 1022435873675477028) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 972865486348320800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147925139) (lf 1035945570965700694) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 8855446073854818779212) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 124809335472216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 8560172052492199690288) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214780943) (lf 17046634503) (lf 2214780943) (lf 2214780943)) (node (lf 17114325167) (lf 123153356193888) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 7674638246268285353998) (lf 123710025179297) (lf 123710025179297)) (lf 3227941))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 8265123225404600696878) (lf 3959775243) (lf 3959775243)) (node (lf 14698504331) (lf 138003608666132) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 999895884366217238) (lf 1941675) (lf 1941675))) (node (node (lf 13758505101) (lf 139649519812615) (lf 13758505101) (lf 13758505101)) (node (lf 62125695672337) (lf 1144026468021010490) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 1022431476434206768) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 7969741127546529169444) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 139652607197189) (lf 3825410069) (lf 3825410069)) (node (lf 16577454231) (lf 1135019264605880396) (lf 16577454231) (lf 16577454231)) (node (lf 119311374549144) (lf 7674584201973245181964) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980549853) (lf 990899682509619256) (lf 16980549853) (lf 16980549853))) (node (node (lf 1843361) (lf 9297969755648862617644) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 139653412601956) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 8560172033800502018062) (lf 1892579) (lf 1892579)) (lf 3211569))) (node (node (node (lf 204807) (lf 3285391) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 1144046258425298990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 1022408385213284378) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 990910675344359446) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 98964972961844) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 8855446063959214129210) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569923) (lf 124808529051708) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 122056797028388) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 126452763508836) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 1035945568885309526) (lf 1515673) (lf 1515673)) (node (lf 9224362949183415074970) (lf 990873291411587086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 127558113624124) (lf 3260675) (lf 3260675))) (node (node (lf 99517145063587) (lf 1144031964639707180) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687883331) (lf 1022395190134030348) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 738671706776043540) (lf 128108608413863) (lf 128108608413863)) (lf 3440955))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 1062946280693858444) (lf 8855401024664405458996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966988943) (lf 1022421579755667488) (lf 14966988943) (lf 14966988943)) (node (lf 1974511) (lf 999913476820959258) (lf 1974511) (lf 1974511))) (node (node (lf 1812127763) (lf 963882479503720524) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1135009369001230394) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 1022425980218163268) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 7969930279830390702118) (lf 2023543) (lf 2023543))) (node (node (lf 14832378011) (lf 139653412601861) (lf 14832378011) (lf 14832378011)) (node (lf 1126002723126591642) (lf 1008926171352268890) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070935) (lf 990876589946519566) (lf 14967070935) (lf 14967070935)) (node (lf 3195157) (lf 8560262135479863541828) (lf 3195157) (lf 3195157))) (node (node (lf 15503532199) (lf 1135001672419672108) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 138003608600588) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 936830091722719252) (lf 66527500754985) (lf 66527500754985)) (lf 3342663))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 1080958476622889004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1022405085873045518) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 7969849205141493235732) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1384601) (lf 3375485) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 8855419039062914973748) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845511) (lf 124809335013408) (lf 16040845511) (lf 16040845511)) (node (lf 2089199) (lf 7010501426313609642016) (lf 2089199) (lf 2089199))) (node (node (lf 14161191059) (lf 1080976068271767559) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 8486466156383682871372) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 1044959921273897028) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 828759092486406192) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832378005) (lf 1135039056419192944) (lf 14832378005) (lf 14832378005)) (node (lf 68723570810925) (lf 119854821310554) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 7010483402019495477262) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 990910679236673616) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 8855274920576303972398) (lf 11879653541) (lf 11879653541)) (node (lf 5167996939) (lf 1022407285298987028) (lf 5167996939) (lf 5167996939)) (node (lf 892971) (lf 7010483406417541988374) (lf 892971) (lf 892971))) (node (node (lf 13624369291) (lf 94564711235591) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 9298239976024551850036) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716473473078722576) (lf 1022418281623388198) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175145169) (lf 990896382364074016) (lf 16175145169) (lf 16175145169))) (node (node (lf 5838659603) (lf 117655797940229) (lf 5838659603) (lf 5838659603)) (node (lf 1098977826827436180) (lf 1080976068271964236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348761) (lf 15235530972) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 999917876343930928) (lf 1007675) (lf 1007675))) (node (node (lf 4228079631) (lf 139654889267324) (lf 4228079631) (lf 4228079631)) (node (lf 12819308705) (lf 9298194964217533874272) (lf 12819308705) (lf 12819308705)) (node (lf 123709890896033) (lf 7969822180245194080270) (lf 123709890896033) (lf 123709890896033)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 1008901982096457774) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 124804636573718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859787) (lf 122055857504278) (lf 1859787) (lf 1859787))) (node (node (lf 3154239499) (lf 95666438078510) (lf 3154239499) (lf 3154239499)) (node (lf 11879702701) (lf 963872582892437562) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353737) (lf 1044959919931719728) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056437) (lf 8560081973902582349860) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 123154362826848) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287171734) (lf 8486484176279750525014) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1558312547387064346) (lf 7231952416195958210572) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 9408965512754617893054) (lf 122060556140600) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 8264979109117012951084) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 17046634596) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076773038304280644) (lf 990910674807488526) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277107))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 8043618184630142189620) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1022435873004388378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 7010483408616565243930) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 139650057412660) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 1080966172667314234) (lf 3959840787) (lf 3959840787)) (node (lf 5570600981) (lf 15235530812) (lf 5570600981) (lf 5570600981)) (node (lf 8121131109) (lf 122060555976740) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738707979) (lf 131950455947364) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399003) (lf 9298194958719975735382) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853197) (lf 6493929531958414721038) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 990906279982137406) (lf 3178761) (lf 3178761))) (node (node (lf 810740302977712260) (lf 9298140892434703007788) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15503794375) (lf 1022407284762116108) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 999889287162134548) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244349)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 1144052855360946220) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1022418280012775438) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205353373736) (lf 999917874464882708) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 91277957880799342247591950) (lf 8855446060660679245876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978771065159878) (lf 1022408385884373028) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129454063665) (lf 7674638256163890004000) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 1135019265344110668) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 1144031966787190860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 124809469542470) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 972874282441343024) (lf 2023639) (lf 2023639))) (node (node (lf 120957017735316) (lf 139654083944560) (lf 120957017735316) (lf 120957017735316)) (node (lf 1564735) (lf 1144040763819868250) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 999887087736193038) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522847) (lf 122060556402776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 8043699246124900122670) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 124804502355988) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 999887088273063958) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 1080958476085460999) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 1144052855897817140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 1022431475763118118) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 999913477223612448) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 139652338728967) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819308695) (lf 8855473095452583051340) (lf 12819308695) (lf 12819308695)) (node (lf 8120901657) (lf 5903597691702104670220) (lf 8120901657) (lf 8120901657)) (node (lf 2056379) (lf 972878680487854136) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 7896017206044386557996) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 1144046261780742240) (lf 1564833) (lf 1564833)) (node (lf 15101272225) (lf 120955809005582) (lf 15101272225) (lf 15101272225)) (lf 3457325))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 1080959575597547566) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1022435872735952918) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 999903580947726358) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 139649654759470) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 981886980059775034) (lf 16174686383) (lf 16174686383)) (node (lf 712787) (lf 1022431476971077688) (lf 712787) (lf 712787)) (node (lf 2056439) (lf 990893084097576996) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 1080987064931844192) (lf 10805780629) (lf 10805780629)) (node (lf 1405154423310975000) (lf 1144034166481567830) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610379350171) (lf 990896381021896716) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089185) (lf 122058541875260) (lf 2089185) (lf 2089185))) (node (node (lf 8338730055520019054755) (lf 1144016571476688940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 1135033558257041510) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427989127207) (lf 1044957168870948878) (lf 65427989127207) (lf 65427989127207)) (lf 3522869))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 9297996781644673400884) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 138003608715290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 999895884634652698) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 963872580610506759) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 8855473085556978401338) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650886631444) (lf 1022425979815510078) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 1024117) (lf 7969822193439333613606) (lf 1024117) (lf 1024117))) (node (node (lf 14698111115) (lf 17046470661) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 1144046261109653590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 7674521152677973508110) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 999917877283455038) (lf 3293449) (lf 3293449))) (node (node (lf 56628003282983) (lf 8855446056262632734764) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 124803965485068) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 990888684977258516) (lf 66527500755045) (lf 66527500755045)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 810743598491795502) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 5903651740395191353366) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9597722763) (lf 17046757381) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 1035926877187637300) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065127054) (lf 1022424878559035428) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194321) (lf 7969822190140798730272) (lf 16175194321) (lf 16175194321))) (node (node (lf 3556941843) (lf 139651668041804) (lf 3556941843) (lf 3556941843)) (node (lf 99517816152213) (lf 9298140910026889052236) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 124809469624400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 999903582692556848) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214813719) (lf 138547525812344) (lf 2214813719) (lf 2214813719)) (node (lf 17114325179) (lf 1135026961187274842) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 7305658328797149446158) (lf 123710025212065) (lf 123710025212065)) (lf 3359011))) (node (node (node (lf 106501) (lf 3473761) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 963865985822670894) (lf 3959791659) (lf 3959791659)) (node (lf 1794251) (lf 1022435872601735188) (lf 1794251) (lf 1794251)) (node (lf 1941731) (lf 999890386807996438) (lf 1941731) (lf 1941731))) (node (node (lf 13758472331) (lf 1135001672419213319) (lf 13758472331) (lf 13758472331)) (node (lf 26941189365801) (lf 8855355991966666555450) (lf 26941189365801) (lf 26941189365801)) (node (lf 16175079633) (lf 1022418282294476848) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 122060555943968) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 119855693889626) (lf 3825410071) (lf 3825410071)) (node (lf 12013854871) (lf 1080976068808933452) (lf 12013854871) (lf 12013854871)) (node (lf 123159866687688) (lf 999881590043754508) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711436586065756220) (lf 7969849224932702535736) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1319065) (lf 8486313016404165951532) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 1080990361923141732) (lf 1450145) (lf 1450145)) (node (lf 827491) (lf 990896381156114446) (lf 827491) (lf 827491)) (lf 3440943))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1144040760867078190) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1044959918186889238) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 7969930271034297679894) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 98964972798004) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 9298140900131284402234) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 138003608961080) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 936838887815741476) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 1135030260460388448) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 1008923972329013334) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 990910674673270796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139654890127584) (lf 120960775290940) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 55528894308389) (lf 8855401020266358947884) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163609419908) (lf 139654083838064) (lf 112163609419908) (lf 112163609419908)) (node (lf 108202919607636519910162470) (lf 990879888884105236) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3277113))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 9298077846437966217268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988999) (lf 1022413883174158368) (lf 14966988999) (lf 14966988999)) (node (lf 7584210991) (lf 7969849208440028119066) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 1135009369605242938) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1080966173204283450) (lf 1466515) (lf 1466515)) (node (lf 48934106587207) (lf 124809469476926) (lf 48934106587207) (lf 48934106587207)) (node (lf 958517) (lf 999903582021468198) (lf 958517) (lf 958517))) (node (node (lf 981886983751221386) (lf 1080990363332509798) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126004372998078634) (lf 1008926170010091610) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321431) (lf 5903651735997144842254) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 1044957172092174398) (lf 3293453) (lf 3293453))) (node (node (lf 10847144907794660253702) (lf 1035922479141126188) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4899528773) (lf 1022435872064864268) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 990893083023835156) (lf 62129454243913) (lf 62129454243913)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 7896044228741662457902) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 138003608616974) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909421) (lf 990876590483390486) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 918828887084204039) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904807) (lf 8855473082258443518004) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192781) (lf 124809335046180) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 120957016965152) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147957909) (lf 1035945571099918422) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 1008918474770874444) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 122060287008856) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 8560181059691454447664) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228128791) (lf 17046757496) (lf 4228128791) (lf 4228128791)) (node (lf 17114325179) (lf 1135030259721994336) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 7969786151448175050766) (lf 15101321425) (lf 15101321425)) (lf 3260709))) (node (node (node (lf 1155205) (lf 3391845) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 981880384332185646) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 990893083158052886) (lf 1958115) (lf 1958115))) (node (node (lf 13758734477) (lf 139649520558124) (lf 13758734477) (lf 13758734477)) (node (lf 11215841098488869093392) (lf 8043744288718243676218) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579145) (lf 1022435874480783408) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 6789194542823244169252) (lf 811059) (lf 811059))) (node (node (lf 5972893717) (lf 139652607549530) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 139651667918924) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008925627905540248) (lf 7969732107153134878732) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 7969885253729721565240) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 1144013272941756460) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 131949449314404) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7969885230639977381902) (lf 1859779) (lf 1859779)) (lf 3244337))) (node (node (node (lf 335879) (lf 3375473) (lf 335879) (lf 335879)) (node (lf 90673421184014633310388236) (lf 1135002771931463726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 124804905009178) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 999917874599100438) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 98965107179572) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1008908579166224442) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 118753900298300) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7969849213937586257956) (lf 1728691) (lf 1728691))) (node (node (lf 6107127827) (lf 126452897726564) (lf 6107127827) (lf 6107127827)) (node (lf 12416622761) (lf 117655798054998) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 999880490666328078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 127558247841852) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499043) (lf 8265123224305089069100) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027664485213765386246) (lf 1022398488668962828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131407143297191) (lf 7010501419716539875348) (lf 131407143297191) (lf 131407143297191)) (lf 3473723))) (node (node (node (lf 1646725) (lf 3473785) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 963869284357554228) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 1022424878290599968) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 999917874867535898) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422773267) (lf 981896874993221639) (lf 3422773267) (lf 3422773267)) (node (lf 31339638579221) (lf 139650459959354) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511405016791359471638) (lf 1022431477776384068) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 990906278371524646) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 139653412855910) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 9298167939321234718810) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612375) (lf 999883789201260558) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 122060556238916) (lf 3227925) (lf 3227925))) (node (node (lf 11745419427) (lf 139649520271404) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 1044959917515800588) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 972858889278554132) (lf 66528037642341) (lf 66528037642341)) (lf 3375437))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 1144046258291081260) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1022407284896333838) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 999903580813508628) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646745) (lf 3391869) (lf 1646745) (lf 1646745)) (node (lf 25841409253391) (lf 981883682867068980) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966907023) (lf 124809469231136) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 6494001599448057430048) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1080976069815566412) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 8855401037858544992332) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 1022431477910601798) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089207) (lf 7969822198936891752496) (lf 2089207) (lf 2089207))) (node (node (lf 14832377997) (lf 1135039055815114759) (lf 14832377997) (lf 14832377997)) (node (lf 1423171021246464044) (lf 139652607279194) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 7674566188674247294990) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 8560262142076933308496) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 837765196256067630) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 1022408384810631188) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 7674566193072293806102) (lf 909411) (lf 909411))) (node (node (lf 7453250302387237781643) (lf 1035922479140667399) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1144046258827952180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461164236816) (lf 124805710315558) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145137) (lf 999903581618815008) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256777027746147745798) (lf 117655797940231) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098979476296204436) (lf 112158239916108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120967257) (lf 16846143708) (lf 8120967257) (lf 8120967257)) (node (lf 2072827) (lf 122060556075056) (lf 2072827) (lf 2072827))) (node (node (lf 4228046863) (lf 783720901215895596) (lf 4228046863) (lf 4228046863)) (node (lf 1564857) (lf 1144040764222521440) (lf 1564857) (lf 1564857)) (node (lf 15101304993) (lf 990893082621181966) (lf 15101304993) (lf 15101304993)) (lf 3309863))) (node (node (node (lf 122887) (lf 3359079) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 9298167915131978907694) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 1022424877619511318) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 7674701301061115166742) (lf 1859755) (lf 1859755))) (node (node (lf 11745239183) (lf 1135002772535476270) (lf 11745239183) (lf 11745239183)) (node (lf 132503030849709) (lf 9298122885732774887482) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 124806918275128) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007267) (lf 828752495416639524) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 1035951066443415559) (lf 10805780631) (lf 10805780631)) (node (lf 1107989973884518550) (lf 8855419057754612645974) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1558312547386998810) (lf 855760899175579660) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17114833137) (lf 1044956072177893432) (lf 17114833137) (lf 17114833137))) (node (node (lf 11476967587) (lf 8855274919476792344620) (lf 11476967587) (lf 11476967587)) (node (lf 6778593349) (lf 139654889177188) (lf 6778593349) (lf 6778593349)) (node (lf 107598678076773038304280612) (lf 999917874062229518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413))) (node (node (node (lf 335897) (lf 3539313) (lf 335897) (lf 335897)) (node (lf 95119232770189) (lf 8264979113515059462196) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 124809334964250) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 7969714100451206758426) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456911) (lf 918836583665713159) (lf 11879456911) (lf 11879456911)) (node (lf 11289668610479358230546) (lf 102262635266106) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5973254165) (lf 16846143548) (lf 5973254165) (lf 5973254165)) (node (lf 991349) (lf 1044956070835716132) (lf 991349) (lf 991349))) (node (node (lf 12550627475) (lf 8053882887) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115739) (lf 1144040763551432790) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980353243) (lf 675618013457858574) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 999913479236878398) (lf 3211529) (lf 3211529))) (node (node (lf 810742502000967812) (lf 1144034163662995500) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 1022408384273760268) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 990883187419037716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277117)))) (node (node (node (node (lf 286731) (lf 3473749) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 6862999539014284247086) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 124804099702798) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 8560262109091584475156) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 1008905280631341108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999913480043151502) (lf 1022413883442593828) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510992464) (lf 7969786161343779700768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 139651667558405) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 8265123241897275113548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 1044959921408114758) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295513) (lf 120958090706992) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120957017735308) (lf 139654083772423) (lf 120957017735308) (lf 120957017735308)) (node (lf 4228341807) (lf 1080983765390327898) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 738668408241160206) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 1044956074325377112) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 9298077843139431333934) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1022421578950361108) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 7010501420816051503126) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 94566926450732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 8043699252721969889338) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 1022435873809694758) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 990910676015448096) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 139652339130454) (lf 1253401) (lf 1253401)) (node (lf 12416508055) (lf 1035940072535146572) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769369) (lf 6051171644292049518604) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 120958627577912) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 8043591158634331406380) (lf 6509830169) (lf 6509830169)) (node (lf 12416589985) (lf 1135030259722158176) (lf 12416589985) (lf 12416589985)) (node (lf 15101206689) (lf 122055320633358) (lf 15101206689) (lf 15101206689)) (lf 3522861))) (node (node (node (lf 1171591) (lf 3211625) (lf 1171591) (lf 1171591)) (node (lf 6862972516324592599178) (lf 1135002771931299886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 124809334931478) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 999906879482658838) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 139649654775854) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 8486484160886587736122) (lf 11879686313) (lf 11879686313)) (node (lf 745555) (lf 1022435875017654328) (lf 745555) (lf 745555)) (node (lf 2023651) (lf 8560118002699601379364) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 123154228772960) (lf 12416393365) (lf 12416393365)) (node (lf 1405189058262794264) (lf 1008923970986836054) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 121510733373595) (lf 999903580276637708) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072817) (lf 120959432949820) (lf 2072817) (lf 2072817))) (node (node (lf 1351717) (lf 9298077842039919706156) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 139653412749414) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 999881590580625428) (lf 57731273252903) (lf 57731273252903)) (lf 3178809))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 1144016572013559860) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1044959918455324698) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 855768595756974106) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 1080966174076698682) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1035930176930496570) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650483863572) (lf 1022431477373730878) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8389566517) (lf 990893084231794726) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698373275) (lf 17046741092) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 1135024762164019286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1135030266232520908) (lf 7969669057857863204878) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326217) (lf 8560262132181328658494) (lf 3326217) (lf 3326217))) (node (node (lf 56628003266595) (lf 1008900882584829996) (lf 56628003266595) (lf 56628003266595)) (node (lf 15503909063) (lf 1022421578413490188) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498697) (lf 7010591491709087449108) (lf 57731273498697) (lf 57731273498697)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 9297969756748374245422) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (node (lf 128108541313192) (lf 693636810013884438) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403029131) (lf 783720902088310828) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 1080962874132430900) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 1022425978070679588) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194289) (lf 999900283083882528) (lf 16175194289) (lf 16175194289))) (node (node (lf 3556974613) (lf 1008923973335646294) (lf 3556974613) (lf 3556974613)) (node (lf 101716973625493) (lf 1144034165810479180) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 138003609157712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 7305793455477668479024) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214813711) (lf 17046634501) (lf 2214813711) (lf 2214813711)) (node (lf 1564847) (lf 139652607443034) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 7969741115451901263886) (lf 123710025179345) (lf 123710025179345)) (lf 3178789))) (node (node (node (lf 172037) (lf 3490145) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 9298122879135705120814) (lf 3959808043) (lf 3959808043)) (node (lf 1663115) (lf 124809334915092) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 7010555464011580047382) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835723) (lf 139649519812613) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 918836586618650682) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206673) (lf 124806381404208) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 1044956070567280672) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 119855828107354) (lf 5972893719) (lf 5972893719)) (node (lf 12819161239) (lf 9298239989218691383372) (lf 12819161239) (lf 12819161239)) (node (lf 1008925627905540248) (lf 6493974566855176880140) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 990896383974686776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813465) (lf 8855247897879028072492) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 126451891093604) (lf 104465954111648) (lf 104465954111648)) (node (lf 843875) (lf 999903580410855438) (lf 843875) (lf 843875)) (lf 3457327))) (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 33538393350157) (lf 1080959576134516782) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 1022405086678351898) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 990906277297782806) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 1080962875541815348) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 1144034164602519610) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 1044959920468590648) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 972867685371576356) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 139653010202720) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 9298167937122211463254) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 999917873928011788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 122060286918716) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 963864886311043116) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1144052859924349040) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 999887088138846228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309881))) (node (node (node (lf 1187973) (lf 3408249) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907596) (lf 1144026467618357300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027382927) (lf 1022418281220735008) (lf 14027382927) (lf 14027382927)) (node (lf 7449927727) (lf 990896381961420826) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 139650460065850) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9298239979323086733370) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 138003609010238) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 7969876236634862157862) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805797013) (lf 1080990363466727526) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998078618) (lf 8486511200076538052698) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 7010456380421731205134) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 990910678431367236) (lf 3326221) (lf 3326221))) (node (node (lf 11342766243) (lf 1080958476085919788) (lf 11342766243) (lf 11342766243)) (node (lf 5436416071) (lf 124809334849548) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 8560117993903508357140) (lf 62129454243881) (lf 62129454243881)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 8043618181331607306286) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1044959917650018318) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 999883789738131478) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 963864887183458348) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1035926878395613236) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 124809469263908) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177937) (lf 122056528592928) (lf 16175177937) (lf 16175177937))) (node (node (lf 810731505810817156) (lf 1080981567239487574) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 9298167931624653324364) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288983) (lf 124809469689944) (lf 6510288983) (lf 6510288983)) (node (lf 13872496542763149099064) (lf 990906279042613296) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4228128783) (lf 139654889177093) (lf 4228128783) (lf 4228128783)) (node (lf 140200551866543) (lf 139653009932384) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305049) (lf 990888684574605326) (lf 15101305049) (lf 15101305049)) (lf 3309861))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 9298140893534214635566) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 1022401787874983958) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056431) (lf 999900282412793878) (lf 2056431) (lf 2056431))) (node (node (lf 7527046280383705464964) (lf 963865986695086126) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 8265105217603160948794) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353741) (lf 124809335144496) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 792723698397610020) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 139652607197191) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270054) (lf 1144052857508429900) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123159866572952) (lf 999889286625263628) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783967) (lf 990910677626060856) (lf 17114783967) (lf 17114783967))) (node (node (lf 2617548835) (lf 7527109346167288709164) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1135039055815114852) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 8560181040999756775438) (lf 1859747) (lf 1859747)) (lf 3260721))) (node (node (node (lf 598023) (lf 3408241) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651596) (lf 139649654652974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1022424877887946778) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 122060555862038) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 1135006070465789957) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 9298167921729048674362) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 124809065988156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 990896382632509476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6107127819) (lf 131948912345093) (lf 6107127819) (lf 6107127819)) (node (lf 12416622745) (lf 1135024762163855446) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977997) (lf 5682272792713718054926) (lf 123709890977997) (lf 123709890977997)) (node (lf 3416479) (lf 999906882167013438) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 981879283478380588) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 1022399588180606988) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394310) (lf 7231862348601457147924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491))) (node (node (node (lf 1253521) (lf 3506553) (lf 1253521) (lf 1253521)) (node (lf 26941189349415) (lf 9298122882434240004148) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966939847) (lf 1022425977802244128) (lf 14966939847) (lf 14966939847)) (node (lf 17114718439) (lf 8560262112390119358490) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 1008918475777507404) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 1144052856300470330) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104419557713690646) (lf 1022435875822960708) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147479) (lf 8560226090190170095654) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832328853) (lf 139653412601863) (lf 14832328853) (lf 14832328853)) (node (lf 33539064504365) (lf 1144037465284935770) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587355) (lf 6125039686479826386958) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 1044956072983199812) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427555) (lf 8855473077860397006892) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1022398488803180558) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 120956211658772) (lf 62129454227529) (lf 62129454227529)) (lf 3457357))))) (node (node (node (node (node (lf 286727) (lf 3375445) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 1135001672419835948) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1022408384407977998) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 7674728321559367811092) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9298140896832749518900) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040648847) (lf 138003608764448) (lf 16040648847) (lf 16040648847)) (node (lf 1958063) (lf 7969741125347505913888) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 112159246712908) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 963882478497087564) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1022435875957178438) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 990893084902883376) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832279693) (lf 1135039056553410672) (lf 14832279693) (lf 14832279693)) (node (lf 1423205656064114732) (lf 1035947769116541018) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 193520556769360) (lf 7969714093854136991758) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326231) (lf 122060556337232) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 9297996778346138517550) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 1022413882368851988) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 7969714098252183502870) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 1035922481355735084) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1135006070466347060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 1022424878693253158) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 990899680899006496) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429659287) (lf 117656804851798) (lf 14429659287) (lf 14429659287)) (node (lf 12416606359) (lf 1135019264605716556) (lf 12416606359) (lf 12416606359)) (node (lf 6510288921) (lf 127558584336488) (lf 6510288921) (lf 6510288921)) (node (lf 2089211) (lf 855785088431390776) (lf 2089211) (lf 2089211))) (node (node (lf 1288063580436119574) (lf 1144009974406823980) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12819243169) (lf 1080987063925211232) (lf 12819243169) (lf 12819243169)) (node (lf 15101272273) (lf 999900281875922958) (lf 15101272273) (lf 15101272273)) (lf 3375405))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 1144037462332145710) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1022425977131155478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 7969849206241004863510) (lf 2056395) (lf 2056395))) (node (node (lf 11745222795) (lf 1135002772669693998) (lf 11745222795) (lf 11745222795)) (node (lf 11879702697) (lf 1144031965579231290) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609772716176) (lf 1022424879901212728) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007251) (lf 7010591500505180471332) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 1080987064797626464) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 981902374564741206) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 972854491232043020) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089213) (lf 972881979022753852) (lf 2089213) (lf 2089213))) (node (node (lf 11476983971) (lf 837764096744439852) (lf 11476983971) (lf 11476983971)) (node (lf 6778626117) (lf 9298240003512342544486) (lf 6778626117) (lf 6778626117)) (node (lf 107598678076771388835266596) (lf 8560262105793049591822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565))) (node (node (node (lf 598041) (lf 3359091) (lf 598041) (lf 598041)) (node (lf 97318390243469) (lf 837768493448773684) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 138003474497562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 990879889286758426) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940559) (lf 963872580610506757) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 1135009369001066554) (lf 1482931) (lf 1482931)) (node (lf 1531287650886631492) (lf 127558583386172) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 8121131061) (lf 6789194543922755797030) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111123) (lf 9060679780) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 1080981566367072342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 7010438366023221690382) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 8560226103384309628990) (lf 3227913) (lf 3227913))) (node (node (lf 810742502202318980) (lf 1008900881242652716) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14430036163) (lf 1022413881831981068) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 6789194534027151147028) (lf 1908841) (lf 1908841)) (lf 3309885)))) (node (node (node (node (lf 548875) (lf 3490133) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 810743597149618222) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1022424877082640398) (lf 14027399365) (lf 14027399365)) (node (lf 131957033582792) (lf 122060555845652) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 9298167918430513791028) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074081079438) (lf 1022418281489170468) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488510992432) (lf 990888685782564896) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 139651668025420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 8486484170782192386124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 1022435876628267088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 122057602334768) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120956615032972) (lf 139654083960944) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564859) (lf 9298239996915272777818) (lf 1564859) (lf 1564859)) (node (lf 123710025212113) (lf 7010501416418004992014) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 1044957173837004888) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1144026467215704110) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1022424877485293588) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 999889287296352278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797121270329483268) (lf 94566053412871) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 8265060181606887161914) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 124809335062566) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 999917875270189088) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 1008926172358901850) (lf 1677910037) (lf 1677910037)) (node (lf 16577405079) (lf 9298194953222417596492) (lf 16577405079) (lf 16577405079)) (node (lf 103972048137830297584074776) (lf 6493893502061884063756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065756268) (lf 122058139205688) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6509830161) (lf 8264952087519248678956) (lf 6509830161) (lf 6509830161)) (node (lf 1515697) (lf 139653010096224) (lf 1515697) (lf 1515697)) (node (lf 8302034753247350751392) (lf 7674701296663068655630) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359023))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 139649654489134) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 124809469149206) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 990900779739562006) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 963869285229969460) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 8855419042361449857082) (lf 11879686289) (lf 11879686289)) (node (lf 679955) (lf 124809335210040) (lf 679955) (lf 679955)) (node (lf 2023635) (lf 855774093315112996) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 123154362990688) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 8486511197877514797142) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245066907) (lf 7969876222341210996748) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072801) (lf 120960238354492) (lf 2072801) (lf 2072801))) (node (node (lf 29140078370853) (lf 1144026467081486380) (lf 29140078370853) (lf 29140078370853)) (node (lf 109964384813188) (lf 1144052859253260390) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798918) (lf 6789122476433113088020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211577))) (node (node (node (lf 1253511) (lf 3539315) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 8043699249423435006004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027415751) (lf 1022407286104293408) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 936833390257602586) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1080966174210916410) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 9298194943326812946490) (lf 1532083) (lf 1532083)) (node (lf 1531287650886516756) (lf 972881979761164350) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 958565) (lf 8560118003799113007142) (lf 958565) (lf 958565))) (node (node (lf 120409073868947) (lf 17046470663) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 139652339007574) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195735) (lf 990874390923231246) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195149) (lf 122060556189758) (lf 3195149) (lf 3195149))) (node (node (lf 10846892702916925472774) (lf 9298167914032467279916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 1022424876948422668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 7674674278363839266836) (lf 57731273498665) (lf 57731273498665)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 1144013273075974190) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 124809334865934) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110232232) (lf 7010456384819777716246) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476770955) (lf 810742494416699399) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 98964100382772) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1022431475628900388) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 855771894291857440) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836929063844724740) (lf 117656804687958) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 8486511192379956658252) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1044959922079203408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 990899681972748336) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228128795) (lf 17046741112) (lf 4228128795) (lf 4228128795)) (node (lf 2089151) (lf 1144052858447954010) (lf 2089151) (lf 2089151)) (node (lf 15101321433) (lf 7010555459613533536270) (lf 15101321433) (lf 15101321433)) (lf 3195173))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 3959775267) (lf 1144031964773924910) (lf 3959775267) (lf 3959775267)) (node (lf 14698504387) (lf 124809469132820) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 990888685111476246) (lf 1941707) (lf 1941707))) (node (node (lf 11611021453) (lf 139649520541740) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688721) (lf 9298077849736501100602) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174948497) (lf 1022424879364341808) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 1044957170078908448) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 1135026961791287386) (lf 2214797333) (lf 2214797333)) (node (lf 16577454247) (lf 1144046260438564940) (lf 16577454247) (lf 16577454247)) (node (lf 123159866687640) (lf 990879888347234316) (lf 123159866687640) (lf 123159866687640)) (node (lf 1711436585663037500) (lf 7969876246530466807864) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1319057) (lf 810742498980167724) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 1135033558256894052) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 7305793436785970806798) (lf 811043) (lf 811043)) (lf 3178801))) (node (node (node (lf 139271) (lf 3539307) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 9298239972726016966702) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960662733) (lf 1022407285701640218) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194605) (lf 999913476552523798) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 1080962875676033076) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 8486511182484352008250) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 124807723647036) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 120957285400612) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576596) (lf 139653010219104) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515689) (lf 1144037465016500310) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029609626) (lf 122060555780108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 14899970108) (lf 3227907) (lf 3227907))) (node (node (lf 88253503491431971867082756) (lf 9298122878036193493036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 139654889177208) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 6493992585651732906004) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 1062944631225090188) (lf 8043744285419708792884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845521) (lf 124805307662368) (lf 16040845521) (lf 16040845521)) (node (lf 16175194343) (lf 999903581216161818) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 139650460082234) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 1144046259230605370) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788998) (lf 1044959920871243838) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16913440948) (lf 7969885243834116915238) (lf 16913440948) (lf 16913440948))) (node (node (lf 10805797005) (lf 1135033558995271782) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998013082) (lf 8855446081551400173658) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17114603743) (lf 7969687072256372719630) (lf 17114603743) (lf 17114603743)) (node (lf 3178773) (lf 999917877686108228) (lf 3178773) (lf 3178773))) (node (node (lf 11745435815) (lf 94566053871660) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 124809469067276) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 855765297222090772) (lf 66527500755017) (lf 66527500755017)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8264979110216524578862) (lf 12416524455) (lf 12416524455)) (node (lf 5167996995) (lf 1022399588717477908) (lf 5167996995) (lf 5167996995)) (node (lf 1007725) (lf 6493974572352735019030) (lf 1007725) (lf 1007725))) (node (node (lf 13624270987) (lf 981879285692973100) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 1144040761269731380) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396644407632368042000) (lf 1044959919126413348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177905) (lf 7674701306558673305632) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 1080981565829988359) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 1144037464345411660) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901719) (lf 138003609223256) (lf 8120901719) (lf 8120901719)) (node (lf 1024123) (lf 999913478297354288) (lf 1024123) (lf 1024123))) (node (node (lf 1812127759) (lf 139654889250940) (lf 1812127759) (lf 1812127759)) (node (lf 17114325167) (lf 8855473106447699329120) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961569) (lf 999895883829346318) (lf 123709890961569) (lf 123709890961569)) (lf 3162407))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 1144034163797213230) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1022405086409916438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 855766396733718550) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 1008901982968873006) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 8486466146488078221370) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556881) (lf 124809469362224) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 7969786163542802956324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 139652607565914) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270038) (lf 8265123247394833252438) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 7969786150348663422988) (lf 1794139) (lf 1794139)) (node (lf 17114718431) (lf 999917876880801848) (lf 17114718431) (lf 17114718431))) (node (node (lf 3422855203) (lf 7896044227642150830124) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 139654083772516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971941) (lf 990906276760911886) (lf 59930430971941) (lf 59930430971941)) (lf 3309873))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1144052855495163950) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 1022431474957811738) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 1044957169407819798) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 1135006071070359604) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 1144037463137452090) (lf 3557187619) (lf 3557187619)) (node (lf 5973368901) (lf 15235514428) (lf 5973368901) (lf 5973368901)) (node (lf 2007157) (lf 990910676283883556) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 131950321729636) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 139652338843734) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 5903633721598635327502) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 999907981678657598) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 8855419034664868462636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 1022401787203895308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 7674584206371291693076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 1144031965176578100) (lf 34637904994343) (lf 34637904994343)) (node (lf 13624729743) (lf 1022431475360464928) (lf 13624729743) (lf 13624729743)) (node (lf 1958119) (lf 122060555894810) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 112156897542151) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 8043744298613848326220) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110882003) (lf 124809335308356) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 990910676418101286) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328845) (lf 139653412872294) (lf 14832328845) (lf 14832328845)) (node (lf 68723570860085) (lf 1035947767908565082) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587351) (lf 6493974567954688507918) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 7969930297422576746566) (lf 3293461) (lf 3293461))) (node (node (lf 15503515811) (lf 1035922480349102124) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 1022399588314824718) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 122055723286548) (lf 62129454227497) (lf 62129454227497)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p31653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e42f2412b809e04aa064c04d019102f601d80bc823b00f408e45e38b72178a2f0c5b90bc1177e2dc85de8bbb16e42ee41df807e077a0f3c03f03cd078e01f81e283cb00fc0f243cd80820f321e8c04107a10f3e02083ce87a701041e943758e560dd21bbc72b06ed0de639583789f571c7c7d5473b8e4a1cea858c71f216142b638f90aca14b00fc85250978cce425a825c7292095406e028901a8eab1d5400a409f8192027404f864ca17701ac08b87790ec942e6322824b04921b7485bc4d509ae00c285ac6450c86029480850b38322062c04a80bca1631c843918ad2a15f19740ea8258a15b1c845cb451180a61442855c5bd0c8a078c13950a98cf2429e2148490a14b01c401081e2a147013c0288344a09b399c714819f1b111d8638f8760910b413444250a182723fca81cc6e90cb21c7c81c509f8dd21964398c71f0e6142763e487ab90c61eaa399c71f0e653e9e11a8fa6a13707a415882888faf00f401d8019002e06440c4854b02e51d863b087d6a1330b4413c483f861620fc43187c8a12f00ec01f82c5047609ca84ac83d10f21ea27e3cfc70d7d1ebe44887aea12707546485091840e32c283ed07d00d5423e035907d015d423633b85de9ff33fe4220508b85de0cf2844c863107d1d9e438876700d5421e251906da0da01aa842c83d10f222227e7c14701110a4e14982028f0721fc3c14869910e21a435f477991021de23b7c76f1f9e0b024e1c37f1385420e4dd908186fe272a83fc06b015241f68388764a0f71e3c0d85079860e26ea83bc7d10f753fb67f6876e898b131404450758de221ae43c886b0d7d206e438881aa0e71ffc838c8810edd41be0768088a0db1d9c438880085a70b4c044479990e21e62835c96d12e20222834c0e70111419e0aa8088a0cb0b5c16a8088a0c708cc1c0836aa0c33e7437586210e5d417e1a2833d020a051c0954ffd88663ff282ed04b0ab2193426d84d9048208f4018505b85ee0bd480a47df8fbe1fac4144fc18b16207e7e0881e902b21e440a505981de022282bc7eb0fbd415616182aa9097218c42546358c6a2aa241ac747154d18d641a8a850afa18d431883970c21414e4178588a09f3f0c4414835906a29a43a38aa7209e220c448881f0fae1c8c82989b7070208cc82a90570afe29ec0af84d10a85415e31a86310c2141561c58f9aa0a720d45348747154e413c4418891103e19b4538905188423ea2827c7230c9e1cbc3748a969f531c8c0af8544906b18e441a87410c6a3ea2826c887105d412e32186d70ab14126219864ca08f1a1c32643738e5609141778372a08b12ac24750198852118a7ccc72b1f2e0de47cc82f505ee40623b4c76900d53e5e395864b0492092c7cb50438f1e1f4643887d08fab20ac3ea504189a213e281fc5d90c29215642a862ea07b199c81dc4332045405e39586db05ea0bdc80b855a8ebb1d7444247618ec240e64418730a06f1cac122839106ed40d6122864ca06710847ce50318e962aa2816c66d205940be11f902d817609d2815c891103d40a63a38aa8a04f0fb47c95003871e1cac1778374906b409c801475f8ebe20d2801c72b15520bbc80186109fe301ac7f8834ea04f0e4c55450258a3a13e229bc3470a670ac41da45178a66021429b45118a2e1b3c28850238cf21932810c435086200c22ebc5b50bad407e2dc867f07da1c1c2f2501d8cbe1cde3758736a03716e42de820290a31d84428862e904f1d7c4134821910e208280cc439202f10dc0185015885e10ac018437387220dca809c5e90ba140462dd85bd00611ff643187fca01f1a3c806c885110e21727eec66d1fb9402e1779002909321e44245009846a0a22803c231056a0a22429c8530c5d4016317882510c62152801c6410c7a0e3c1b9500185a209c27ffc0bb04ed3ff626985529ff715042228ff9903e22443fd4ff7903e224444147b590c61ed27fac0fd02393fce1a6806b1fe31f4c3b4c8590ed13fbe17986dd02120cfa192c03f0436070c0f1431b86361b241924fed91021e32080c10302021b727f5c2e906e53fa6385812a9fcf0b9c19f4f938e123e4a7f2c03d029a02227f1c1c303c13f86028823b047a080a1b8c21d043609c214dc29b06e23f7e0e3824c88fb11f47ef83ef08e60ee42314fdf880e10242314fdd8e5608fc3264fdb8cfe10a43264fd980a2087c0444fd7842a0d2a7eac5510c993f4e11d866d1fa310b43264fcf91021ee27e6c053081a02227e5c4170d46185a3cbc8810f2d00060078003000201ac1ed87630fe721fc3f944b98972022239ac71f0fae1f743b0875f1106209c2a185450d5e188439a4fc9882e022230ec61d0c461afc1b38fc790d621e43ec4fc58d0e12527e1c8910fad3f06448882c9f2b3e542ad4fbf8cd609d27d2c5b30de219747d24fbd903e13341e38761100e139a7ddc51d0b0d3ee638586dc9f6f0ed40e682b104b13ed6394842d0ab13ece3928669085a1cec36385589f63057c1b74faf8e52134c2bc84330aa53eb639484d30af210cc2ad4fab8dda19841c187309f530bbc1b94fa785ba0d9a7d2c1d50b8d3e8e1778fa18e560dca7cfc15f046a150c35e836e90a7221c4294f9d8e4213342a04f9b8e42057c1b54f998ab21b6c1bc4f978ab23e5626c84db00613e4e2dc868104021792308c7050e85183e30780870c21) (ReplayFast.packedGroup 6 0x284615889c583560ed2477c53f138a2b6457984cd0176149484784eb09ce162424b8111078206ac23381890c9610bc13a8173075e041419f48d78dd6209c446872f0cc2193c3118733205620b441490571046201416d86d905e20bcc17388ef06fe216446a88d7136a0e3480a8a11233308ec32648ef91da23bc4e28ad915e6405426680bb0a4a46628cfc15f06d946760e1883aa32f465c177839b0b2214fc3a38ba90ada2f4426686e50a4a0dd47d0815902fe18e43258543104640ac402882d2333139c8cc908ea32f0bbc1cd9196a337139c8ccc4970782119a8cbc3751f42056411f91930dd6209c446872f232b196433089f4a32713342a141a7834e15123c5c3c70b8d069e3c581a6a3234084326518f895210a4894c67f225146360498030a2a31a148a8518b8cc21cba8c4c5210e2d461e1c89178a30b147c27c51838a3e41028c0c2e906e945fe3168544a2fb092c1bb517b8bce177a8bcc2451fd545de3768732a2eb29545019173817619b48b8c23b058609d28b7c193032e391a8b6c7e30ef6045a8b5c71f099a21848b4c76d11051ae635c883ca2cf021c041853ca04b132c81251658dc2430a8b1c64b04e9458639a83688f171e2c414515f9fee15128aec6830e8541de83b82c0a2b701f4263515985d20c7a8abc4330aa545561c98374a2a70ea43a14dc59cb606646e24ffd9f163ff428b515187321d0a87fc4cb21fd453e3bc8762a29b01f429e514b8dd6430c7fb9032a29318843975147885a448a8a2c16d2275450e11982dd06d94506335873aa27f132c273513d847e3e8289dc42d0ac6156289cc805101621ac27582fb0e2d41b683684a0a26f1d7439751358cb21ba439751338cd215ac39d5131817611aa897c23f1fd544b637e84f8a257076c138455d885a1572894c3ed0915449e1dd83cca24b0e4486c51238cda02ec23451218de621aa88fc1970b1144761e3865b0dde132c273880d100e422440185c309ee446e2f3911987aa177288bc8270a8544562f3851b0e25444e34085dca22305b47cc510f901e2232831d0631119443632d851d0dde132c1e384e708821ff4406510b8cfa1c0420584190bb9442633e8701220f17942ee9105844218627f4c1051fd1440e37590c2a2031fa403550ff8a3e13da87ec09f091d43ee38990f9902221ca87bc3c71ff543d604d80c8a1e71d7443a50f182aa14f2877c22d0c2543b637185eb0e2943ae11f8378a1d31474829d0d520a5439e370852521aa21d438b50e58f7e1d9286ed0dd0a89438e16e8368a1c31d943df82bea1bf17ac443c65b110d3fee7fd9032a1bb3fdc39850db8cc21cc286cc2451f41435e2b18462a1ab20843ae8860a1a70f1c28e84cb0dde139a868c1250f061d62867c4a90852122a164c2c9058e0222866c2dd06dd432e40f8588a193170c863c4e7218b203c42050c38cbe1cba82ec43320b9430637090998cbe41847fb872ea11f14942c350638ebe161a830c4d120bf10842a0455d8aba154a82ec55f0aa5401e17d84ea9fff08ac30942cf859e0b340444ffb89ce3ec640288229f4f1b9429287129f3f10842a24f958eca1efc16048918ade134c2a94887878e170a440c5210e2521e611a836e8183030443c448d8c7e123243fc3b907dd21e63aa875890ef147c38948718066423a437c72920b921b63908ffa90cf0e347cf409f809a027a431d0a320bd218638f90608c3f1ca47ca461d8c3e187223ec05308f921663918fb090af1c8c7d348558cce4262149c0510525213e3919062908b19cc803483b8cda3ffa2eac5b50ba9174e2da85d286d71c8c1b545c38b66170a08bc035022d173e2da85ce83af00dc0eb43c980720f22056c033015902a601980a8815700cc05540af806602ba092c047024907c602481f083df01240f741f3809207ca1eec04b07b90f7e02583de87b7012c1ed45d18b6a1742404c887101120de443883a8edb22443b641c191220702408c8911089200e44888108f1322443c4401590b200523cdc8590f351ef642c87bc8fdf2164401475790e21d5a3f5c8710fdd1e8e43887a28ef721c43bd47cb8fd61f2a3d6c7eb0f591e2e3f5878a903320dc40c480f906e203a41ec86310a920ae4318860901721e443b47c790f21f1a402c87910151fc643c883c8fd31fa43f847f98fd220123f6c7e90ff11f9e415884e8fc320ac3f347bf90561efa3d2c82b0f491e76415879c8ed722043b547c391021fb23e0c8810fc11d5643f87548f3f21fc3cf46bf90de1afa3c9c86d0d7d1db643386be8c5f215c31742e58f860b923b5c7c105c907063c981c080d71db403547658ed601aa3b1c76500d51d663b1806a802b1d6400a475b8eb600523abc757002942fe1e3865b0dde111c0538277217b07342e350138ce216d480943678e460d9a1b7c72306dd0da6391836886db1c8c1b6472f8e3e1cba2a2c7210a89150639085408a871c842a145478e42151a2e2c5b30b89171e2d985c6a11b16e484650a9895642a2817c66d205d3ff63948ffc9fd3013c7f44ff5807a3fd27f5c72b1fd53f8e10d8fe28537028414d4fcb845a3f2a101c05104050fbe02983ee8e871c9c3a146118e4e18420f0c03f03c1155e39485568aab1ca42aa437b8e560dea2adc7290ab5154e39485528ab31ca42ac4fb38ac23eca0e5c5bd03950efe2dd83be8bcb)) (q (ReplayFast.packedGroup 6 0x4a5268ecc851a26161468e52bd9866161461852bb82aa102c29e52b985023072616cc2d09ca33a295bca9d152e4ad62f48aa0a56716f494452b1999e1c4468c52af9f861f12956c5c118f5311e0258047188d4aae06d8f94a5531b3436b851508e6144a953c4190c294a9664192a39a22161468c52a18b7a4a7e11381e2a53b150c7d884eaa193196c1e390c8a53731ec2728c80a53313442a152978b760f3a855c07500fe03ac07790aaa52b16e42dd850307dd0af614082bca527114420783cca50b00f494252918bd24a3e64f8c3b060e3352946c40f079d252620780eb08aa131a4a2cc8f0b82331a4a0c5b9128225142f48948a41b03ac90650e5a1ca0aea945c6cd0db216e42de808302aa080c1a05289844a078a685cd0b1a3a13d46275287843a080a942c0ff012a4042941c16b02ce00c2940c10b02e540fe2068221207d259638885c112c949fe1dc83cea4fb0524284840b0a7149ee2198490a4f31de408b527782863fd293ac1c303bd475e26891d6a4e70bbc384833ea4e30bd41248fa0a46719b413b4f0f8dc648ca6a4cd491db2094c78743cb8cca12ec1e58466a4df1aa41da4f9982da158c7cc526d81c643d280bc6db202d49ae32582490496187a934c42d0aa5499e29290529b0306946c04f97828a04aa1bdc6db0a92153c7cb837aa4cb3fdc2a352638dfa1484930c72f21e61c4a924d2490d1920464088882a4bf222c415868ca02f156c21c9016a4bb0fb4383850ea0f71d9c83d525b8bf61c4a92cc3030b893f6e2dc8fdaa4af080c19e5255a4621712929c56f0ab9494606b82bb015241c43dc524fa4621c4a926c3c12191138638990f90b9d0c363e3880b10d60c342708716a4971c54924c80b10bd491e84485c4a48b4224412524388260f4a920c7270e0a48fe17386dca47b08cc1b3523b8e121b7291cc4a920311b46368831ca46f20dc42e52358bf617149188714a46717ec2e15231906e21d2432c7ad10c948be1768119063d48b613c827503b60904018522b8dda48a61bf8730a44f134c89d52258dd61cba911c28703dd041e08481070db948862148687240d487e34082a6a43b48543ac446d88da18dc232521b88c2113c326401380260f2290cc2f504920de290bc11706961f543bf52158f3e07bc909c27b0191484631c864b08d11e1e18a811c89271fb43c3448d891a124a728c04b008e39423dfc67d0e850af63b287bf0579483e07784c6a41b116426351478ac6451a905c6310c7e11a2904c5250a3a2752903c66d2331403e329900ea40b0fe43b352038e121a0410085dea40318dc3258270a3ff19ac8fec6f50e750d0e225845b0c990cee1a186d1067547ee09d80f309ea04928fcc42908d1478607091e08f3b042c36e406780ce018c03481d70f3a1dfc3b991f7822e002c054432f865e0c9c36e51f58f3a1dca8f9c79923e31dc405451ef838a07828f6c3b9079947ae0de81f0a3d31b643668340a3cf088c0f1500fa01e1cba8f2c22503c1478e3758732a10f10042c280dd210d478604980bca3bf10a48eec5672245476e40c887ca3b314745cc51d78dfa148427b51d58eda21ca8e9d0850b853a2e06880cf1d15474606e80d31afd377601a8039006e37728e7c4011a2d1f9e6838cad0b9a3482305c7650fce182a78ecf210b0a3c728e6c10f0061472e2b3846290ff101c43f51c9837a075a8e3c26703c1471661d8309193d470e39c83cf08c54706020803b08cd069e0d3854b200546fe39582ef1f7146f626584ea89fb19fc0ff85e4834f069c27e8b90a37719fc32651b9877e00c28dbc19f1b0513f63a385770afa13f28dac2ef067d277e3af858889fb069c5bb8b8f07260bbc382913d13be19842bf8b450e7e2e3437085210dfa1cbc444888d102a202c3af87170e2616241a385e703560cf419f811f06e613f48d383b507aa092410e85dd040546ce3708732a3631bac86d51af85de45528d6c51d0b1146ae32d878a877b0ef426e51a98842111a839c0d9094a41cc0565175820a04aa3adc2351f35069e0d3875b0ad215ac8ba51a785de0e3c7d051a58cfe1c1c1f685dca347075437885c4a2eb2eac59b8bbf099a1bbc87b852517a51d6e0d3875b22ea2bdc8cbc15f232545d6177838f22d70dd442cc15923251d6e0d38827111a2f54375872f0cb22efa11bc37f10ad069e3a08591034e465c3828747130a260457a8ba917a2057c8ba8a570afe2da426885210dfa150c4118829205620544059057105a13dc820858907aa047c091819b1f262f1c2da83d922d6057c390836910b221ac11c8233046e1b9c1c487e10eb545d60af87050afe2da426885210dfa150c4118829102a202c82b904111ae047c8b5c6b105b61c5c1a3833ea25b0e3473949d38df621aa46bc38d046a21620d3c72d0a7e16442b687410e7e465c38287270afe133446b81a70a86057c5608ad915e6435428e86fd21d2204c477c1932081069e26686eb104a208c413902b0f6a201440a888d105a1cbc39986230c9e186c310866111de0dfc896833f067a069c08f820104f645d48d189eb13fa274c29286fb09f144b61a3835114f22a8454586fd21cd069e266833f067a047c0f481a722ea290451885252259235e26686eb05b6235c2a1854102be18a45608af30dfa45aa8d1c0bb22e1468611d8274834f057c1c68289034e) (ReplayFast.packedGroup 6 0x4dde32f8421088141be0a2906ea6eb15ac8fe537382d20594808537181ca027a9b7c5250e2e4db635a84e6a6d74034348536985ce0c72156c22504dd0a96156864105494d9e339828c90a316d43388850a6cb3fac37a86390e754d8e1ca833ea6c30bbc1c7913ca6bb05149ae812b09b6154a232d27f08c94d7e44590890b8d4d760a2930322ea15629adc4d30af6154a9acc6cf067d4d5e1a88fe6a6ab1b2419f53538ca648aa9a8c50d025520763b4881d0a5d4d3e8389330a69b11541e6479d821a1e729a5c08d26954cf6143933ca6970334055534984ca19329a3c03907f61da29a2c40b01114d0e025907aa6831fe424f533f887602aa99ec5cd03e54cee04793328b33102c0a985030b3214d22cfc6990c3109e62cf81530a7909be137863904f1124e092849307bd4ce63848614a47700ac10182f324754cde1db83daa4f3055420c85388feb49e43fa53358772101c1e6533381b210fc0555331811e02aa997c7030afe4572996c3f507b54cae083812a86630cc419c86dca6531e340d8532781fa04aa902c04b24090c5e00b801d01110c4618b83110db947de83891f6a64b08b430a40998cfe177a04bc09701321932991c4150292141c29a532188260f3a93ac21b24e94c7e1db85cd07b94c760a49174a63710542d384c6a6331234214848b24164bae34392eaa62f1bf426586e50e2e21cc40184fa88ff11fc243864c85330a4414c864ca62b03ac225809901794c4e07a8307022d02b612980aca62300bc1f48202a61f104c30c530d8292141c095530b80921d963b287d506954c2602483f90b9a1d94983c7a503e14c160418087079e00b408e53038a16042409553018866156297fc203004e03227e4c0ef1f914bf601c83fd0ed14bee37a81e2a5f313d462952f786e20a4c19f52f597e216145f952f399e2161467652f181364042977c3c71a054b76631858518bd1dce3228772a5b7013c02891e8a5a7332c968c58519994b1e96d8c8f198a0c24614529b819e304a3f2c3f125ae49f23b9c27723ce09d21c4c68b18fd0e1e610813b19010d3e33586c50e7616ec127856b07a20d3c1c3877318f60e240be818718aa2f8404787e1015231fc0668c0308f232121c4c34f0ee631dc1c3866b0d8a1cec2b4856b18421f941c482f906120c1463792b318e91f962dd83d118f61914127817f04ea2f843f08c7f0d52483c20a929a8fc310fc06c80ae87130d3c3b98c210cd61b1439d856b0b760f4463d86450b7231540c480f501620e24644860f0d46429463f827118e60fec652822701be31c430a804904121064640813b258d0e263b9818901620d3c6108c5501ea19ac362873b0ad616ec1e88c7b18ee1b64127872d0e9a0e2495b87e30fca4b143bd87bd06460c7c08b8267194a0e94032805f18e631c463c827f05751dce33586c50e7619140c283b304e90e1e1a7866b0d8a1cec322824f0e5a1dcc3f0838725a609dc13a91e707660be496852d382fe061462a43878ee21dec1a7866b0d8a1cec39692d3030a061c63b8c2101ea0e1c63a92d9860a04e408b438798ee1dcc3f0824f074a0e1c1b18c78a5a74b643b987e1069e2f841d892d2a5b31dcc3f0866b0c8a029c13a83af25a719ac322827504ee479c17c86c50db20d3c39d824f0e5a0c7c0c192d1871231da964c82b10494ade2dc92b7078e2ccc596c5e916594ade2fd85eb078e2caa1a7d2b7069d4b162dc8a93152e17c454a52b78db216e436685bd075e0b0c16692578752495a93ed2d11a060fec68b5091a5a6424464f516d86124722852c6a50c1d0d3e33586c50e7615ac2dd83d10ad2191497485b9049e1cb413a827102fe02c40c38ca5069e310e3a6860e984b04fc09b8c32869f0d3c62192bf22da309466a8c3b044a42928b6c12d027e04c409b8c33183e14f428b927d082a141c9624c25a59245b46148c2f184a309c95983ff0092036c17c87670fc60e228b6d0a5010e020c112853d198e139466650a58b7a078c17c90a522da03d40798c3ca14b013c80880f122d9329632292e90dae1b643628051064a404418f832d021d310e9648ce7196a331462d8c2b19ae085c06d92b3026e03d41ff82f9022e1df43b48049008e32941968c42869f1b642de86c5068e0c7c0f190a5064a021c0418205202214f4078834f1856335c2728cdc869f04f41a392c925de0d3c18292d9256e309c024840501b63e5434492d725b90d3e1c487e30fa21dec1a781170e2230ca977c13d2592330c6818c3b1962348406d8305022e01241fe914ea5db0384975c09301914ba601f803b04ed45b68b68388a5bf191436c85bd0d8a09d4138928525bd4b9e3b487110fa60d3a972c0d525c7023c05451e78b7a479a970c14f0a794b7e18f81e2a5bb4b242dc860f02824b6402492dd186230ec613840301be1a2c7ca52dd860a139466b52b7999a33741828c32a56b16e438892b6953b4ad454e52dba5b630ac1818c22a5b70c141838c90a5b332941828c24a5af168490652d599b2161466e52d38426083464552d188060ffc67d52cf81aa03745f852cd8ece1d8c3b891f78ef247da965c45d07a14b2601a8039185d4b1e01a90baa58b18ec321848a862b0c5495952c39a2e161469052c18092011460342bd8d160af295fd2bf1986082465852bf842e083465049418092250465852958816))) (q (q (ReplayFast.packedGroup 6 0x52ce33284ab23f152c60be831aa95f1f7c8c954ad9b6639240cc8ea2a95712aca54c42908cd529e25584292245529620783d2a947029c13754a183d2514a865d0cb2325527e4259452a93b27d42f589fca817502c235549b873a43621aac2e702360d5418f54998cfa1772a4bc6fd292b475443b54939042464a8ccc66b069e4662a48c4970919523e4158832a91b057c35954898a4a1b94a1685fb2912422435a887b0e25522e08881ab0311522637283c7218e50b240fc81f2065521e98d8415229952161379483830e0c6a87bc4cd21ed50562659414a903132c8c2547f885a11a2a13d4271115477621691dca8fb04a426b810ea8f71c2419e49d38b6a274aa3cc5eb16611c3640286eb0e3e16cc44383c710d61c3427350b98e1642e2a3bcff7226951d632186dca8e7157ca225471947e08045c5546f8cfe1772a36d37b0db951ae08d9326a8d31bac38f94678996507aa32c5c10791518e095833ea8c31a1c2484c2d985a33c2a2fc9fb0bd22802a2ec13909d5516e02880530bc949ae338926aa8b305642a144458842111285ec3c7217a0c6a146c1950a8218b4146545783860d02a2ac1c30405514e33885f10df61742a28c4972245513e01a803909d9513640087eb0791512e2f886fb0e29507e2da941ea8930f0420e80a708d5511e0ac9444a7870bc49e15445886615c42ab5443848e090c01852c9a5921a3a862d0c50b8d2146428885aa8830444275543f89ca3ab2a1ec65d0b8550ee05d9211205950e67f1831aa86f134c36e543585e600c243bc6e510ed50ce42f868ea8631c242f1542f8a8e18b41b553dd8dca4f729e5c6e5279541263439048a85b0f1c787542b84020cf29e4d20327923e4a9bac66926e921de37e8876a85302140418618a84f1eac12e52358cae07542fd92350b8a1adc41f54259e1e48de91b868ca847029c088818ea7374e6c7cf54218c5221aaa0fc6ff10d550763da882b051245ee34781e922f5506e0f48347067950662f88bb6a81f159c05d81b5281d4f2e2da86fb27954ed617593b48d67133433982350e4619547cf90050d661aec31554178cfa1c042ef54158a3e13aaa09c0ff023918ae3918823105221ac82b862b06dd0c36372830ca823415c46b481d827620720dac1b502364fc2802c4212009503e3368641241648cc97481dd097150362bb915ca76b08f49da540b8c6e192c13b446588da101c23244dd89ba05caa04c03f007609baa03c17301fe0642a02c685073e1842a01c0b9016603228c2c6fd2309500632a8651164d4ffe25491f8a7fb00b40b953fb8f3a05ca7e8c6651fa14fe6383908c81d303a405e53f784460782802d0051f3d4fd628f8b70a74b076c13b4e95a74a3a529f9c1dd06354e969d28e3ca7e3159c05d8190a4d717c43475017a4d6405c1bc53ef97a24fb65de85eb178d117e2fd8bca889b113422f864ca7d31bbc1e393e91f3d42fe84487fd217d48d63289234a7d719442fd8f0f246e1a3a9f4d2450b8d4f9e318863f08c54f8e37786510bf613341e3842127c6170a9f2c3c11e1d4f8e9228546a7c319cc34753df832203a48595341a68201aa9eec6fd0a3e1c5a9edc14f02394f6610f8202a7af40142a353d58bd22f3a9e9d237234543f632086450c9643f290fc201243d4f462f88bb89e733cf46f984e51e714f3e8ed8712a1f31bec33885f10ba243e438a53cd88da11a4020901489bb00a426e53cb8e42133443453c9845a103430c46d18d821b42895c23d22554f1e844882b0b8a094434753c5828e04aa9e1c24303f6072a9e0c6590dd217129dfc55f0aab4eec94185550aae136c9dec43900614eee26c84370aa54ee621680bb276f19b4235515f8842457c89a53b583b6072a25fc2e921d512e625f84b8a7674ecc36d8552a4030c6c900826f02f615629d9c5570aa61b1c26c831d03b64a0a9d8c67b04760b1433382a7064a09c28efc4a923bd494e2699252a75f108486e524ba4961a3a9d6c38304620ad47d593aba15e13163d6888e8987130c2625369a456413c11b523d85ba0df491e5309841a4c2296fc63325bd32963198ca4a42f04e490b51c38cd2470a843c13f210d42e639590b890db108443648678e46219a89fc6eb227d4cf6106933ca477406c91d53178a3e4c5a7fdc4cd1ff543de37790f6a0df013c837531f86a24da2156c22905594c4e09c9312815b035c056516d87fe4c7a876c20722d916de37d90ec838316dc0e053a982864c9a991c5952645472610391c8879710ac1e550ab8c6642aa787c6511e1d1dce3198772a51705249454787829a1e1a27ec70909f9471e11191c69d17034c74551d181be47428cac65323290a4e10e8292a5d70384975527f880e49fa9d3c411252d1efe38087be9fc700fc7f153a58332369a9d1c39b1f454dee176937aa0b7405482d816506f14e8616291a0a73f415c4478732a73b10b42b18556a7371f7c1b653998e1217929cbc4190a79419e11490668d031a042f05395879a00a405e53938446077a9c8c22b0c314e3e20080df0eb14e3634390f4a717021c0408267238e009c05e5389808e04d43b353878d0e123a9c2c6670d554e0e07290f4a703190432584949fdb3fb40d8537f8c621904138537d8f7a1e427e4c22b1f91028e05180a10c994dee1758030a6f319e421486650c9905be30f816f0061) (ReplayFast.packedGroup 6 0xe2c56f8a91072a108c52350bd8c8209d258cc0f9163242f43c5521f8ac649a285ec38b0dca2b7c1ca8a47046a42f45ab93272186276c58f89f10ac602ec9dc8b9d07821964a53921f175642242fd887b10ed4c9e5ab851f09960be43728889110620144058fc327ba21dc10c84eb242e03d407b836ea17b0d443728b9d0cb242f4397521f8b8e3c3c0e68855175542f62698b9d111642242bc84330aa6156c2b1817d217a2c7a8d7c1fb0679461636d9435086e156a8a4c889100a13aa89cd3bb277a154a88ac16b0872156a435d1a5222a49723c5cb1901f21e2c5a78ade8f1703e43c58b570a2e1c7c372913915220dfc16e873310d6222289cc51f09961c7c37282f9173a44d44448805101621ac27593dd10ee0b8c88dc603242d2dd610c92168f171b9407c878b15220dfc399888311120b7458c871f16ea27c47d78563163e197ca6d8a4704760b0c5458ba50b6a1bec1868347076a1d4c0c28cdb8cce09d25bacfc305ba0dfc1198e3506d91e2e3858b1901f21b941738351067a2e7432c9135111642245ba89f11f5e158c58f942d0f162eac0e6948310a92dd65ce913511063f0c1278b751f5921ae37e851f09961b94405941f10d621dc5d28cef0bce0e349018a46973708d41198a4722e627c25bac15913e250e44278175071a0ed452382cb0ea52c6658c838f16e92dde2f591a296eb2c6407c8b7d05de44f437289f10cc20dd4397815923052cfe410875d2292151258cc0f915be03e45be815f2326209c4469135173903e659f80f907361c143a48ba926c227bc32b895105de428c9d18373235e49c4805824b148a05940188673056a2c645aa886316ea4c445a885dd1502179ca194b3f81f22d3c59f4b5186e649c41014b4f82da400a59fc0f907361c143a48b4f05de1b941b991af24e2402c0ac816510c62dd41018b510ca61cbc4448883150240ac8c98b3e96a32ddc5a891931502208a5bac08306ae518a5b9ca8111112d3e07c8b1987364cba58bc5132576146207cc39701f12b66216935a81f303e4564c7051d112a0637e851f0996205440584f7223621da520d277031114de2f8944b0a6e1a3a51cc5632771276e1c091b081f30e5c07c4857a056464a211c37f10ad03e621190b10dca2dcc99785170e922b6407c8b7b15ba2a3c5aa84cd05ba147c37e8a8b148a0e3451c88d681f31b9454084cd21aa204c43a8a410ca61cbc4448883100a40ac7ce91930c52276c28f86fd230a03e49ee4a41948245cc58c4a818a2e1b945648b77167e2a0432984cb0a3e1bf41bf82dd2456336c8b44ad996e64cbc3a48ad916f62b745478ba916aa2e8c16e85f1279621d443b4ad9a65e2dcc3a4842321621b943418ad9099a4354409884710ea2c5c520865329c21cbc4448883100a40ac7ce91930c52276c28f86fd230a03e643b84eb227203e43039216962f08ec1619173054e07a458c9453169e430458b4b1996a2430458c4ad98dca2b245bb8b3f16ea2a0432984cb0dfa16d416e916924552a2e11d82c3243d290656c8a8b14820dfc0af8735083d2dce382932f0e924d5c08f8b73099a4c9c3728ba916aa2e6c28f86fd230a17ec9e75327899a43544099185169a276c89a91839fee464a5b9cb77167e2dcc265851f0dfa17ec27c91db10ed3f1e89b87b093d7194441e44238e924c9c1cb932f0846145c85886e513d62dec56e8a8f148a2d5426682dd071a235c28f86fd147333bc7e349eb8dca53743298a39099a435439788751112220c402902b0a82464c31489db0a3e1bf443b93dd09d644e430380f5242d276e0af8abc88474c9c1cb932f0e921c1434294050846516c1008f93090a0fa415282af07660ebc123833d0fae50d2211d0b10dca460c21181e928860d1c4f5865329c221d43ae90d50e622b241c089daa9c31b949ee944b169d27ae56c8a8b05ba27aaa21c6e5067a0cec16d811f13d6194ca2184cd21aa1cbc409888913a646145a754439592276c59f8b75070246c4a34888893d72ddc26689eaa30742c45bd89ef15ba2a3c5aa8ba3099a08cc1be82dd283e27a63ec919e88471b9421190d51026211c43a9183023e27a416d86b7067e0d1c9ee871516a217c45a749e9899a1b944f5865328a61cbc4f48ad711060e041198b9f9f86467a4f5c6e513d62b645cf83812362274c4445183a306514ca218b4ea3072e7c5a886fb2305537e0c58191012a05ca51ccac91472536c54054dd93d62b645458a410cc2536e1c69368a9b305cc0c4442393b6108c54088111f554c9e3ad9326a9af087416c532786a20b9c3828397067a50e408d932726ad53568ca872ea9a71b147f1831c8eb70e5c997442396ee514c5ba441f871a1d6a170c423083e0b822bdc57b280950d61789434a9a3039c87a54cfa4860f4c20786aa9b2f196c6cb54cd8aca47faa65d04f109d5326269857b0ab5531e01f803d064553162b28fae9d1315f48ae4e3582b23eb26cbc347078e1b943f888050f16221c0e687110636044427747559d1238d40cc8d9685c30b8c17087550f2a075aa61c5610e75530633c84ab0d5552fe10d8202a73f0c941374857a73e215a81ac67b206952f6208853ca977028c0b954b98e4e1a1481a54b782da4602a5ac57d28093f4e39386851fa5510e28f86fd2081136ea0190a889b310b42b1913b2096136426d94430c99)) (q (ReplayFast.packedGroup 6 0x43eca294b5d8dea52845db8bc50d822f041cb8749177a19cc7b9874315d603e4292857f16ba2a043d988312a96552443b93dd0bce0d1c2ef81e926ae4ea4aa68ae7046a0e3414482b10d1627142c6554da6c250e2aa5c11f26ad55264398803290215fc5ae54a18dea2f0457580f9178a1b041cb8749177a149436f86fb0be21c4c43d93b9109652827b9c6f5178a2f041cb8749177a190439f867d0d0a3fac5db860f149a2b9c2f8838d1ee5551e1cb8e88a48b1f4c1a54aeb8dea2baa853d27f091d3ff63638aef8ae21572576c1b907692bae3a58bc495c317c42f48bc095af075455f4acd95e22ac6558874715dd2afe819924523552ac6578954715ae2b8455886eb0e922bac57686530a4a48944448883111a201440a902b0ebe55242c38ad703562bb429286831ffa2b34266919309d605640c9811129022afc381857f22a2429ca0181889ffb158c2be8ffcaa93551c56b8653244a22343af8aed0a4a1622570cae12a8f1d2c5784ae1a206222440286eb15ae551c55f84cb0a3a139c1e38ae0aa8f1d6c578554585a240b2aa1c2d119b54fee05193faaa830414a9fc09b02e54d0606f9340a923161c1ea9490aa7b0f8424650a7892e429aa9dc6af0e5d44de3728653226e21daa9cc411008201340729066aa6f13342735535885212ac2315047848a411aa99c5e72a634f048429134a0fb41f4972552f884220f25bbc65d16ed534e36c94d2a06b1cac81a546587fe51927e8c7291fa12a2e1ca8a8aa3571bbc8d554ab8cca52aa8ccc7252331221e3778886a803194ca0051a38cba468a90ec04924394c2e01b930aaa5b179c2f585dd179d54ae03f84c6aa53179c2f585dd1791549e03f8618907f19748d181d5107d54962f58bbeaa470a542f054bb8372159c05d866d27e2063407f94baa9331c04a4c55218956122aa8fc37d1415455e2be9156aa3b0e64744551b9d122d2254ac5f10bd62a52a8cc5612a2f19a48fe5515905a423a27dc04b008e13eaa89c72f0ca62efaa88c4cd09962d2aa84d50922692c9e59a85fb164d48c62f590df24623e9aa84c5eb2a114536040914caa1f0f4c1df55038ce217c4a81550d905e161aa85c6710d1954268798fa6aa0f02ec137550587324cbaa81d2491f4d1fa659489fb22e6293a3c0c7e90f02045a8eac5b323aa496aa74c70729d154062199484a9ff0b1435554fd8cf2123aa7dc49b0caa1a42a7bc5e70e2253dc9c254f9885211aaa7bc4970b0d464633c9190a9eb10cc2ad50498e524122a79c729086641242ac8167202153c639182330cae20f292dc6e324b552163929484a9df1b8ca3152a7845a4a9aa76c5210b0d53ae2028766a9d30fb428c54e780ee046c9ef42a984760aa2a72c4810c99538e13082690c994fce0ba93f301114e3e347868d271e1c4aa70c0ff27b5537633b85e087cb1834383867707ca17728c7c573231d532e059842f08d1530e0b694728a6f19c429b54a78abe3eba8bdc2b522f62112a4bc1cd292b044418d54858d0e46621b3c76106cd520e08e808303c551ae37283c71e1d4806a429200a84b17eca1254638bf64f1a94fc23d253d50563729414a0ab1a1482a54518ca61cbaa21c07d05b145a62d99169226950ce1f383bea7d714f428a53d3885a158480286c70aa54cb63f9932ca26f44dc43a53cf81a23e52927c1592275413e119838113b6413c1b34f0f8bf6493c78753cb85ee0dd286fc6e521bd4c9e37284cb292d425684a90aea55f1c24a375259a4fe118a802c66929853ec616e823303aa0db4957830e96af19dc3848a80948f0bbc1a8817d063d1afe2758fb10a810d86094803081f34c9c07c86e506c20e2c1c7839515be291c3918235200a2df45ce85b30e9a2eac2fd865127962a4416e93cf16ae132c28f86fd10d21afc3b6887520ae20e438c925906cd4f3e9938361071e2b7c07c8395148e0e2c80294c516f94f2e3398b9d26ea533458f89f1078e0ad49f55005846a1c8c372815f0e9a2eac33986b3163e4dd42b58a9105ba2e7446b85b30bf619443ed9089105620f48d1868d083a51444f84361a64e25544ab80f906c22b7c1779361169e449480191a713e22df45238159045e18e439093cb0e9a42e439d8bab0a2e2d5c2c0856b0cae19cc28f8b1f1a3640129e5c6f515222e7432e874d17564ef615a91318ce617ec9e9868e86c34c9c07c86e50e461d345d58361173a16cc2fd913116ae132c37e93bd15220b74a4a53bd85ce0d4437a94cd063e0c74a3593a39fc60cea898c0f9298a0d825cdc36d13d33f0c41c4361a64e1c8c3728b7d099a057c4f4851716ae160428f86fd1eaa346c7b58361222e1e4a4f4d32716fa057c07c874d17561b944f48a47071a1acc58f93750ad610a43348a9105ba2e7446b85fb0ca21f6c84491a31e1e27c41e0913093d31c2c0af84cd264e03e43a68bab0e461b949d190271f3e2e9458f9375173645cc54889f105ba0df44e989e8a74720a482b88251096208c39193a327722a4416e89d3174a2a2c4f8823306fa467a9dcc2e706a20cf29d1c1e90402514c5d253278e8e03e2315c15f0e46235c31587d92842151a26cc67b0e52199426c4f9b8702532c8d8478b82be3e6c3ee9057104e223c39886210a8903e607c878b17612c667d781791f591e2e3c5838f0f1603e458c86e5264d4d6e2b18faea64f) (ReplayFast.packedGroup 6 0x1b7c360922510c2186c3298823100a13ac09b80130e925354545839706a24ee452583b503d20e345584425817652aa1e5c4cd21aa21848c990330a8220bc44484250b0e201427384eb07f603d409b878107910dbe1e5827d149a0e3c1ca8ae9149e0dbc0ac815f170a1b1c89d8b29220619fc3f1436f8dbe0f2c1c78ae9149a0e2c1ca8a4f046a0d4417c8f9b13f615bc07c852505c6440c9128b290c9e188405d95132a8a21541d5864b063206442b18b85099a151459f8823105e20148cd858685c714944448883100a202c7e1836f0d7a1adc17184eb1f4e2dd438b456f949a2ba47cd89fb12e225b4363856f165215744e28b848adf06e436386c50d86503c0da93f129760c648ee9201059a12e22aecf9f1fee440a21ec6c90d8250aa1e5c97112da09f452686df0d8210f42ae8ae906a24ee49ab81e9040207e452787b30bae1d4433b80f90a4a1f8c88189db0e5e2ca44fd861b079615bc0948a8116bd1f8e3608889110640ac7e18a8110ce2d7c7d68b848baf293437a86df177e175c3298fc68f67157413e86c1277207e49ab835115d210f44b8896d149a1b7c0ac81051f3627ec3d991031652544c1e5c0bb0cda0b441da922d036606dc1e580888f67293421e855d15d205647cd89fb0d8209f49dc8201149e08d40f483510dea1b7c4458889110622343da880b1f861d7c1b786b70bae1d4433b82d101f214947d394f70e2d175e5df87530ce62ac4576455d887a09f452682f90dbe1b041af9179225e3faca5b9181149e27ec3208b8502b219845bf8b3f177e1ec442e867322f510f613e8a4d0dbe1b0421e912f296e46044fd8b8502b21984237c4cd0e5e220c8158542887b2ba41c693b90402293a144c38b296d09f61448bb904fa3e7414487e9149a0be436f86c10df619d4237875101f214944b7896b15d20d4421e93b926ae07a408f855d16be0e342b788491016175c2e8871707f217e4299882f0eba440c9ad8b288adf1ecc4189009142216222aec5250df616d438f82f90dbe132c81288171026200c425880910d221cc2e8941505c61c5c2fc9216887b1fa41448f9d04fa11bc3a880f90dbe2934344852515d208d41a886750b6a1c7c17c83ab0752157428b8b5f099615bc2b18b290cbe440c4458889111a20f4402875f09ce10f47dd456f9d5a3cf4790856f1ea515767ce827d08de1d4407c86df149a0a241c58ae907521bec9ad855c8adf04f40d782151fae0e0483b455d8a4a2ca488186791f5a2224441888d02b2202c7e1875f1f4e1c5c42794f713f511be1448a4d0dbe1b042378bbf277207a4408446f85121bd43a9827d1f3a2934363846f10ea1d748818b2915d215744ed859b23ba27ea237c3ab05121bd43a986fb04fa1b7c36386c1177e17c438988770a362d7c2b7850f0abe154c23785ae84fb0a245c286df149a1fa41448bb904fa2efc3a887e301f109f633a86fb0b6a133438f86530be220445ae872f201e44dc02481eb0a56222c444827d109620ac41e88051016173c3468425289e4cb49c74f9d8d820d441c7900327722d44aa6821d02ea0ed25d9c035007213ba5bfc6890ea203e42929267229643540d681af105e423c7ce80129597460c91247e385f21f8a558c2b120111f8e4b7896b0fc5257636389c485130a243f5c74b01f11f8e37d852521ce435441788751f4e17e42fb85338b12161c09e80dd0ec90a261448525149a1fa413d86df0d8214cc1cb93b90e92277c881922529aa2c8c32780bb0fd644ac13781dd040514ce0d587e90fc60a2429986750df608d42928a4d04f60be436f86c1072e4ee41a8874903d225844ae8ab1244a222c44487b51096202c2eb85d10e2e0fe42fc813d06961f4c3b480cf01b60a2a558c65f232a2c8c1da87eb859a080c7f0919c8a671d245d942898fd21f8c11a8525149a1b043298673244a222c446839727720d443da875f03d216240d58533071a0a223f1c525149a1b7c3f187eb16ba2b2c55847eb8a4a29343f58acb8dbe0e4c3a4912f29aa277e4ef888c8fc7149452686df0fc641745bf8b5d21e615f456550f38e923dcc5c04b7f95622dfc1c994b6a0bb293436f86c121e62d7482e8ab0a1e71b043f5905d87263fac32087428fd71d2457147e38a4a293417c86df0d92452c86a882f211e03740d6801311063e748158b5d23262ac40ac91548027452c26691e3231621841c288230fc620143bd87eb09d6139c08b83fb00253e7626688891106201481584e71f3a0fec250842528993dcea5b87410d921b1c0b683790c96156a575d0f322051fa63f480f915d61d2c5274aeb8fd203e43a583950fd203e452686df0d822ee49dc81e90ea220445df49c58ae241723f4caeb149e2bac2928a4d0dbe2ee45ae8bbf072a0d4416587e9111a1d7c4e285888fd3440c8c587e895d7293436f86c115d62924a02839f0e924d5c5d9811f0ca61cbc4448815290215fc5ac4bbd8a0e145a5aec6fb0ca617c49304aeb949a1b7c36486c106a20e5c3a4833d03d2204452587490dbe293436483970d820d4419e81e9102225744b086fb0a4a0be4575882f10ea16242c38fa70e2e04f406e85f70bf21d92575c6df0d8a1d7486a910329aa2e047e98b229023194ca2988110e5d293637a86df0d822f0457580f90a4a2f141cb8749177a2d7452693b903d208045db86fb0be2)))) (q (q (q (ReplayFast.packedGroup 6 0x21ac59d866500262ac432c86c50d86222c3d58b7f07824de42558429295608bc23180a7030e0dac12f81cd10c10dae526886b16762dfc1e080b50cca3c34a5586c50d8619e404b836b1336265c558838115f6461c90c8a4b14213c361b58f0c9f3314748de436b96fe0f044418fc3205602d4526886b1676199455886c71f8e2e5421681591336265c7cc8563243e2bec231846b070208cc1b5847902ee36ac0ce8e9a9f8f05643328545083a12aca558f9d82fe118a5bfc88b2112004c55886590dbe170c2f38883205602d4526886b167619943648f9d172a464c255815902be2dfc57d4f9d949a21ac59d86c71e1a45140ac8a4d111642240098ab10cb21b7c2e381cd11063f0c444880515f60e04119836d0d7a0d44a4a84ec9e1b29344358b3b1de31b1c89d4b7f86f20dd432083a90d5521ae5268013078e2dfc55886df2296440c5ca888b1112422440291ab107a07344358b6e96ff29345bf8bae97031b0433286c50d864de4255842917020d4433c93b91de249fca558463030e50e2778c3510d8a1b0c24790fd26e206dc1da4b818cf20b2c1ca86ab277240fc14e848e96ff1d4405a4b759e1a36ac1408ef09683029c42a4b3f82b2508a18cc319156113f6a7483ed225213f4094902095631bd45eb8a4d8e9202d2525c4ab085219e433286c90d8e52ac231818702fe500c2b3848f0b0214341f391cc942312ac21486792152122ca01927f29552216a5788d690d73ebc7d6817d10c30d4418d483d899620f2427c4cd078e13b241ec51d09cd205e36286c326f10ade15b849d0d211ade28e8b6c8ba70874361831b287209a40e1917304c23f6c10145318ca20f1c210903309363fe20b7c67f0d8e1b042b9925d07da14c488340b582de174c05a80130d921adc40b84cd226a220c81583970a8605640af837515b5205e3a580b48d6f05bc05a86b7079602d23c5c885235905be2e9816f085202d43c58397002644d4441902b099a150c0af81591112201434186df0d924cbc1ba8ac30a3a205c874478b8ba6004c89a888d0ebe2224402816f085202d434186df0d821e2c744932f168e132c28e91ad102f13ac0d581110fd31b1436186c106a24ee41da831b29c650e23c5c3970169174e0b780b50dea2f4437a86c70ba62e4c2b191568ba71bd436286c30d821a0c21485d314b6481c1cc88168ba71b0433985d3072e45722e9c6f50d821d2c5d684cd0dbe1d042bf8b6d0a3a174c57c918102b2150c411880509d604441a8954d2771174e266838d046a057c8658543035620941a893b90f6a426c1da416f816a004c37a86c102de2ce42e98a5b0f161084a8e8b928f172f443a583990f15174e37a816f17a202d400986f516721b7c36083cb172610842e9940d0f174cbc5d68b6d093644322e9c38b0726523457c43cb8d82551a0b7c0b502de174c1e586b78e962de21e5c5d3002602d489a888b21121d2c2198013163646ac0e683ca8ba7174c0b780130cb202d436092251116222484488052a8e1ada1e5c6c70d820f2c74446b796220f1c44385e70bd22e1c8d28b470a3a44fa2e9c16f00262ccc5c68319111642248d581cd016a1b1c3608e8908660f2e8ab857d074a52c42ad4319a26a004a0b7c0b5002651dc819919302b2057c55a8393230102d600986f517ae02d457d816f172a2f4c3288acb02e30564801416f816a2bec363914500262cec1e386f517ae02d457d8bd31336265c36386c12206222c4449089100a221c2f385e9179a10cc33f85dd0bbe46941f48b6f227e14745d785710ab605c40ff816e816b004c5e986f517ae1b1c05a8b3b078e0b845ca9103111622248448805110e179c2f48bcd234a2dbc89f851d138a2eba170c15f0ab902d637a8bd7016a0e04504801317a619444cd899705c22e54188c15f15950b8605d86c70d8a1b0c3608a3922760c448a340b580262f4c37a8bd7133626644cb899505f21b7c36386c50d861b0405a8a5d0ce60e3411a878b172a174c50482e1167628e489d914701760c4618c840f06220d743f442e18e3e19442d983cb0e620d9c2ff888b211220f417091aa8ba71b7c5e980b514ba0e3437a8bd7046a1e2c5ca80130ca21b1c2e98b3b078e1cc41b3888b11121af4844880509da0d44a4b91aa8ba70e3489d81591f3502d636f80130dea2f5c328836f179a17a41e58b3b0ce2266c4cb86c70d821cc444588832112212c7e185c327820f040e6839526ae4ee49e181e92026174c35b86ff07aa2dbc0949015077e00c4123884f0466282405a9232909f0db48cf815922762e521e5c887210a1cc2009c01317860e5c36083cb1d122e0a1e5ca4d00262f0c3a48bbb0ca60e5c17c86df0d821cbc441902b265e50345ad8b9921d247641e5481786a24d5c9dc9439265e4ea23f1d02b1f86219a18cc5630176451c51c840f0fc6064418c811b0fd30b3c13747e3836606dc9f947b39112202c445884b0df61b7c36486c10ba2506c38a467b8cf63f423c0c6df0d8e21aa327c38b1fd5175e0ac855c86df0d441ca843c80270dbc00987ea84fb10341138618802709f41b7867d149a1b0400985d70afa15fc5a08a8111121d2491286531701186e32992248baf0dbc13e856f872e1efa009c525149a0be436f92670026220c81583ca8027293413e836f0a4a4354417858724ce06ac3d884cd05f2) (ReplayFast.packedGroup 6 0x1d445bf80f9048a03ec00986f50dbe451c505943d10824224407887b26da3e9a122c0fb00261bd436f8245172e19642e986f5048a2e5c40b864b0cca03ec05a80130dbe0f042ba84bd2395193e32c85d3a3a644d2122c4ab102e192c33280fb016a004c36f82450cb215d42e99134848b1d4437a899d1342268c33288170c9612ac8e084cd01f602d400986df01f22dfc3278541232618840af8afd049609141248a11249a292a327c4cd0c960be4411902b100a202c41684eb09ce1c7408883c1078a0d1c29984670636081405d91ee8ba7222c8448f0d0b8515d65bf80f90cb2489444588892112201440593c11f4e1c740e686b5068e525427544cf8cca435a18cd009110d03ee00983190dbe02d42ba84cf0ba6028417c86030c02179c266910321362224402944f01f6469449545d38c0617ac30082f9166225f44bc80fb878e133432c91030aba222c44490890ffa201438693772352213c27380fb01b204ec85d44cf8632004c2ba8659016a17ac36f85d316620f1c3278ba5244a2224402880b099d193e00980b50bd6174c4ae8b8a8ba7174c4ae8319014215d42f380b50026469484d8b4a8ba715d418c80a1016a004c32c80f9244a222436f880b078e2014267cd9726dd0c6626780130aea02d42f585fb0bce1b04327831917922e445d591351112205433f9529234a0f548eb8b6a8633199432784cf002615d432c80b50bd6179c36f86c50d860c645c58b7f099a4894444880509ce0f0433c84ab26f252ac355826307522e0218cc64f099e15d42f385d3063246945a545d38d82179c33b908d0cca004c2ba8659016a1b7c5bf84cd244a222440284eb022212ac35583510ba5193e3a8864f016a004c2fd85e70aea0c648d28b6a8c9f004c05a85eb0bf61d445e444cf816a004c2f585fb0c9e2f243a886c7243e004c2ba8659016a17ac3278ba5244a22343af8889101620145bf88e50bf62f24332897912fa10b4301860105f21b7c2c3849701ba3bc42a5846307824dbc27384ef027a133c85d48e5816a004c2f5864f0aea19647fe8ba516fe277c912464f8d82179ca378575016a004c2fd86c724fe193c47248fb8dfa43fa472c5e7228a44ec51c8af702b228149018a59071a3e6a327d27f11f515d605a86f50c9e2dfc07c86c1002615d493f83d50bf62f542f385eb179e23945cb80b50dea2dfc33b80130d8246945b886fd11f6447459e48fb8866199425590d691cb1b0484686770dea02d400986df099a46945b891d711ca204c40180a1101221cc33284ab09d64f743558111068e174a448c55f1121239628f86fd2239193e37a80b5002617ec3a88bd48aeb17ac2fd8bd5179e19dca9644b390ea1d7491243198e3e132c05a86fd00260be436f913522d22224402880b282a21dc9ee80f722350b8e5588874814302d400986f50d8e0c6459e80a1162a0b8c585851f0dfa0dbc5178575166e0d442fd925b096621ea2bac67706320b8c58580130dea2cf432c80b50d820dae540836a85c70c640508b15016a004c37a8b3d0cb21b1c1a8836f145e0b8c59b85fb0966222c91244b38ce61964844882b27821a3c0e682b1056a48044e740a18632028455c86f5167a004c89a815f23050b8e36f831901422ae405a836f145e0e3437a8b3d046a004c17c875101f244d471a82e2863302d43f586df063202d42928013226a22244028bb3111a1d7c441902b01420be42c48587035e06b4259856f0c0217ec301906d11f6465c472456f8a4a44d44448805176622343af880b1116422432c8fa70b864f0438e86b5078a08442758533000a485a259c57d0add0c6605a86f50d82028455b874b16fe0dbc1cb9357145a1efc5de83191d122c4a18cc53f0ada0e347b440a18dea028418c8b13167a02d400986c90e92461c1c98b35164e28b41ba912f0ca219cc0ac89cd23260ad496443198dea02847b98b3c81430e3c05042898bf619cc15a900e81430a240508b0b1fd652dc8c08249227e2c52050c289121e244c36380a1234a4974a748419029212cc29e40a18512028405a86f5225e243c8d285790ae62c5407c8b7f0ada499c7b481ab229a4e5c0a790b28513004c18c8393226a220c815828923250c661c9867d014202d400986f50d821efc89a8889150252dc57f857516fe15b47b4910b0a061d24884428982b24602050c38b016a004c3608289014219f489a888911062a04815831902b2464c9978afe81430e2c327864b230244344878913014205948798030a27f13344878913016a1b7c36486c70a3e1bf489f8805102a139c27b8feb02d205941e083d50c9646e289fc82322d544361c582491fd5441e4e280f8a1e719fc36386c107d20efc92185dca137147c83b44b38d8e05bc25984fca0ef0f1c881910f227d13862f584e0a0bb3f1c1a55043a85a402684291029ff349649c34fd184be035c12c4fc78c0608449e04f0d8782472a5bfc52501f12ac63ae9134949b0f9c24547818ae61e02435c13d0362410c1a548618ae6143a212cf6f033a37221b5c88924490c661c59180816b0c644459089016a29341b58a091562004c32c86df0cf2218425582d1270a179c2e183c10849218605a86790632222c3fe9089149a0dac5048ab10026196459d83c72356221c0e685e705a24e1442a8497014e11221b5cab10026196491280b5149a)) (q (ReplayFast.packedGroup 6 0x57439080150cb244d48b4888b11124224402881510160d8427384eb0e2e1c4c1e180f7027217ac26584f70fea0f7200ac15d016a0ae428f86fd0dbe00543898873100615bc8204015802a1d2415c80b50026180c30085fb0a3e005437a86c105f24fb426f8981130a0e5c33e8a8107aa4d5c3a58831023e03e4299931682bb05741e5801482bb057405a82b9002a19f43608b73002644d405a82b90a3e1bf400a80130dea11b4401887324b61d245c7446d857202d400a874b01f21bf42b7902482bb02d415c80130dea1b7c17c815d01f216dc2368b888b6f0ae40ae80b501f2147c26586fd002617ac7d38873100613e42b7c11f002a1b04295c39726ad13ee6c381a51c4d13863bd875700b2045a26fc5e70bf652649f6446d89961bf428f8659226a222c444888d2112201440a880b0ebe0d845d984fb10ee4f74301853286df10a4a9042e5841e0aec3dd87990ece0b8e00381d6857300541cb86c1002a02d415c940d01f10ae600a87490572160c17182e508da145c05a852500260be436f86c106de196489a888b1112223484488050ebe0d845d9835127724d5c9d4954d0ade17ec301891f14622b04299838d1e650dbe00a86f50d82546a15cc2e305ca11b405a80130dea1b0415c93b906de07a426f86fb0bd617547d38b69293e21ea26fc0150d823a245a1446da65e00521b0c3c50c02170a172c39700290b8e00a839705ca02d400982f90dbe0b8c29284cd100a139c1e284eb21ee44d493390d5110604dc417902b211e464c06e80f5022e1df43f784a10bf615ba171c0b50a4a133436f82e5100a13ac088801321ee005437a8683265e2c2421482e3219606ac3f442e382b20b8a172c01500261bd44118889232644d40ac932f05c7057c8c08ac485731d2400a424582be07468cf86bd0a8506fe0e69506835302ec336940a82df13440af854682bb1d2c00a415b88e60efa07dc6fd1101028633393a0802b1bd400a80b50142147c5b8852b0a52146c0ad8583002609145ea8651133a268407d86df0d8e1b042b9925d0a1e2f3c1ea86fb0ce2173c4238849109620dc42f887b285a1714347868d0b6e08449a040a182b6005437a80a1172e13348568013048a2f54328899d01f602d42d986df02ba2dc437e8877264e51ac787887b10e62cf41e083c52112212c41588030ace10a425491df2472171427c90ff08da282c31881bf02420f5405980b903a2123ca018f93179e19c4809868f057248720aec15b0dea091400a8bd5016a004c36f857302de2f3c37d867109c251ac78783d5167a0f042b38429095248e4318848a82b71bd4122875281431bd412280a10ea5031e0d681af0ec902867fe80130dea005407d80b50dbe1b1c59e84cf220d005600991350026196412280fb016a0be436f888b11122234844880b0ebe4f042e18877006e0f1400a80a1131a056c5d58b7f0e3a3f1c29940a1816a031c35a8015014203ec444880b10ee220c81582450dea05743a986c715de19cc31381a90a8e0b8c313854702b219cc0af918f14a640dc57842e3946e057c1b98ac683530b8c5a5415d816a031c35a801501f622244058877100a222c4159089048a004c17c86df05ca06a432c868f0d1a037c9e0820f0b860f1401b83190ece200424f852502ba1c72172c52b28ba1c72171d25302de2e2a0d4c6f512fa24ac0b7875282bb1964347868d01be4f0410782e30b85031e00a80a10026196407d86df111642242e183c5278200dc05a8889101621dc41583190e261c547d38b7f0a563f1c0ae80c7201e1a3406f849f03522004495876685c74d1c3e9905c8353127c400918f12fa1d9a0aec0b51112202c36f80fb0e262dfc00a8877048a2dac3c08bc8818f09144459089002603ec36f8015016a2224405871316fe146c05093c1039a21dc0ad8673048a031c5b2836f146d031e339866f0d8e1b040b784290ae612a44bf897b14a6122c248851327860f9c063836082b72dac0b78bc8802b0284009865901f61b7c44590890b860f0c9e08037016a22244058877110640ac38f824505f21bec2ea871301f2137c8b481bf0352189c338898d16d6494c5c8854702ba057c0ad801505c906a636f8013016a222440580fb1116422432c86fb0b861c4c295851b0baa03e41e288771056212c12286c70d82173c1ea81a90d1a21845b541a9816a1bec07d888b1096173c1ea85d11112202c36f87130a36004c84485b71f8e4f04441878905f21b1c360930b01a6037c06e900f16d614543d9811f071606a2050c0130cb203ec36f888b2112170c1e293c11112202c415884b0632091405a82f9166e028459886fb0ce2404c2db87130d1e1a34103852b01be4c2a122c0fb0026174c18c80130ba6091405a80a11662175417180f88bab1beca8442e3816a09142ea80130ba603ec17194a716150b8e17188768bab174c38f824501f602d400982f90dbe1b1c36091351116222444190891096202c8158887278221dc0508b1516162cc426686fb0b6e274ca8487131f8e06fc07c851b0ae6143c1ea85cf0baa189c33a81ef0a8e1e840af815b0ed5174e05a86df002603ec37a8245167a133c3a880f88aeb221c41c902b2065133e443908910f614947d386b5219109162558244897b07141264245848a12f41e088170c96133a25ec0fb00261b7c32784ab016a) (ReplayFast.packedGroup 6 0x16e49e88bc295431b3436c8297052a0cf2546c0fd21690e26644838918e5295613a81e0949707545024a039936170467f49ed8c8618cc2dd8989881e11a623483d0907f31ec5f78c5d01aa04dc83e47d3977e16e45e486450c6616f450191a715ee291c52587d306ae0d4441f81e313d91f4e5df8989131a16e45e487d3198a31dc65a8ce7043204f406d85eb0bda3fca3e9c7d3154a0df41bf8a05069e2f523e9cbbf0b722f243e985eb05d11f4e36c86c5063e0be43198c8919aa330c09e821501b63f5c3e987bd05820e0412a8bd517f6061c39d4a4b94aa0ea45254a558c8a469c57b8bbf0b722f2436c85bd0d8a0b1c16181e1140a20fc18e8aa506fa424a525c645234e2bdc5df85b917921b3436c85bd1496281441f9287067920fe1a3835105d22a9437185eb06fa0b7441f4a4b948e19148d38af7177e16e45e486cd069e0b345ea901b27722a94174837f0bd6339a523c5b90c1d290e64a8d0d0b8233e2518c10525e1174637d86e30bd643ec2e84a038356280c1748645234e2bdc5df85b917921b3436c85eb0c1e339c518834f140a0eac1be833d29a62a92518cbd50372175407c4a03977e16e45e486450c660d4430782e925662a942f58c9f191207541d689ed84e228124f5d2b91961277e18283071dad273620b8684930b2aa454c85eb153d130e20a84c30a79260620a906892fb03e40ae4979a86a3ee24aec65f0dc217c492f90c2929f1b845ae494d89a649a22e9c4330ba524ae34184290929247ea8688210eba417c35790c291cb01cc0378534910319e4029804d08524112430c67d0e02516a425c06f00e614e2423c40b082a122a41bc6fb2461207602780530a31205e14c809e8feb014c9a247b3885211541dc848e85d32f4c1748b8d0af715f425fc68308df0e5c30843dd828e45d2174cbd30e8e2f441748aa107ba280c5e9846f06fe2bcc11f83931f420ddc36c81590fea15ec2a2446f88de2bcc11f83931f420ddc36c81590fea1ecc2a2446f8dda0b740af91610e6a0e348cf8a550c4645cc9d78b3287bb0ba45508bd117a63eac4418fc320560e0c1ee8af3046609121eec46f14aa0e647d5888320560f7481b446f9f56220c7e1902b17a612fc433846f15e512fe7e1902b265e0e4c4338af288df2d9c26881710a850ba65e8846f1406198425f8af305d22f4c1c9837502b22b2a25fcbd108de280c1c0823302be1cd42bd824488df11bc0ac84bf02be2bca237c46f17a11fd620e842116661a0c7ee446f8fea2eec374846e8feb19645dd47e9895e16ba3d9cff723c51e2600981db263d15ee413888d0af51ad606490f522f9180e0ca8db48ba71a0c24a457ba26a2eea1eec15902da2e342a184d1265e2d9a1e5c42928c1074620483ee82bb0f2c5d6860303a22de40ae8563175e455c1e58bad175e07445bc815d07ba2b6c36b857b0ba627b435a8fd3151a536c52145d383a22de40ae939d02b20f2c5d68baf07ba2b6c7cd838d0f6515ee0e88b790afa2eba0aec3cb175a0f7456d8b1b0cbe1e24546922b11063f0c5d781d116f2536c521815d247a27b41e58bad175e07445bc857b16a60f7456d8b1b0cbe1e24546922b11120b74a3485d28f132c6c3f4894d129e07445bc816702d6404400983cb175a2ebc1ee8adb0e0a0b9c92082b90a9e50148818a4311060e347e1878906aa04aa3f4c1d116f22ebc2be87e88873004c3948643087251b23f4c1d116f21fa436794f48fd307445bc8baf1d120e5c5d747b3a80a290a2adc72928ea156a3c4c70507ba2b6c11b852b15191e060ff939883a307445d7476b899a44820e8c1d10e8e2eb238ac5b313d51b0e06c881c8adf02cc23541d187ba2b6c0e886c3151a0dfc16e856f104e057c38a88831f8645fc8cf471587ba2b6c0e886c3151a0dfc8bb41d183a227b2386c76106d9074633083dd15b60e04119815f0ade209c1ee8adb0e1a0742361c6b50d862c6a386d057111e1cda37ac8830e5d1b0e2b7882707ba414456d46b5975e1b0c5bc8a39228e103c1e786b50776493a361c3dd15b6057c5d7856f104e1ad451c86c28d6b15bc41386b5081e451c361d19316f11ad600983cf252e0eec9204449a2ea062a221c4490c42110a342c5b90c2919de32f84448c0719645cc45dfa20642148d540a185a202841ca8181076915be1e58bad111a15ba2e9ca8b1741170e32987308b6f0e04398456fa26a2e62299c013265e0d44173870526ae4ea418f43dd87ba400a27bc22703c111b66d48e97033238fa1eecbaf0e8e2eb41c984f707ba05f4236839324e24d8400982e906460c7c1ad81e087bb49c41ee936113da3d2412b82551dba4fdc78844f78e8e2eb41c983dd26c227b427b853307062a341748a471a9605ec1a8831e8a673d240bf8d4489ef4d844f68747175a19841c986c900261d24a4d8fa1151a2e9c521822f07063eac15a942688db2e6493883dd26c227b454681e50706075476743dd8716253c4a683dd151a004c1748feb175e1c141a890b926ae4ea48ac43dd975e0f2c5d6936113da0e2c9978b5305de1c147448b791f561344441902b28b20dd21e5c747175d0d8604a803085731ca4a1b427d9f26080424282a482bb0e2c342857d0c2103de5bf8baf0a3a2dba05ac013007e00f419040159fc6179413e85de80270be436f8013016a0ae437e84cb0a3e))) (q (q (ReplayFast.packedGroup 6 0x27ec50589bb134e272c32c936885a74b6c07682e10d121b3436c85bd0b7600fc16991e703c6079419292a1040a093c19e834119aa330c1d5877319ce32242f6813d0f761f441a5830501622bcc61d42d385c216f45a986d90d8a0c7c01f92db01da0b84344863b0c8a18cc5c08cd50d56330c673875106e208540a180fd202217e44b5899d13422ec45eb896f049e09d416985f701260fc46908c1d0a5a4f3a4b7c0ed0d9a1b647f18a0b067a09541ca8bfb14be024c4f5496b839a54c22fcc645234e18cc5e28ae907022b6c4fd45f7882a1b64362831f029e0b4a2f6c21501b60b02186cca30b9a3322169c03f0c8a18cc13a81dd01d602220d6c5bd007e088c16981e0824f16e42dd850907dd03b618685e705c21b3431d86d90c6617b44cc86ab174e03b420a84b720d64a2c0a4936281db179c31982e10c76266435584b1174e179c31982e10c76266435585ed17860c345588751173a03b42908b5f2552049c25b906a81db0b842f386330c761aac65d81ad01da41aa0d6c5b9177217e42fb896f12d60b8434486cd0db204b40d68c8101b64aac8708ba504f6406c19e41ad8d9a1b641d58145067d03b624b80ed035a32025d3c63b0c66179c17089990d56125c2f68bc31562021c0418751173a14f42928cbb1a3219140d68c81075605e48d38cdd19e2318c1b18ae8835b0b843a88b9d0dc216e45dc85f90bee25bc4b58689035a4aac831918a974b0e3c574838119ba1c446624999861a266417045ed861a0b844cc85ec96a7088c16881e093331b3436c85ef85aa0b2c80d8b528bdb0c3455885e705c218ec31986ab092e1d442f6851b226a22343af85ef0bd6161c5d745ef8b72161c5d245ed85c2179c319863b0d5616ec5d3840f079a114422a92b10b722f344ca89990bde17b46678bf51a3232f40a080d71fe52e9e17085e70c6618ec35584ab05c2179c319863b0d56125c2dc8ba70c8a18cc89a888b21121ff41e391ab0886331c65b8cfd039a029c129871104e628225d3d47916750dc68f4837106490c3655883af061a18cc32285b90b7a0d5c1a881e3130a09c42d88383212516c650485eb14010c361d78ab10b722ee45e186fb0c660d1c38f86450b6216f41ab835103c626148d3827115d227ec1bf82dd1f560c344444b27a6e60de2558cbc50b722f3c2f58bd685271b3436c85b90b7a0cfc14991e8948f4ab463747d3a5aa31da170c7d315620b823e7d3d517890b863e785bd148e0be45938cd505c20d3c0f28ba085c31f3c5938cd5148e0be436686d905c20cf41928ba1993e0c0c67342e185c20e3c57e82e1133e1f3c5938cd5148e0be496d86cd0db216f42dd8ce7060a0c0c1be8c3b193e282c1928773068202c45794b27964e291a5ccc97b14162e361be8c90964f0be495087cf164e49dc9634a478b72183c5234b81a5b61b6405a86450c6616f4362831d245e13dc8088adb816209d2523c7cf05c21b3436c85b90b7a1b145238aab063e0c7456d81dd17020b0c92b4b8185c219148d38afd133e339c3e792db0d9a1b6431985b90b7a330c13a92df18da0d8c67b83950406297c1a089eb01fa024c8084adb8d8a1f3c36c831d05c21f4c36685bd1416534c0f0833d04460e5466182b514bd291e67387cf19aa1f4c36686d90b7a16ec362834f0e9e291c18f831d29a6078419e8cb1010e081411183ab00920f3c9708cc31912340c69080db027a4bf49224a47869e16e454c8a9f13762aa454886510ce21b8c37d93c710f63e9a3e7c2e10fa616e41a892b30c1e2ac464f87cf15560d3c4dd8ce704a20ebc66147cf8b72183c3e98ab106a24acc64f82e10c8a18cc36291a719ce47143e7897b0e760e941d7817d19ee330c636825106c6272a4bdcbc503aa282a3e7cce70c8a18cc1a7827104ee268c57e83a1250a33dc1b18c6c85c31f4c32286330b72194c170834706a24acc3078ab10f9e1bb48d38ce706fe0e0c5668afb139619c437d82710562492a3e7cab10b72183c95983470ca619143198a99153e2aa4374867128960ebc43d8ce704e2518c4dd42e18fa616f42dd92db15b62d9c523897b1702335461d8139171a4a3c64f82110696485c3e780f101ea41c48088c6d250605a404a809b151229b45fd8c1d05c24d2a5c6c6450b7a16ec8f381e303ca021c673902d060a0f3453a92ef15312e0655887d296f30b7491e8233032e0db24bdc5b9007e238c4b6929112f52dce183921696cf1b64362831e95b716e43078ada96a70ea419e4adb95b61f4c2dc8bb90ce200f496d872d0c8a16ec3628ab10ea62f0c66a858303722d4c644813d234e2ba41c0837f13f62a64917901116ce02c41e88b2917f6340c21f895c96cf022c21d80b317f603547f680aa8adf190c319856e95b72d9c3e986cd0c8a1b6431985b90b7a49dc19f91e9164e0e541498325040601fc041811d004a03fc064827116e617a456d8a9f275a294a5b9cc5318da067c60e4b678fa61b64362831d039a2ac4a984af18b7a16ec5784b65860e3262435c0db10d50dc61a886cd0c8a1b6431985b90b7a0cfc8f4839529a60dc41014b538b72183c6734b278d9a1b6419f91e9072a2c9a5a1cc2709ca32da59ac1d5193d2cce0c28462964f088480d4b1b810201fc3094af381fa00c2558c5b915612bc6941904a95b716e4a2f4ab1956217ec2f48bcc9563) (ReplayFast.packedGroup 6 0x324a0a8c151011a03ac01d81ad0f2e04ec0978cfd188a10547ec906f194e08946498cd704a243b2114c08d007603d40d6877904520e8c08b813b025e33f4622841520dd0e8e2de91c719260c2466b43a198f6081e62e8207032a303a103c08d08f23402046c1ad0f2e00d41d18ca700921e840468cb7041225ec63d8137164e09ec1408c0f25da081c4bd83a3194e023465b820900920e8401a8bef0b3220fa103c08d196e0e8c6538035009206b43cb87a1041225ec63d813719f60e845938281181e09ec1038767100243d4040807d210e128c67e85830a792c9e67d8207074243824bdc08d196e06b43cb83a3194e1e84838897b17de061467f497b8b324b8c62e878582f233fa2ccc5bd049e094c8f28c92811b06b43cb83a3194e1e848388785181e16645f7808d0152093c2f6897b192516662de91c719260e8c65381ad0f2e1de466b830921da093c593809518ba03d408b81370b312c9e321863301d2118c0bf818518ba31ec07a8bd28f0b06b43cb83a3194e1e843bc804d1666324c3c28c7b026e2c9c01d8093202203c466b8309022d2c9e1d18ca7035a1e5c3d08b33164e324a599c04d045206b483885bd007e4acc0f091c705f2093c5f791f725c604bc62e8a3118891e160d687970746329c6498785164f2fbc4bdccd704ae43b23c2cb330f0a335a3d0ccfb0b7a037c06980d901ba32dc6078bef18f6471c5998cd719261e1612790ec87430fc41d043a3865a31141948ce903360ec463d41ad806a18ec3228785035a087c19683291c6a365c80d8c45074632dc155812f01e6049468084f108f2121467d8cf901be47ec3b18cfd042e49e46814599875a31ea1d1c3f1074225ec68183f919f211cc68043a18b724c9493e42078b721a24345860f1a0506b665387a107420cac0d682071a0608341d181ef037a324c1a892b2874733a413f83af196d081e31d86430b723f2c99281f1881a122a0d6c32b19d21e842dc81ad00ca04dc09d8c7b19fa16649868cf9004a07c49538d0283e34cf42e68c0f03e6038c90941ad865633a43d080350b7a081c0d68d03164e36a40f881bd192600fc959822503c244bc66b8cf1181e034406683a299e3013c2dc8a3118ba0d8c6788acc83e3488c0f88c0f19e317342428cf8835b06b41958ce9028e013c02487a1045a33c464981bd244607bc607827b04fe032465b801701260c5c5f783f11a8a1d8a678c22d0b7a00fc04489cd07e233ec3b180d901be0e8e5f791c7196d081e104820d196e352c68141ad828e013c2dc80810746081c104820d192632dc68181ad21dd0e8e0658081009216e43b18b27264a340a1d0cca7009200d436686d9188a0d1409783a1196e08246808cf10746303c0cc8c7a99e30e8c63d80db0ec611e467d848519e138d6114832920360cb414a8ce9188a06946074da9809208343b14d978092011c653832d1889352e2dc90a49a8b03640668cfb181e01347e44cf187ea33e2593c3f1164e0fe464ac12719f131e636c86c5063e479a61ec0f32175309e1f8822b24f92cce3218633166647825e9c137022d2e865d08cd497a3033c06d8c08966b16e430782e91796281c5708b34977717ac2f482e897572eac0c9819517fd2ece347900d0b852ebe2dc87510c1d2eb69798c78975730fc0cf8c02951b00f42de85bb013603fc018436784660d9a05ac6d90b7a1b1405a831d063e471c5464af395e62bf4a8f8aaa974f54cc3554b8d971a34125c0cb8118f92e965d284050806343a5d2d1cf1a412e662dd9292971b345c2e68caa970331c42e68c8896871964374935f22692c9e1ff840519f92b6e12a825719192ac62e08c9909ca308a523ca4719112a465a18cba94972efc5258aa485c3191436c8b2681170b843a6808a93d3468c4f4923c93db106411544cf8dde133a4bdc22d139908ae11586848bdb16f49fb40ed98e6094463b408b811603b411682e10c8a16e41a88615139a4acc20c8b53234e17b457992b319222d4c3a883b118ee4b545ce8a9103aa27c22f6c08b06a22aac95982e10c8a2d4c8d385ec81db022c076897b15620d444f68ce69563022c076864515620d4467391a715e52ac604582e10c8a18cc1a882d1256609c24bdc08b01da0b8432286d919ce2ac49598c9f15b605ec1bc8b5315e625ec5554af395e6420a5a9c6450c664002579c383070229b256dc0ed01164acc64f8ce70c8a18cc5fd827704ae282c4dd91a721012ac61a8808a93db4acc8e28aaa93d72fac66b843f19b126762dd929707a2159c4f64999a12e22da4b7cbe118e6094c637496b850231c22fccc3d1802066462a452d8442080a1b8c4190d090b4e10e901a81170b841b8852d01160b4c32286d90c661b1418e91a704e22aac2f6cb9915f914b636686d90a5a0e9c19e408b86e20b4c96d86cd0c8a1b642dc86c5037217e419f831d234e022c2fb85ec811718cc32282710d8a1b6418e89bb139627ec45b92c706fe196407e81811922331465a94db20222fac108808b24a117e61d583708bef4b1c1c18181192232d41298bea8bdf084410a8c8c8a5b16e42de82d50596080a1b8c6d90d9a0b842f78645234e1b1416986d9063a0b8431985b904e20ed43a8838b072a0dc42968aab0bdb2a645548a910baa2a7a296c52d15fa25ec5c6452d9f560e0c4418c911f86075491e8ae886e3)) (q (ReplayFast.packedGroup 6 0x18ec2dc85bd0f3207941d981b907561e5c5d09297081e1aac3a985f70f424fb426f94188f432cd45e045f78b7217dc95882e913fe17a44fb42238082190c32286330b7609d413b8223131202223ccc6d90b7a1b143cc831c8f2f03c40c086450c6616f41d982750f2e1e660f08087252d1e5e1d981b90d9a1b1431980f10e76060431d86d90b760c743cb840f08f20f343a194b30ea51e5e31d86330d56166469340f1809a010431d86430db218cc2de86c507424a5c043840f2246532c0f09011064603c41d983b10d564b1c2cc8cd5198630ec15ec215242d09ce056800d17320c8431d86330b7a06140c19297010e0ecc1d88b670d56078c96382bd0b32330c5fd8cd519ce327c12a8273187516662dc92c50f2e2eec2fd8a9a857b16ec362913307a102fe19080ad017e003415e8c17274e2e6460a8bfd183a18ec36c86330d8a0ecc1d88c0d063e1aac605830525690af632782bc8643100400640ad817e00342dd8c03264202b2139c6450db218cc36281cd060e0c8413989b9024e26c2056c64f191216646378213006e01340208c7f08061f449d38c81103631cc3d080df015a1e649c48c3f01fa4044049896f065a31c48e482f924ed02b60e88c550ee2320c2dd92cb07a22f8421d808f0159206e3e88c7f009a01042de85bb103603645f08093006203f41d7829290371664637878518e206f407287d1274e32040e88c8918fe100c1098037009a01042de85bb10362f84049803101fa30fc09a921c903731c40248c55191231fc2018c6f042600dc2dd808f10361d8c838883fa67e0f4240dd3a7190205041d78c748fa3322463f84031842206c5f080d90fa220fc09c813b18ea54e4640483f8b3231bc3c28c71037a01246448213006e16ec3b19071107e31543c19330907f1e1463880e5013648723e8cc7f10362f8406c8c211912100c2cc8c6f042600dc02680410c76191431983890d5625bc13988ab0fa228c461f812f0b761e0c43847d191562f846108c5525c61dc43b3813b0fa1206e2dd83d108ba320a3e8d3a719011e8663a8c890e221e822cccc890b3231d410c864f18fe100c2de85bb274e32040a087110f42471c2f68be1049e0f4493f80d9087631f402588708f4318ec31983890d560ba22cccc890c9e31fc2de85bb044a4acc18a81e105f230849d38c8102761e849658035049e100c322863317c209d406c91f71b52166463847a18c86448c1d047978b722a74962478388760f423bbc651284902fe006864f001a02fc31d8643214d0af60c0818305791ba62dd83d11a2210ec22e934b17e10e9e0d183a717d91a9e31d8643091d11a62dc84688c9f103c94b44698d4e3ffa200c5bb26410fde68c84f518990e862dd83d0857b190c31985bb08d1049e374864e81a705148ba408d8c8618ec24840678816049a006ccff001a1644680400d801a30bc2dc8d01074213c42008cfd057a143467c804b07ee33fc0be8183030e317466b8c7b17de04fc01980d501a64b943b8881b0ece02342c28cfb00ce331c18a832d1f964242297c6cd0dae013c029851488030e84680850705790e860068c2f27520af66228cff001a30bc0c182bd18f50d86026918c8697105497042bd801a30bc0c9819918ba0744607422981fa4042103c6a30c1d07460268a8c824b16e42dd81d081a7093c12b8255192617b465b408d96fe14ba006c00d011a331c0888215042232dc63c8c92801b003467d808d198e04e40698c4501e60e8408b812501be0a4c65b412581e6011c67d808d198e04e401a85b90b761ddc3be87830ed20fc41fa8cf907de13c409240d3801a33ec0468cc7027200d4027822901a61df4200834b181e01143b18797057a324c1839313022e3174078801103ae0d841038bee86c316f42dd803b06c10af60068cfb080208a4046834b181e044436c86c5063e02340888c79196e01146638139006a16f419292a103ca329c681824f05790d2e069877d009e023466381390f42324c01f8a3118ba03d41a581168f43034c3be87a1196e003467d84010452013c0468cc7027200d41839313022e3174002801114621d8c01d879717de094c0eb47a1811a331c0888c7919264c4c62e8aa12705100606f80dd196e0ecc63d40d3801a33ec3cd840101be034c3d08cb7181e329c3c2c21d0b330a5480d4401806a003467d8229011a331c09c8769008a303c0258cf9090a3402114c3f108020fd464a8cfc801b003462e859918f606541144599876632dc0068c5d01ea023466381390742045c3bf87d5011a331c09c8fd68747023c06b80a8874302341a58cc6801b00343c28c7a801b00340678228801b02346638067001a0d2e1828cd680cf16e41028219042a340c65b86a7082e184a006c3a119d20d2c3b887bb07460ea404681110db21b141908c93198e04e465b8599001a2fbc0bf8cfe801b00d412980a923ee225c00680670ec51666322863304e10e8e04681110b7a31e465b83a303ca0c9412790ab194e0aec13d828121ea303a1d1c08d02222d9a1a5c08d198e1f4409c834a82a321d4389408d811a054463d83a519d20e860ce82299a0211e460741518f0a0542103c25719ad06b614b90f482a3081c63d81ad20e231740a88bef04520eb465b422981ae1664971415198ba0e841148cb702a2335c07a81ad0ef2045c17c83092566) (q (ReplayFast.packedGroup 6 0x81e0d780cd015a300c23c80ad190906f60d780ad037a081c2d485951909081e06c80ad0b5631fa0dec6cd0dae06f42b98512837b06bc05681bd040e0a5c1948223187e168c62643299902168c68c429780020f0432186330b4211aa111c0d7019a02b400085b90b5a300c6398c7d03a21e1427a8b8116060f1c5ac4207837a06bc06c80ad0c76190c63f8d110b26122a0dec1af019a03640928c13090a344a0d7c1af17ba06f45f880df17ce2f6c07980ad17c201841d68c7917d24b1c90b41bd97ee06f423c8bd8837b2fd40568be101a22f9c0bc81bc835f06bc5f880df17ce02b41d98be0835f02b45f081af17b203445f38175037b0e9c5ef40ad815a03540678bd9259e06be23c8bf681972f7c0cb8bec816b1fb48b640ad815a037406580b504460134049878519b232ac0d781bd18be081c0cb8cec837b16f48e38c9700020f043218633250a30c4876824f1f3a02f20d7c0dd016a16f405691c7192e088c3c28cab037a024c03080cb242a1e5205ac0cf016a0a5c05685bd238e301401d863b0c8612540d79323019e02d460a800109ca2ff40c38c16835f033c6088001015a074460e85c10d9a1b5c5ff8329082a12bc60a851509ea06bc5a64329819e2ffc00080ad03a230742e080cb0b720ca460a92a909ea2d6448b85cd180e08742728293011205345fe4329819e0004056806101960ca4603916d0b9a1fdc3d291ea865301448338292852f033c05a8473183102d605a817f08f2348a05ac09308f202d2103c297019102d605680cb016a31a20e8c41708d102d60cb80c9052e33ca056c0db17a2037465c8479197d0196102821704260192007c5b9040d00361fa8768800300349d3800d0802003432785bb25960002005c5bd257e471c84840018002003c109800b040a085c1d780658c8a18cc2de8a551919003e007800100ca0184102800b001a193c5cc80ad0b7a4b0c61d81d12566078417c824f016a2fec8fb9328835b03940d641d1815a4244194832d19ee066c629400f8002002c32780ad062a42440be832d01e20c54848832d042631040c98c568003002c006864f17322e9405685bb0002343c69080dd001e074496583d117e605f421d8c6326621dd43fc84a50d160ebc65d41d180022624683800f015a00343278b991a1e03746908c25186600d4902849e801f003493f800b068e02d40e8800117e602b4006864f1732343c06e8ba501c60e8421d9297001e318c0c9933118961dc43b38c2507b70d4493b400f801a193c5cc8ba5000202d45f9800b068e074407183a1087602b468780dd0b7a021c0be8c250ec641c4057824f03c2326412b92d48003002c006864f173202b40008585001e036c1d78cb8801f02b4000800b001a193c5cc8ba51312038c09f85bb0dd200d43b1806b20e21fb41e8800d0c9e2e644c480ad0b0a341421d845d17e202ac007851d07b51ba605680010b0a002c006864f17322e944c480e3027e0d1c2dd92cb07a2206c0e88bf10876137e9a78762800300342dd87830c9e00345cc8ba500162624000449f8f1e06c4056400181c602b409f8347001a2e6402085bb252e0f44039845d259e07443b1806b20e21fe424f8d0517e24cc462f80ab2696000460984f5146231220e8c035006e00cc4ad8bda81c71e641968c46816b003432785bb2595002e006864f0b7602d400580e325962fea071c00d0c9e02d400580ad173216ec1e8845d17e62fc45f487110b0a159c0ae40b58d9a191436c86330b7216f410280e3042e0864109820d1966323c65181e303c231e40288785016a4bda071c2050b7a335410a820b0422330c6588c9f00a21e140f18c79052602d60be80b48017038c05684df001a193c5cc8ba5001602b406a8033001a49fc9a18d0c801700343278b990016038c05680d50066137c5d2927f26863322005c0e3015a035401984df001a193c2dd800b0dd230cc1e8927f0876341c902877103a1206e618817d18bd1ba6388815d001a16ec2b383d08017038c05680a709be00343278b99174a49fc0058711133a0572005c00b1a0d038e05684df001a193c5cc8ba52586206c95e80e3199a002c93f8d068017086405680d50066003402592050ee200cc3b187790b7a16ec94b83d1010e10ec05588710016093c08b81e116c9038e056800d0c9e2e6496180d500661b3426f80410dae16e42c28ccb0e22086441f89891a0a48143b8851d0dd24a5c6098073010e28c40718515171a2d824c4d27f001920fe056800d0c9e2e6406a92dd107e49fc682483f811e00cc2dd92050ee220fa40dc0ad01aa00cc26f800d0c9e2e642dd83d124fe10ec0be92dd011e02ac3b8881b240a341c2c28d049037206c10c92d092f7085c1078215193e0c5466a41d181564d2c0478c1503a2318a4adcbe3062a2fa240dc2190426332c18a8c968fa316e42fd85f112b508a602782288f2f06c49be82ba8c9f003432787968f4304fc0988c4a8f33012c0248ca88f2f1e6405692a30f2e05721fbc3f71a111e5e3cb80ac87430e840064799815a4a8c07c8797835616bc2bb808a8bef1d2c04544df827e0c8609e8ccc84e7081480d90908447037494d40f198da064c62940e38d9a1b642dc85bd04060a8419f40bf9a424be468640ad801a02b419080bf04e60ec493f804d01c64e9c078814b0302088c31986c50e76) (ReplayFast.packedGroup 6 0x124c0d78017001201d406488c50ce61a0c25f85770afa15fc4a88937125213444c886e70a421bf438b887b10ea21cc43e87b510562084401875f20be475c27c890907aa10a424784970d221634311819903364d9a249c493072e238a249c8e30e9623440d788df09c6236402088d50ca64cbc467849324c51466382839b2115010629a8749007600fc42a81af0082267c45b838312da075476894ab0a3114d63a488e2835f1d1c4b689970dc61d344c585fb0ca20024465867300f201ec30c803d00aa238c29a88b728120ac41d7868f10be1fc42e281af1e620c246fa4535801201d401f8079049e0ad40ea82d91d8514661e3890e8a270ad4a0488b0835f0c0c0d744f5807600fc11f923289c71b8437688d889c3216481b44a5807a00ec0dc855f0321127e70784e51ef5124e46985fb11a9121e02390d088ff0754a9844698936497a200c5b320e90fd612a8ec0875b148437e8716874f3f0483043a18cb2194c4af43678ca61cda1b2cfa90c5a0912150c65f275d09860cf8e2a831f398c8db8e2280af3a9ca1f8dd280130dcc13089970dca23d401e803b00ae01544718009133e0dfc150888d0ebe0d9c1b2818e86cf00f401d818886cb06ac2d2895506c32dfc2c4400984c20dcc02a88e300ae23d401e803b007e010403d800912da22dc0ea8189031e0df47688dd904f2139476a4329827a37c2150cfab0b8626644c5405784c2265c372837311ea0564194874f05421d444cf898b0b86220c7e182a100aa015c4719143116d0ca6130899716fe01dc03d853d06e623d4150803d007600fc02a8ed51a8e37ec02b88e3116e0c1c1298f2b075e3c2a150c05500ae238c1be88b684c30dcc1308019002e52d40b942978ca62b2a130c26106e623c414b874713210a5ea02874905d2194c2be8311126509863a4837300ee01ec13088ed073e1d2c29e80f916fe1c8c372803d008201e403d861912be480c2d989730df617ac7d38e0d1ef239f47b6887509c60d9443442618fd601e403d861904c2222430d883100ee01ec2c1853d0a4a0a5c2fd8e7d073e447c7b642978e8e25a2130c80b04c209a637d85f11f4d098603c807b280a1b9413080fb04d2186490142698afe2462130c5e70bf6480c4ac42238cc20d9a103d1a306fa42520ebcaeb10ed03165bf8b5c80b30b74379865f00b10176385801305ce0ae202dc3c71f4901661bf876106d1015e161940880ab004c17394c6801308ec33592e8800f01240228e511c6635c4003805500b234cc02e80090cca3f8c02d8e2f1cbe015c71c82531156228c0eb85c11cae114c726405781ca535a004ce51018a015c72b80491c66017400380091fc638bc02c8d33087e226c47f82530b8238e434d8e5e80af0124719805d000e00247f18e2f00b234cc72884090d421a648f68e391cbe393412985c1114500260228d711ca2002402e80591a6601247198e511fc6016c7178e5f03ae258448185c100ae47b4726405d80b234cc00380491c663944336866700b6397c02e840900ae395c0eb890280bb001c33680451ae239448f68e4d001239440248e33000e199c02d8e5f0cda016469981d7087e240a02dc221081a17643094059808a35c402a92ec80af10242038e57087e393202ac0491c6601146b882951c7209ec001805b1c86088c02a92511a6501561038e2b009238cc0228d71052a38e4111827b000e015402b805900ba09848f0826d030238bc6e6830905c90986a0280070cda22e2103c0491c6601146b882951c72081c111c0491c66093c1288fe31c5d081e0228d71009238cc1508e4b052a38e413d800300b6494469981971c3a05fc72e40c5a66a3932004c4751cad001e0228d71000e03140228d711ca23144627847f008a35c400380e5009238cc00480e71cae01fc7288641038e080c2ec8e5f0d56075c1cb898c801300240228d711ca23144627847e801301146b8800701ca039c72b807f009238cc7288641038e184410185d91cbe1aac0eb898c800f01146b88e5118a2313c1038487013d001602a8009000e00140018057061213848f841d783ae1a2c71c4207808a35c40248e331ca23144627829d08fd075e34480451ae201247198e5118a2313c072821d052a0b640eb847f1fc2012471980451ae2039414a8c4f18a239440eb85db013d075e34480491c6601146b88295043a039416c81d7075e38f20ebc26b1a6601146b8824f0006015c02d91f31ca2001c6288c4f049e081c23f826103ad081e127826903af390c717830303ad06f610a886a835f0c1c7004011815a00440d78c3f030a31320d7c011015a06bc0c08187190506be00880ad035e05dc0bf8c82835f004405686d70db2043c03081af0dae1b640878011030a06f40cf8c64837b06140308c1680bf346402f8c34835f2eac62a41259902139461040639902017c6104061807616f42dd836080bf13940004011815a00041e081af01ae06f40088c73197a060c5484011852606bc06680ad00221e141d68c0280230a4c10381d1037a4aa409280ad00be018c030800104460eb46408c71170231f41db84f507be124c3fb8011260d088e14980ad075a30fa103c207035d06f60d781bd040f03640568c7f01ae0ecc65c41bd852e06bc06b80cd181211d41038153082a06f41114297840e0eb414942238d9a1b5c23c85190a69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b62200c2dd08010eee20983bb079d040e2ac8103023924a607a8b72923b03cc96c44fd89a615e427e4919a65e04aa487c05103861552484c2e7035d0da635e8368920705043b248f58842499486148f384365152103c2b5040d025e04b80bc919f105c263459f8e1219fca2d901f07da46940ff822109fa1b5443784352252125420b80e70b3e027a27ed1a5203e08840ff83ed0e1219fca2d84fd0a1e53a40948149107e233c24a46118d06184238cc6e324aa1c62478c587291e1a32476c56b01724842474c2b527c1238e390952e885710ac1df48df806600e46a88d430e22353a46cc2f7107d040608093da91ab00dc01c86f10b8d234e187909d04bd234687683090f361df40f64229860a485a004c0090451233e0048980919b002451842e180120b82465c00915e1130e00484c28873002421c47f580121fd2462c00912f113f600484fc91870024a7948c18012464245fc009202d22f60049434916f002489c48b180124612456c0092171136600484d8915300249df48a380124f7a25cc009097115560048554914300249d9489f801241ba44ec00920b5226e004937a912b0024888489380124a0a1bdc00906f521ee004922c90df002485b42c980120b22435c0092165216600490b4859f00241674851801221ba427c00920c920fe00490209037002480a48118012404230fc0090c3d1fde0048fcc806300240184089801202223f6c2551f291fae12a82511a591f5e12a82511a711e96133835124e91e56004841520b11e3e32e94ee801b012c006476b8e421daa3c1cab100010a2637082888baf19242eb47698e56411a103c233040d16de33085b68ec31bbc42746f78dc22042211c37d08451ba632d93e883db04bc0f646a181ea4b6234dc3f3266d001612b80048a571c1429545d389aa50ca1ccc57d0ba50a161cc82848d330bcca3e435580260d52347c01322b1193e009931e8c7f004c982462b802648ba191c01306450c7e009831e8c27004c37b4007808e001a146c1970519176e1c6862a8bb31beca8145d78c7243f22d5c6e72469124e3718f0e88471bc47d843d98dda108a1ebd2b700010a1611d905483db03cc08b400d81ba00320f5c43f0925048e1a2833d02124f12090c6691fb5030e0ca8d6e8183030448985ab0cf2263c34388cd0c7e0134036804f00e2448c45d82d9056a367471b81a503323c441d58e8e818316ac33f897f0cf2263c34388cd1126255c24d82851f5e24b40298051008601340278e551df63e046df8121024607b40f583d707b2030c06042858b5619e44c7865512ae126c33f897f0d0e2334337804d00a6014449f872108423bec7c08dbf0b9a0a14428868c8b57013402985a9091a123c21484331226160449f85ab2296268a2d5c73b00de014c02780730d821b1c9f545a98c6218dc24745a3833a069471245959a6e3aa421f8ea68b2706740cd8d708a6b0144026804f072a0cec1d782a48a2712a4867848d25d6482a27ac48929c913be0a39303065d0e8e12a83a289d3039487a84290531137e01984de894b053ca5e449381aa4cc2217c6fd0a42496a1b5c66704ea09bc32081cd174d0c7624d9061205620b4a7641e38cae08c415a8258835f004c18e407b826a04cc79e407996fe25f428e8ac280ef13bc35784e880eb1f7482b8827111e151c310873680ab19ac1378275038a078a020c0090972448a01fc009009e3f3a01ec6eb21b900ee014842f29964a34235400980aa002200dcd7f050e3a1200cc64b08cd005e37694508013124c02081af002e267c4c5801911ea4d4c00480171196006447a8493035e267c4418fc3071a08da00cc041002e262c0d7899f0ca6124c3768009119619cc00d801912aa00ec45b84f5121e430c24d936a807706bc4cf800911964eb44b6401b8012232c15882b5281222da00cc1af002e267c00488cb092601dc03a807900f6006448784f5116e0e0c1188fab275641aa00cc017035e267c01e803b037212940c485d71275005e00480171186005c01f801b05620ad4a0488ac802f00fc00d8017056206bc004836a802f005c24986e700360ac400480770032144c1c99409265e225409588bd1f561bf4444880b0e0a0bbc3a5833f117e0d1c8c44513807e005c00d82b1056a50241c9932f113a1bf400c807702561c14177874b1d120cfc450889f068e439a271c65329b5005e01f801b056206bc004801706d7144c46240178d0600f401d8019002e1c141cb932f1d120dac0b983b1031100fe271804105d2124c03b803d007e01ec3828397281a4cbc4a3853b123a14847018edb06123d1a271c041035e260c00488c100361a0c2498075002e0e2c14180c9071a23b43089361034e22a41c18daa80370e5c99784e30d06124c3828611281a0dac1d883af0036502403b807b0a76002446188bf117a225429083831e15006e00c80770256124c37680410fae002401e803b003601e417791a7068a08bc0f482030322069ca28867311161ed414583a10ca650721d0c19d034a387a1b5c705003201dc09584930082002400d8079067e0cec177820307420dac915888929b600244618a8111790dae478836b11d1138e0d7800900ee006400b807b118a138c1a38397265e24a409589910e0a0cfc3a58e8905de254429d893702e623cc290815f2259138e0d780411306) (ReplayFast.packedGroup 6 0x3ca25eec04b009201146c94bb3804e2eca48ec41512392f6e0cd81991b5d29560258a5493ff17ec4ff4b73971a2dca1c4c6890b72183c1c44bd9833638125e9c02927f92f4674081931cbd2e763458b9c92df291c4b78438976b00041378be7196a330c4a38c8c96bb10a424746058bfa18142f98bb493632d7410882191dc9063e4d8818e976700ac0b94ba7806a00e47034ba590d601fc0f34811821e20425d0c1a11cc12e7673c81931cad2d96747868b1d69168e6b585a31c892c9e01c80dd16c926b606d8b26831f063c4d68d73034a384a54eca9d164d2e660c9819b1ced1e5e06d8796953b037c54e4b8d842e083c10a8b771d992e065c08f1907e63c6a5c0c3ff07f23c525b9cb7716e5028e051803096ef0c944f34b73842208647614b6587f641ea1cfc39f06752d7676582131e890ca64c6832896b338640cd8e7292e701344b94317862e02f24d8c9ad136206740cd8d5c95e307741ad831a819b2bc46bf80cd1a692d366c285a31d3d2cd60cc8d9e966701340708088964f3a2c8e88d9895e303540678d2e95d7106429d4ab18ca61b845d94aa1a9f2131a54ec0d11b092a6e30b88610111101e029840701112a367c485851f19298e2fd85e913fd02be12980ae94ab01146b4493b84a624ea4fac0d101ae34aa48ec57f0a751f560cc8e5e8eff039c4cf477b880a4b9a001d071000602a2284c0eb098d102e3329534835b06b43bd89f50b06345461c85851a3e102c97041ad8ef627d42c181ad1a2a161495d8d1e835b334c3bd89f50b0634542c28d1f035a142462841ad99ca0c1409b891d033606640c9877f19ea306c63587d5035a3f5c660477b8ef6321a284c40b0a1228c60a4853a8ef73454518843b1a4a05e40c1818518d630e45fc8ce501ea036404780ab0ee21dec96c83b119a528c639487250b0615b469249fb8c8e18f424849f98e4e1ca42c049f78c66190c23349f58c7a191c245431380260c4c36e49f384ce03a24f3c9dd13ce085c1048eee93cf2774773820d1e1127761058219042a3ba22c7c30506123b1a22bc58f08ae24ca456c2ef115927467508db10332391a383c7070a291da61c891250ed2236693888d8937317ec4f449b19c2e398c0cc8d74935b26b40d181970342357a4d6c18f032a064c6b34261934e09840c98d70934f39a41308d8a933f103c263499d802616e4384923e9333464c7fb91b0932f103c9074991838a077a4c6c13b027e05046e7498b8c7a191c2474989806a4b324c1c1071f2d09860ca82609303020ca214979823e41340c981991af125ce072808892db10a433f848e92d3013c028833a92bf057ca57919e844301441108088896b1bbc7de8f9e895f12d4257808892b718dc318804d00a612524acc6ef0de62a624aacd4907eb0fd412882571a810fd61fa8d3c92a31bbc2e2494784ae24ee2e0843891e3020404382d89093094c6a347eb8fd636341298d30903f38740cc8d7a80ef0f1c420880f00ed182e2e083ff0c151dae1c68a168e7319e493d47199d9e3c9c1838df6887310e44fd45cf85d6078221cc4390e96279a21cc39708721d243a389f913ee1b84a6a8889101620544fa852101f6253c2f389f329321c041ea91d71d12277221cd32f13a110de21b843889e71bf4424880b13a6173c27987128d1f492407d40158c62005217ec2fd071e400c1a8868f26c90bf617e874715320bf43a39361137619741b98a17200605645a78a890e9a2a9455485fb11d2524c42e468f82fa1a3a38acb7f21951ba640f908e8bbb37fc1838ed885fb4d845a787470e2a23c417e8b85172a07543a38b4f170a1bc449f85690ad62df458a85250bba54448d382ef0e7222b217ec4cd05f917761e390c723550bf639088f10e2a0be45a78747234e402c801864b0492092c0ac81e50ad20bf40ea86e90ed6244c59d816516fe00c438c8b310a861c2441290892346179c1f485dc8ed715ac38a47198cba07542d986f30df617ac5bb8719107221043b6880f200d0bf62b58bc316fe25c40ac86f3165205940be8f9f0062208c7fd83c10ba62d7c2c085170dfa0bf468d876a91e31c543a38a0911e215a44f848f18e8e27ec5a789e50b0615ac4e787f196fe43da38ac7470e2a27ec8018b4f0e8e2794504874d140a17ec32881590fe2273c334874f0e7625f436484cd16fe44944d38673234e192c2a188f1104a125c84493e508c5215e39093d68fe305643a3874d140a2d3c9f189e48e2b1d1c38a8bc30fe21d3c3a38b29200605645a78b850e9a2efc5ce849b0842151481595148fe31d1c5e186e70e9a2efc32b8b4f170a19a43a7873b0d9213345bf9125149e19cc15a88570fe2400a42bc825104620ac402869109ce125c1e090188fe305648c98b848e2b1d343a381d5200605643f8872110ae0ba449d873b0d9213343749125167629741188673056a1c5441285428e2b19740ea90890f561c547d2944904b524ee3a381d502b21fc433486e91675215e80181590fe224ec0ea88570e9a1d1c3a785e717762f2480587090bba00545bf8edf1dc6140e2818516927717ec42bd1a310ae20e23f8c65d0e9a2d3c3a38b91172a17ec8d187f110be2d3c3a3874d17220dcc4748a3e926f19749de48a98ae222a2499c08522b50c0632a849b2a150bfe4d6838114c50bf617f82fd060237fa17fcde305fe)) (q (ReplayFast.packedGroup 6 0x3360ec88a1072a033204ac0eb012903360b38bb3126604ac21982e706a2242418f817b026611e406641338aa6243c3678340819b136406682e700260be4394854f08e6267436e83371636279c07b8ce5294a295409988df1329295652e8a2f14a620dc527413394aa333466b8765027a04cc7134ce59b2a38c40cc8e8699af2e0414083f8999b368c1408f0497e3149428e8a32976724cc65d811d0a120642468d1990ea52286468843306a2242445081db0a9e11cc449829f2a1d23460ec893302ce04740c88509086623442a987530d8e4502468c4330e52153c23b829f0cf7224c11e864d0cd61d4a26cc8f1241d076644a81d885db12f412681c9035d0a7e2078409077d076617681d90cca51fc05c829f09b210b439488d0853f0764176866528fe02e421684630e522344165867b18d2224c209829f192a0ed2468d3790cca118c34bd27f0bad0bb625581d983b20634176818a886f06bc36886db086e156226ec3a5031d0bb617680c3a3c24ea406142ed8cf210cc333885083b32ecc1a888d103b213045d9855102ce13740b58729199a19e417680130cf232ac34483b506aa24241739175097a1b7418f864d066e05ec34b89e701ee3bfc7c18ead1aa63c847c68bf10092100c019825525550bb634f864d05da12f40d74ccd85960e541da41d991a2059c66681d899a735547bb8ee1128e3e3a666c4b1096e21ac665c14d1fca0d6c08e4bb391a2332a0ecd26f072a234425b84b1086605ac3948ccb06aa242404481d9049a2eca665c74d15e6332a64ac35906ae0222468c1670e5233342608cab09ba154464a823d11260b4433386790d56093ca6783bf07d2103481f86150106089c8ba885502f603dc7048e591dfe234476f4ccd82ce10cc65484b1047a155444984dd08e6543a665c0f71ea533267b48f630b0a3a8a200c7230801331e28e90f699830f5447d4b1b9636233a65dc081010a04744354cb9a752028c0c54449a752112233dc2430cf50a7e33c84330e5212ac332846328fe0a7c3d94bf197e201ec7144cab9ea63a6c2c28f4e898332ac75944bb898212ec044460b8426182a65bc23d006132ae7c385851f1532a6394903c994f362c0d28e2a97671a4c5d94c958cce408a129c30704a626a21fcc3f907fe0fcc6de4bb38d3a1932051cbb317a604140514c8d883210543554c17991a305a649cc93033606646d94c939c9206746b74c8d991a066c0c98e74991b386c0cb8e4886df0dbc8f08c8697b32f646e64c878cf21252642c00107fe0fcc68643d9871a0f624a1c943078e23f263ec1dd011131ee6268c650326320a638c04d00a61232635c1ff00611afe26686be85db0bac176824d118131a633294c093d32bdc1c68a58934f2a945df8af713d22812078c0f119110f2e21482990795207e7d6856c87bf1fcc1ef426184c2207c4d348b1a22a22c23aac755190d317615a89ca98af22f419f48e98dc2403a01dc0b30075048e36d8122865304dc19440af81ae02ba130c15904c11a0632b88e8813b02743404c0f981e02325f7c70517dd2336207934c86df19e41b745d3809a2332218c4310ba50b9601b82e498a71b8c8ea44df81aa137a062c6e501892576338895c913b192c44e475599ea065c63543a18eaa0e846b1819b1afd10962128eb2984311e42fc41f583ea0d025bbc04b184118f631e864709292dce39b86eb22912a863348aa0964b2ddc5b943f99b720fe46db4609880618222e2d2370b891c6e7c38d57087e3dea340c29d1fbd113688986811fc61b42151c71b16490a7e1e0800105460a7c2264c518c6218e41534c4f917a51ea623cc4701ba036c78f4c479d22037c7554bf1827a04c471d4bab9b923acc0cc8e5c973b37f46f983031bc12cd601a90a08b9f194432b843883cf173c0f34b2d988e3aca592cb2d16491f563ea8eb694c7298c21c4979966a3a42066c97901992e36210803c966b2cd471c49ad935a2fc2593c89b06452a76000907b164e0fcc68244dd8a9e13724facc31032126b65ce8de70606375a2fccbab0bf125ae4b58c0292f3036c4fa4817935a2a722edc4d10bb512062408816833f067c0ca81931ac5067e6bf819f1c3d030e5c6897901864132623ce7f03263972622c64b091531060cd819d1ac9179624282950bc930e671481a51b1130ce21984290ad91f563ea8dca812b025405e40198c720062618c54b0ad930be60d818713ed2c3e2f88b0e9843011c7274c1b8c66190c2314c198c66190c23545cf8b9e0c7a199c333055d173e2e7831a90231b6436b881097a31d2c28b4b9d97e20c241828eba94ab011c52a4539810201f429c4b8d92f2386a524cbd1173a2e322f9c5fd0be629225c6ce39032639aa5b9cb73171a3aec1098f0896cb2d947544c179c523a8c0d08e66981f4a543534c0b88524eda141c27f050635f2604c13d1fe1301e319864504ed3016319864504e92c8631b91628e3b18c485e41518dce21a40a8471b8bf617c459046ad8e361ab438e4bff8ca22ff6371925524b52fe641f848e97e33af478183071bd12fbe1cd91b484db09b49a44be7940e0dfc4e34929993e30ec636892919a92ede5db8be71bf20c1c7694bb797ce0c141818dde95c3194c92f8be888bf2b8422f8bb6941f283c15a84390bf626da507ca0f0bf6284a5f4c6ed0b852f9e7648def0612) (ReplayFast.packedGroup 6 0x2de0418007165902d66df85851b11001e0418007098212ac3a94007800e020c2608095032203fc05b8169016a039c23880c9072243643b492710db61a74018829f098d02de0418007098202540c880ff004e54fc0418007098202540c880b5a7522eaa003c753004e001c2c084c0800f12ac1688667004e001c04183a5016a02dc3958165047e49c446040b7813a2f4c46640b5832203fc099409d82f6127c7c54083804e1602003d361004e160434986a305a2199c344824f294a3d0c6928f911e4a3acc7c58f7b027a085465c80db080a00e40038f9480ab0d4408e4027804e03a40c68055031501ae040952680ab3ecc98086c72282030a013c027098222540ec816b0aa2153c03583dd075e0e9402a91470ea6401433486c10d9251fc231927f0106230c9c3809d0689020e66489e925da25b430781ef0742324c3458b4c80ab0764013806b07ba1d4c02a84c10aa252141d28cab112a0d641a883572792183c0f7808305d22f24a4e8bbb152a0df45714055874a33241ee889513d20e941d784c10aa20d641a8835700aa020e0b3811d1976064430c8b3303de09ac38481ba80ab450433580550d821b2497680b7068a0224192937f04e2123c1f18fe080d701ac0418027098215440ec8729016a03a433484e91ff103a60ec8752816b0ea48a3898122ea040a035c3b5072a009c041889503b20ed41c591470982154465587532a2e19a4a3f846325da49fc4b6860f03de056c035898506fa2bec2f88acc8107009c04183a9199213042a7855102d632ac44a81d90ea6098c34382c3058e228c07493a9016a173c12194e7059203dc14d81fd07c6179422686f90da24c3c2f381cd055e2ca45fe8b3a855f126c2ca819b1ca50a6e30781ef0546126c7c142438586228c9d483a909820a6c16186870aa2059c65d939103fa1214a9141fd8d0e4e1c1f48893048607f415742bb84020cea14dc60f03de09ac14a833a816b1ca45028af706fa2a944ce80b484c73324260854f0aa205ac0b38729270627a413191ff114623c49d4939103de2674135c2a31926126c5a642639992098c9d4811d130203448a0426393d2064445189f304d6098c326867f0c1e07bc151849b176e2612066c013247d020e06683b5004e07641ca875302f613042a781670e52079c14d8709133a32ec08e80830c3206ee0dd92ae8537059c0bd875303ce183c05a806b01ee295415a8f1d1d1901ae9048a6300d5079e7df826f23fe08f4a41415b85d22f24a9289a6819b07643a980cd063647fc0f3807f10d5033601381d9076a03341ca886b0102130403f8619174a06448f0855102b60a6c33f80b48537123c05a870903770fa404c81ff1125056e5b28a8d1e3a283c3458bb6819b009c0ec8753032213042a887292282521405b86c10d9243d440b80cd04da0c9433f84830682183c2248085010604b41e992fb037603dc05a815b174e3dfc77c93091f0907be5468eb4819b13042a88753290a064405b90f50cd64dfc138848f047a224c1f4860f01ee02d4066815b89360a8c03540cd976e26147c240b597920ba459b8837177d01ae5468eb0804f0764013806b1f661d4a035c02703b201ac23c80b480d701ac1d78027019a01ac0ec819127520ea4081c753200a03463609354819b01ac0b3802703b21ca44a4815b016a02ec23b83430486071c4c0812b07520cea035c02703b202d4013806b085a0764066846b0cd21d4a066c477004e12b4253806b019a10b40ec872908a619340c8816719960ed414d819127521d4c80286c10d920d02067c0cf1a7e095c75f40cf84aa094469d406b804e076403580b5a7a61d4a035c02703b205ec05c8949019a05ac216843b092e2254394854f08ee11cc1df84a702b60d0c12184bd038e07245938103192a04b404181bb076a055c19c87810dba1b7c30b80f713ce377405a806b019e2e041fc82eb050207bc3cf87b7057e18147c640cf93ce2f746ee87630eb21f0c3cf82bb03de33343b289ad01a2033a15dcef51e023bdc75c83b728c9034615a8bc90cea2efc2e88bbb0502371a067c7670f7610e415d8f950ce6173c53185c51e8241e470640b5816a036c0678d9a816b3a340688d8680d7279c5ee806b17020bac66b81ef0f3e1f343db834d057e17cc7a0406b9fe601ac79b8f411e7602d477542eb9dea0ffc78041038172059c0958c950205099e0cd819d1ad9040e1a086c1200a1d4a066c167205a28e405d823d081e064413784ad2906046c63e402783b210cc49980cd031606342ab81030a1203ac23c8087031a062c0ec8267017a009c9d484dd03c210da133d1ff0ea5033606681d91266059c095843304ce11e423d80e70aaa154c4cf88cf21ea1b6c36782eb075e0cfa19bceaf0336396a175c2431eae0a9c0e188d1012a0fd49048cd284cf03340ec893302ce04ac0b58337132e0ebc0ad8267176613641758687048606bc0e182ae84cf00bc2198729047a099c0e18909023a0644135864d08ee154c3678c5684cf08f42198729276a04740c8826704d6072c32686db08ee154a19bc0cd03b2059c1da833706a22eca0adc4330aaa224c2a7815a866f03341da81d902ce10cc0998509066e10242aa8553092a1b3c318937f22560c94091433783b2059c06683b50266252421987290a9e11dc23983bf0cf504ce0c8878704dd))) (q (q (ReplayFast.packedGroup 6 0x193c93b49338c6618ec35586d11492243e353813501e21a4c1eb896090bf234436c885f1a960ebc18f8c790ee616443a888491185217e32286d90c6616f413a8baf121e0c7c0f285911092217a487c6330c762ebc355864504ea1bb44618591109123e600080491962328c64589651959234600086d90b7216f40c388d1214a471c1918751075e4b1c46fc5991a42139461d48d18ace16442c18baf11a202368f0808c91a31b440c3838702fe1a9c00080390c8a18cc12780b104e2329400588d125da09ec031907b0f2e012465048d18da20e1c35380010072018c960907a919f1bb418f48cd98ee316c0ca8c0c91870e4400083c10b7227ac40b8ce705462c8a111c3810445230668586b691432124671486b887e0d8c4de485f8db20c7c3b9839100020f0465a8c2b19222fac4f58253198921260008d2917ee251c64e4817800232442e08ce68417082c10c820d1945082e66a820b1961137e0008ce717d6316c1ff84de83d7000466c8beb03d6316a059c0b302fe20423f6c56329b102be5fd8c3b193e32c4057825523ea43b23f0c0010072320c6048cce8faf1b640d78bb524ee1e7c3eb868b01e11f36128825517c516ee2de85bb0ada224c0c4479ba3c2303a3bcc1370262307a09ec137027a30a2022c0450f0a1e62171d2dd032649dc08bcc490b0a312a07ac6a7000200e405692bd25ba1e8407a81170efa1de43cd82e304224b4a171c2e30ec51f0e0cb92dc81db31bc52380ed08711eee027804d0bf11ede4a387a08d43301c35080008f4332642c28c968f3f00045f58c911276339a3c3c6430b7a16ec2b68c3108e2224a3bdc6cd0dae1b64362856d0afa156a3b7c0ad18e6035c5f04769986205fc1c8470d80024b8c3f08c5e8da74bd45f045578da61b142ab85808df3300c609858518291bb62de91e48da302b463f80df18e51ade00088f9078e245a1f9c3f300011a4e00080390ec641ec8388c7f18aa4cec5f045ef98ee04fc66e43218d2617bc1078c8e826b1e8409a414182820c8464040458096011460846a780020fec1fe8d0e870f30941c346a198de31dc5f0894719111a7631d863329fd05060a0813f18e91a4e2f78cb2826b320409a8c3e898f01cc03684c68d0f145c003467b9fce242419d8709297d19d62e6891a8a0f18ec31985068c8301cc03886848c7f1c2c066850b1fcd17ce4fc85f28bcb27745c087648a0f141c2f246318e523f52302c4850a29180e2ee821d067517ce81d85808bcb323451843f587ea0cfa2eec33b24e6080a2e8cf711ed21c4479a40d581aa17445d08e208ba3066c0cb8e148b9f3da46e181a51cb117163a083b487e70fcc1fe8d06881b1854040840d0bad167e2dc8729086646ea2cac26f253e09d22c7c71105d1155e28686a709dd15563858c568aa3278415a8a3a8a9f3174514450992d631ca27dc21904263b1224fc49f1ea913ce17b810e89b338447c684e51ef90ca6025804509b236ec6c88db712ca36f209cc329131a3a4c09c813d1ba113a62dc859e89bb39842c28e708607163c6ed83031bd9136602580451b4112d60ea865d04bd0e9e24d83a6893f3d442c28e9c891314844a744838be20c02240c5f109e6217c180447b8ca21712238c04d00a6321a235cb37096a2efa231c5b50cea238a229c709255e02641f48c6a889b2014a0a425d8cae0ad4118825c889317ec5ff443788be4fba1fcc6e10e25054616e815086d30da4a1742a18dda0a821fad3d906890f8e2fd91a287a717c455841d98bba3cba061c0c303b23a921e7c96918ad0efe01a914f0d410e4600083c113ed0d3629286b6844b089419d41df844a077a1a1c51d0a4a2c1a19ccc550346300a18dc5250a3a29ea0adc15b1cca3a840d08e2685d708543f642bf81ae085415e413382660afc75042c9881e449a15fc1331cca068c6c342bd84aa1dbc1d1426381ea098a157c19d0346399a049c09325da07ec01840c383b2030a14dcf6b1cb6068473d428f89164e3424641f58d9e1b6c0fa426b85ce0c7a0e3c1c7051e0932133c26709f5098e18282bc83fb07f40cb860283fb39dc0ce8d7a83b307640fe424385964e0a0fecb991c3907be38e938483cf18e432086aa83b3065c0c98e4a83771224072869f0901056e8b78b58826704cc73981951b6104ce0cb819d1aed001e09980070b02348a099c8cb000d040e11f954281df36d472581991d4903a66498c392959035674b8e3f032639b2067c3512746242205ec69f0769020e05e80830706270a05eca8f14ca0e044d7408393de0df456e402f8dda0b743864007800e25f2013d4db1599001e0038083004e06340c584c10e9a02f4017951724ee2cb205ec18b0cd6036c596409d9cf63abc0c98e5a805f4c5407589330a12478405e8409092a009431891fd0239009e0418007004e02742608f570e9a064407f8d57005e03a479281e704aa48247c5402f9aae064407f84c11eae1d3420783d3079e49fca8b9133005e047493b863f290604b40a68b770c3226c40198eb31f163b8c7a18f9101aa033a074c0ff075203bc081811d2a2e47fc8fe9365241e136431b80e882070214550893281d31024a9f8fc4813b020c26080070e9a252404e40dba3fa49da067c3030ef5015602a83b4816f033c76a88491e15001e05b80072752062a05ac0b51b85030e73481a11c55) (ReplayFast.packedGroup 6 0xb94031806103a22d9c63c86a907524b1c2cc8c8919ee11e40ce8c1c814b190c32280a480c3018c1d9806303d61b642dc82e1021e0d3c2f690a505ca06bc3a6806124ee0a4a030c6d9035e00041e08c27258e01842cc86a11186345c66a8c9f18762fec056813d042210fc12b800510e1043e170806303d600041e082e51a96038c0c3817d185e043c8f385ed023618ac167856d10b200041e08579090a145c20d410f80020f040f5806305c20b940718c2f02fa061c6a5810f103e145a087cc070d421b640d7810f19ce13ec15f410f85c6020a071cd4b055601865b383a902fe038c5de86d70db2043c03085f8861b339c6448cd5193e30ec63680ad027a08441df40e398f24b1c00083c112fa038c3e98bad06c61f0c5238a6685cb0ebc03140e3a5ba3152031c1eb00c6038c0c3817d0ad6060c18682e508f2216407e85f885cb0b84319876f069e000401c83c10c7616f4355832101e207847f181e522ce0be408c814105ca21644be92c30fa61b4c076848504aa1e642f28cb281e318cc31d86ab0db22ed446181af0f9a49dc07680f0864318cc31d86ab00020c545da88c30f9a0e940768cf71a2e2fec4358c6c861b03d407143018f9a03b2172c6330c761aac6448c7519020e242c740e380c6060c07140ed8b7210e45dd89ff13f9038e03181eb00020f0431d86430c6605f4071834b0a2e4b846178c8d0ada53243a940e380c6061c3b786450c6609d40be81eb0b7a0494076847307e6038c0a083390d120b940f2811908f22162172c6450c6609d4000803907822ed4190879f0f9a10e47ca804b1485038e0f58063030e05f409280ed08e60fcc3b786450c6609d40008039062a038c0578bb512f61e7c3e682e50d120b047ca87b9027e41c463183a317e50b9623980e307e605f40c381eb0ea61d04172843b01960f6c09a40cb90e2032a172c17d03d61dea076c63b0c661aac19c86330c761aac3228275062a05345da88c312f61f343a9874105ca03b409a80fd12310b962dc8049115622cc45286f7115d03b6353876f000200e43b1869320e21f4c3698adb0e1902960048479014902be322863304e200041e080ec80c707ac36686d900c602bc5de82a987620eac19f40af815e1d340f58063015e2ef4008834f0b7a459c0f0914d0ad64a542dc860f263632143cd81890d422ed446187790f9a10e460783d721ea327c8e2827b05c902be03181eb0c7618cc05782e10552323413c42a98c8a18cc0c2827502a606ac28d86d90b72183c1398323176a1e7c04187cd0b121d4c1d88833123a4b1c41583910b3226d44d48301136509ce36c85bd119e0792057c06303d609cc28386330c7602bc355800107820aa4a5585ba855305fc610427380c607ac19c82a903d6018c3a9833902aa247413982ab8ed20622139c06303d609cc322863304e2018c0f58bbd01661e6a154c6ed180a02c40bf8bbd102109ce20a920c815f07ac031841922ce1a12031c063030a191431982750db216f41d8831f03ca4b1c09280af11be0002092c5b90c1e02be3a4808a80c7000436c85b90b7a02bc1a78063063e0794963874d0c1e237a031c0af0ad60d3c1c3800100721b3431d86450db216e42de80f50dda0aa423983f301c60e9423c80630556049405693d904e6218c3ac84f10fe61a6c675819d18210aa6057834f0aca15ac0f586cd0dae1d1c1d281250b020aa42e98604855318ec36686450db216e42de82ab0aae0fd2092c5ef031103d62dc8c42815f07ac00083c1015e0ce407a817f29561e1a07ac6330c7603d40f580af06721aac23983f300020f0436c831f164a0e1c2de818908b20ed415491e103ca0ca49638125015a17e40008039078216e419a89290eca25141868a92855307ac0578339031218cc31d80f50d5611642b6897d08e60fcc34486d9063e2c941c3824f16a60c943cc8479055215e4284800100720f049558a90867317143a940af81ea07ac00083c10c76191436c86330b7216f419c817f18621da413a843b08f21bb41918bb50f3e0e94a5582ab27b202bc21b85990f060e0c21c4339874a137c23c83388bdf478419cc00107820ce461644df86a207ac319863b01ea1aac3a982e103120e9432292b304e217bc059832d054e4bb426f45ef8d9a3a242b64509990214245f840f5870e07ac00083c10db2003c3b485ef063e4a84963806312fa03d496a87a104a22a422f7c351031216e430781eb05c21d241d2800f0c8a18cc95082710bde478403085630d3216022f7c6450c6609c426fc8cd01060ce45d643858ef61d4a19cc339032e067460041eb8b4216740dc85670d4e160c00085b911a2217c0be81eb1a960ebc1c28c7f17c21a8462a8c89087e17b404782a3049e41ca1c2c1411a961a9c2c186d9015a06c43c68591075241c43e08ce3070a17b40d792770bf21e1410588f90d250e1612787730e1a0be45ef8bed06c60e1215fc6a100020f044f585ef102e23fc26f41eb90be0b840be88d10ace15a42c18baf126607ac5f08c7718aa0e2463982bf18e907ae0a086450c6609d436886a703621e3483881eb0fae534c4f3869300922f9465083a318b11f5e0a086330c761aac32282750da21a9c2dc85bd24ee079459280f1121e1a4c21b85990fae0dfc44c49338c662ebc32282750b0600041e08315176a25bc4bd85911266)) (q (ReplayFast.packedGroup 6 0x12e02581fd1cd2068c6c5404b83fa3a92022c35104d5010e9fa8bd6808325a42aa402f86fe00ba01cc04d012500462c180f6801f1b6c458400b8d9e048a004c5830e2900162b38040800725a46274001800201cc03785f70a7a017c000c5f7000200240a9863b0c8614f428b88470afe022a000c009000600041e0800b18320604002400b8006232c68c85f7001218cc362800b1a4e00140ba81810e76319400886890766000c5fa8cdf197a019400740118b7201141eb843716fe452c5c1400b8006346400480010b72183c344800502ea06046328bf5011e0044688843f01b24ccc3ba87f9001500460018cdf0b72183c34481d1139a32f4102800f81ae0af2005c00107fa1282004c003190600242fb805f001613c4472400b8c82014c642804f002201440218003000200e46268caf1a12349c098820d076e17341ef87588013000c64180ad001217dc00083c10a2e45348b384f106e2003c04487f5082a34246888d2300960edc5de8c4d0262002c60d80608017012c00080031a4e0ffc01c843f0d362fd43f987590432085c109800b199e32f43d28c9a80c300040018d2707fe320c056863b0c6616f402286ab00c607849c58061049e1a745fa831505a6082c438406380020ffc00180390782280c64d83c904264402030c00327160642007c00100060dc469383ff007204b40a78155029230d46678c4d01e60864243400980020f04001800f183234642728c35250a15bc0048c7a801f000c2fb800f12fa4a9400086cd0dae18cc68c8d2308e60184031851d09ca2dfc1e38c3516b6036c28a4063800617dc68c800116fe0f1c5e0914b11962e0a030c0030bee16e44be92a51906346469184731a12012c09f80ad00020ffc01c86cd0dae011415183430d5213945bf8515197a30d4305821724ee326c17c83150fc1003e00780031a4d003e00785f700064a944be405f8a5e19040298051009e000c2dc8d27195e34241fb8674808b16e41518b2317762caa002c05f0007000c039800504f2000c030856b0e9a0112030c0030a5e0014320805300a201c432286d90c6616e42de8061030606140bc8379076609d40f08323176a1e7c3e68083114e48243f34045809e014c3208044800b000c037807300c214f4001864100e216f4002834f03c201840318053009e01bc0368073000214bc2b5856512861adc18b80bf0d42019c26387450b01019e00087d30f6e1b4a002c00300c201bc039853d0006013c02680870006018403180050c8a1b6403387410e923e8400f801d00e6131c96b87ec80cf018400180630ea6019c4408c3080cf1eec00140058c6618ec0018641000a1aac1d792da800b000c0308063009a013c32286d90ea600143a08fa100ce0ebc071808782fa17e2033c04f026a1904029801100a2010c026800100724afc1c48a9d022e066437c40638c82014c02786cd0dae16e440e88e51a16249c48b891b0bd634a2030c00300a6013c36686d70ace164440e884b1181011629780050d6e02fc3e883d712cd0016297864100a6013c2dc892112c625d45dd80be800716e40228003000a061c030834f0bda42944504061808a1b3400281eb0c760184001818700c501863548060800b000c0c18005069e000c02281eb00ce15ac0c3817d05c202943a685bd011a0784043952a814b1dbc00083c10c7618cc2de86ab24fa0c8407881e11fc608148b38d1d02822504349408d976a338c1808d2880cf03d4002c005000601140f586cd0dae191431985bd02fa09d4031834b00ce023418a81e51fc6046442c84750a1e4ea48f4408d8c8a18cc13a88a080cf001400780638db21b1436b80450d9a000c0be855b03d60e442b64005830e000e00283b30005001602286450c66001413a806304e62ed4424879e80c71914319800504ea000c02286d90b7a13dc191800f07620e4461b8cbf193a33445fb806704a500160c28003800a01140018063011a31e460388a0811b0ebc00140678002344c21f8bf680c718ec32181d103e208aa002c003008a07ac00286a9000607ac02280050e9a07ac022800302fe018c00286d90d8a1b5c366855b0c8615b44be80b31a3a019c1b740058b7a471c00286d906460ebc96385991a51018e0f586d90d8a1b5c02286cd02fe156c1a78645000616f48e3883b0ad901868a98752800b27b40e88d1d12f9000e00080390c8a18cc092806104ea1dbc13980af176a1e7c3e68439000a0ffc03280ed0b821a245f18c23058204dc3dc8003255500163e68001193e30ec5fd91c5041e001409b83c51311018602281eb0d9a1b5c32286d90d8a0184139834f02fe40b42ad856c80c3049436280610db201140f586cd0c761b5c319817f0ab6023496386450c6609c436c831f00020f043f285991986339c64f830d04a2225a030c04503d61b3436b86450db21b140bf855b00c6018413940638db21b1436b80450d9a05fc2ad812503d618ec3198063011b1aac22c874d0ad9018e322863304e2011431d864300c64b5c22c840923c21252031c6450c6609c402286cd03d618ec1d287430ea615ac0464061869e40b42b6404580c60ecc031806103a211cc642804503d60b94087834b030e05f40a086a90752046c2f6824f069e0b0c1c282d3014a10ec105801110e2032c5f0411b80c20b9408786d9035e05f493b8c20821f) (ReplayFast.packedGroup 6 0x126c1d381ab062d0a1e029804d0731008e1a780230e5a01b43a940c180460d3c638806d0e5a1d4c39f86e100a601342be857f091e10a40609451111a1d7c14388fd125e430448a428790c20a1c480848905050a1e24d895d29da246a060c90512624304490406d80460d3c3a4872d00a601340608c3329f9008e1a78c7106b6008c4d1874912a601bc0368051009a01c403989870ea621843a0873f153625dc1ae85f11b823bf47b382870695008e3a68747069e008c1b1836912e217ec17f43639296008c48283630aca24c429290f712c50d8e4a58053009a0d8c2d4873a86c7258c03880730c32014c02886c10bc620dc4ba4023804601cc1b1435b86b6264c174834f02ba0d3c3a3836906ce24d4298896686d315940604367804601cc4838363a26610a48e1435d80a6013424d8b5d12150d6e3a68992869f31c41a7857706b90d3e3a58c71069e15cc496434f869e266c3a8898f0be244da1a7cc7106b60d3a1aec74f13450d6e02980510cfe4e621a7c57712fd0d2e29a88c6867310cc2a9817929e90cce831873686631c04540432f831a53840c843298a424184411902b102a20b4a4891d6864709cc446428d88520a32190c013113602fa18fc66d047a032a18dc0bb18150afe026805318e224ac263428d8cda032a142c6f328cd095e11d8116824b04944db828526c229a2092c12506420ba2092caa9050a29a431a88db04ae04941ce88d92935095e12b8827111a0a3212bc2570f621d74146c61b1069095e50982b504ae2a14818815d0ce60a14534874707262a9c9978a7b09a24a6414690e8850b0a148148aa6850b095c54282850fba415c413888f02be3ea4310953b0a850a1655482bf070226dc12b8a850c6a1d2417486530292284c46b87e30d621bd20a4c727050a08ec0a49404857f095c542903102be2aa41918257150a1cb434483670ea6220c8158fc325320da453d838b265d095e12b903102b9095e18d8a7120522a9c8818889100a095c2bc831f14f5095e5549029154e0c6c538865f0b061ca431a88db2206222c3fe882b064a29ec381874922a20ba4509849b0ce653ec21986831f5a0afc15a80cb02ce10c412b89b6864b440c446875f1f76126c191c74905d10c6e2c190290ac60c843a98ad917a20c8c18d8f8a864740a42c183210afa1d4a190c74915510c7e8698a968087010c2d74317969a2f6c2d1431595720e345174313a04e13a2186c65f171907961dd81e4827f04fca75422d845a1fda180c2f702ca43aa17fc913127e15d44b842e58a3a2ea2171c2e305fe0e0c1bf89c085c72b4c4f1837d150d0b8620a85a70a79096633090db098a0962169c013115a469a167c04f0a21084e444880511161ff484484cd0cbe1bac1e391ab110e1d849bb91a909ce084c20186c2857f10ec1e093350882107424a877f09150af69d48044857319c41e942ab85561d1c59d42ab85061bf42b4897d0aca0aac14c887d085e1d1c59442ab8e8e2c5214cc51d04e50a4e957805308a50a0e585874b05061d1c585428396160a0c3a48b0485072c1c5858b0106860e5c5848b010ca64894446875f110640ac4a78b0317a21efc2c4857d15fe15b48c981971ed102861a880a1008909e611982dd06fa257a13ac6510bb1019e37d806684e7209c3af8819253223bc2c4427199de1d0468d426d86a219ea04cc709013102e625486390ace4ffc91c80b90d2d095e1208cb680370a0c00d41eb83d60cca129c6e124c108ae57b803d15490846364833c841f20fc5268030841b3dac7ae84e51c0902960af838d0d65010e3a585690abe010c5cb855f00862e442b38b15172a410c5c240438b4216442b38569041e02945ea8b3d15fa19540af905117ae209441186e5102a202c1068043045608445e7422b905614da021cb7100865204757819b1ed5029610785a10b22159c375914b121a2cdc55c8b3b0ca651440af803d11162224441882b205602942a29299166210748948b0a842319fc894925d07da1e0426b883e841f16842c885670ad2083c5ea8b3d0caa13342108373234e0e3c8018a5f045e0924125815902ca19cc01888570b6a024c1f48bce841f16842c885670dd6083c59b8b3b0ca6514444588891056202c8d3838f2006024c124824b0a6e059401883e91661083e0b8855c841b0e2c1ca86b314bd00f60af86eb05ba0dfc398803d110618b45cf420b8ce6081611a88d70d76238a000c0010c6107f6000863e83e300042f941eb80020cc20ddc00103750796000831283a3000465440cd80020332051c0010145068e00083ca830b00049954181800209b20aac0011305025e0008096820300040804153800213ba0a4c00109e90506000832e80bb000402e413d8002231209bc001057104d600093fa825b000481a4125800252e2091c00126e1046e0009220822f0004824410f80024de2083c001053103d6000879c81e3000408340ed8002486a071c001237d027e000809e81b700047f740cb8002193205fc0010db902ce330865f139d02be1ad835d095d02b611a90cc814b202c32986eb0ce249ac37b894f289617c410480490a521a3406f890281270bbc7d0900b188902360008fe92655022e21086530e3e514447a86b91115021e6e28eae80cf16d42f8815080cb480c566406394ba0e3457d40618bf654c202fcbd91ba9)))) (q (q (q (ReplayFast.packedGroup 6 0x2cea089c575163e243448884cd064a1bc40898b3d226a54c4093905321aa22240e983c5105e20142c384eb01ba04548364113921a244426686f100a6273c32e81d52346095c41c884110860f141e1902b0ebe203c3d6854109d618b42138115022616242c380dd094241b440087ff0eae41c416f81c12666082412d432594ea0ddc192413b899a0f1c3b0813b09cd0dde8198827111a1d3c89a8aaa864b0c9487b8a74864b2dfc09242ab899a08cc16e836d0fba209c2a34299867609ee7f4833c80d7407c8d283ed220a01ac25385d684a7092c0b48376818b501406282530e8e1d2457a42538e8e094c0628af884a715f4129849b018a1d1c3748ad284a703143a5874715b903163a580c504a6541455e42538e9203143a58253093654145619165111a1d7c5bf858684a70314a828ac0818b1d2c062815d064a03163a4874b12fa14848b28883111a40ac3af90610b0e126ca5a8ace802f0314513827b002e2862062c7471451005e514801726ea289c12987491445005e00b8a1d0af628a200bca29141a031450d8a250556287c37e8747144e0a643a4888d002e288a129c653144a031450d851f0dfa094c2fd8a2084f728940628a1b0a3e09ea1ccc355004109ee83b8a20818b28a40628747144d03165148a2504f6288c15580c506f72b3418ac57f06250aae3a58a2884f71d2451441a98f16186a058c65509361762031c56100c63ebc037c561200a3ecc1ad86c10d920ec4069833e80c715847d783ab06b5014e031937500de014c33591fd035202c40c382a90e4a0d44155870b019a01b401482c307524ee40fe831304ed01be02980630e8e53341c4864f04f60734a44806e855308f49d240b1808a018a037cabf172900a60148025016201ba13dc66b00c647f42b48747299a2e141cc8bc284af1bbc86284e68353018c57880630cd647f40ee8187059a09ba07bc241086a032a031d36100c61d1c18a805307120f2407b8b8529120e8c58a40f780a61d1c18a806307120f248a086c90d821d3c07b41179532522453a40f79f5e10cc0d44063822e09ec3a3831507122e542b2806301ed06a61ad935d055103de2c18faf0a2e03dc1bd41178e8e0c543358117172a095c52e411787121d1c18a80530cd60e9c0d484970936045c5179147147d045e11d9173022e2c521d3cae9145252248b98ab88353014c3a38315079225641db83bf0ca217eca4487770bb211ec1d383c1039a06a21e4c56b0aca2e14a448b14876f1d1c18a8053077e52241db856b0aca2c521dfcb852a02293a1dbc0530e8e19c431287230bf652241d391730746285c16e935b264e28da1d3ca2f15162cc218ac3a70ad60c543a380530cd60e2457d812516760b7432a849b099a41444368829014e415c46b917114b90e9e18a853f0e8e014c5e183890a620e8c59d4315862a1d3c1ccc39900a50c5626687210e8e014c3a78b7f074e15ac18a43a780a61d3c5bf84cd0e4214fc3a383a3062b29d455c82dd00ce2cc4545831502be28bca578878874719ac01d80bb22821b24360839d07620eac1d9939f06790e76a03818c873325f41c9c49b0dd10e46293876680a7014c1c4c74f12f90e1e03680cc844b086c11242ad855a09bc10d833a84ef3f844798276870b160428694fc80a71d34029435386a6077448443798b061fc2066c70b019901e62c1807880a7160c1bc80530ad644cc36086c70d921d1c5c8913b02ce3ebc1ad8f970551014e3a38053177d0dee1ad83ab1ed1014e59b837917220ba43358565099e20dc2f38bc90b3e19fc21992af047a014c1f4807286f31d1c9b0837926ea45cc57b815f23262a9452c882905ba50421bcc2e926c22bdc2c18b7f02be11aa1b8c35127720cec38593a885a70e04119825884db1d441b1408d86e6004c39591a720060e3c169835504920234136436f857a14aa1b4c70527710d9e2b9831286c716442d085a50b3a010a190c235005d007600e83208087007402142d3803a0b4a107c01d041d02be00e80ae86bb00745fc435b803a1a1a003c01d000d0d3e00e84ba8697007464a40a3803a028a007c01d001d0ca600e93cc862f00744544005803a001217fc01d0f290b8600e84c2827b007409e42cf803a22fa15fc01d11790a1e00e88b684eb0074456419f803a12e2081c01d1139022600e889480e700744494071803a0dea037c01d10f501b600e886e80a700744284051803a213a027c01d107d013600e881a8063007430f4023803a00c2010c01d0111007e7b585851ec90076011804d009e00742cd85a10b5a2eaa00ec021003a008c029804d0c7a256c9c0805109563f6c00f897e80a30084026801d1336255c011806f098e244c2388433127e0ca449682e1059d008600e802300a601440388073004225fc03684770c321782036c05300a21a8ca6e4021803a266c4ab8023092e0084026804f00e2007c354874d13461b8444089132186222c441888d0ffa40ac3af858b0b0e06ac290892d0af224fc82884210cee23dc2a280a70206067c0ca81e10fd622ea00fc01d1336255c0118497131e09d44b8401d80a6007c00e804d009e01b43a58749057e0e643a08173031e0ec44b4406d8e0a0e6c03640c18462118a036c2ef2145008e1a78c7100a6013402780c100da0ba401187410e7e057414389350afe123c4938429120e) (ReplayFast.packedGroup 6 0x29d416e8c5280df1594278835b075601ba097c747025e087c59d412f8e8e0a940978bc30aca1d34174874f02ba10ec24d851706b600441e381b71f06267c7ba42a5a98a04ba10fc12f0e9e1d1c031412f8e9a0ba43a7815d0e8e2e540978b3b178614c45ca412f8e8e4dd401b8bc2806b04bc01a414f843e086c0d74047829e001a01ac047006a30f2144c15907163e6a134c2f1235d09865c88037177d096e15292eb054d095e4ef8ecb06123cb2124cdeb1bca0a046ac40d78066035a122c09b29a22934011414d829a504a11fc66508cd08ae52e8a3f145e28dc8608a5e803b08ac3a8814f00a2104416a82ff05ae1fd416883b30a2e1a5434f848d2032262ca7e84310a0a13fc04b8435003a0cba115c74d0456053c0c38051082252aa115c7510a2e05f440f42298cca52a200fc01f1d49089e119838102be1cd41b2836d104e1ac444685b6842f057c8d982118e6a220c8158364840b05bc412882920ae08120f9d3a922ea0622018c5490061027e33c809e81e703cc114407780ee46aa089c11304d507c61cb836881af035c17541518e4605420f2c9f50311074e0f8826083832f1401b8b9682e30b2c0b841bfa4e20dcc2ee417187ca23ca0b4c76b14d9045e08b8aa482c70c0c38c41618d82084207ac0f502e504b69d480cd24ed048620b84ad004103ae22a840f01d64e52089c41312120794113933881b31c2417980be8123078c4328680806f01943a8803700ca199433c84ab012202ec16885950d55024601b80650a7e044c3a68af30122222c44488830f5620148158fc3099a150c2a0862d02420f04a5580a702be03645364121899a1504316895909ce2dfc1228afa822712ac21486650e5604b40878a110b0204542eb88ed02250456395810f0496092403684ab0cca49fc1f3850d203252ac011818702fe13ca089c72b021e184c13a40d9896a272a048caf3213e2aac57e8279141501ae0bc900280cb03643098065012201ac01b8113022a2bf45148afb0ce617ec14488e92a62272c15881be822b4d8408a8bd714124eb452e41158bf6469c13a8115126e282c89b89d8822b297c89b8a3682270364048806b15ee2f541749361140a11fc7d585e7177622245e48815234a4abc6608b6a81b30194048806b01b20bf457b40d980a6194417e8a2915f6272c2a7913080cb019417e8065012201ac02989cb03aa2bdc392874f15f62dfc22486fb072a2b34901870927920aec8139429087a036c0954065812201ac01b837315fa2bdc8b989cb08fe179c2f48064812301ac53682fd00d629b40488aa51556186c441902b09c102460358a6d142e4d844dd8aa505fa2aac144812480d700dc048806b154a26ec06c856b0e9e0e2455485fb0226285c34087e310b5044e55484cd02be00242a181ab10460d6c405902704d22a7a06cc9bb046619441af895915e62aac398888320563f0c122406b812201ac13c8a0480d70244035874f006e19441af895915e6044c16e843b04662e7c06c406b812201ac3288279022700f450540d98466075432882dd10721e9c3e2903911aa468c7e8830f134217f42ff811502c501ae01b82dd012213344ac85b30e4203643b68037012209e43928a090dfa1bec4ec8a01204e01ac09040d990721e9c2b58669099a03641be82331f4a12d41e080a729f1036643988071072194450485fb16fe2544356830709d50246029835f006e03648b9809081b32f5432c822a8123057c02984cd01222aac52f82dd0157235c88b87dc812319441884037815600dc180823f00a6024421084cd0226179c19282ef21d605640b48f9f104a036485f866705261f3c5ea413b97762f3201bc091064a13340558053006e2bf481980d9878e1bc44128823104e4224402888d235613b4184901c812300dc55c9361015500de0558113064a1bc40b885bf02c2220c01b805324522cf201bc1611106201c3fd811302e2170419281d30b7e00dc16e80ab049e1bc421081c1099a46a43b0813b09ce110406c8309080a07cc3b1907125c602a4048939a83e7014c4d0417182c202ac1928839235605c20e0c37f203905c60b88053167905c61bf903882c30c940558161205641420b0c053167a196401e40ab82260c9437885b30e4205c42668257122224344e78ab90cba075416e837d04660aac16f90af1fa2097c10b816304b602ac08a8771061e108c3d187c90f8a05848448fc30eda171c91e83c30eae070413f81f285bf0df416e81d5099a1bc43d487c708020c2c3878b3a82c708cc1be82dd03aa197426686f10ece1dc40b182df04be1ea43e3840106161c3c59a41f38b9607ca16fc25b0155058e119837d05ba075432e86f10846234c0b180aa8557180459d425b86fa023c21382aa84af0c9456b8171078e196c2108113064a1bc445a88b904b62bcc12b8a0a84b70c94089874f0bce2b5c4f8825b198e27620b8c32502e20bf456b914b1415096e8d285b082e30c944e7817105fa2cf41c1899884af1cc4186888b111242243fe88052356111c9bb813b03a6023c20180d920fd044e2ba81130ca20c9437882571072220c8d189cf00a61cbc59e42578aea0c9412b8ab905fa2cf423f9361139d095e7e184cd0de216cc39082dd0eda2cec37d86fd16622c2c81388d7145d044e08985750ea22cda093c74d166d044e2ba811316fe)) (q (ReplayFast.packedGroup 6 0xbdc215802281870dcc1cd82ef227a400c805846f24e2059406180cd075e26044788bef0a324d4410e91090405030e8018165073649c4805846f05de1c1424290f50186020488483f4819b469c801816507361d2c805846f169e1c9c0668179076a0d5c1ac812100aa054a090c39b24e2402c1778705068a0fd40908112819b033417791a720160e6c938900302ca1c141a283f517de0d5c1ac81210762092c011864b011a44f4988848f012a504c0c841218496008c3259311091e0484149412980aa09d2066d00302ca0e6c066835912310336801816507360ed40a2891881870e6c87a807d1231013655c804d0e962aba026c0c3156a1d6c141857b155a1d241558ab2800b023456a83511212073413581e70dd600144f2866113b60b4c1c082331116222415887ab100a3f4412f80a7009a04a45be8ce1019904a60dc8aed05120632066c1e70dd60d44135811102520be449c893d1f323cb47a68b4b042a03342648b7307fa240a026c1e713b6222440282b1070219843758111127224f40c1826d076a2df4089838b072a3e6c21d904f147e4cc435e82b30ee22dcc27683fd072100161a8862b06aa24240e6812903ce0d4c3c48b850bbe2c54026866d01760014233834f07b504a61e08351121207340f38b4317090096016802502520f3a1f5c3eb0e0d10366c18daf0b0a36c2115c5710fd1005600a822a838300540e041e5802a0792204c01518650b9600a82e485c70054171434d802a0d32041c0150105101600a8c308803005422f43ff802a2f9a1fbc01515e50fce00a940087db005485843e5802a23721efc01511c10f6e00a875287af00545e243d3802a28f21e6c01514a10f2e00a8a148793005451a43c5802a281a1e1c01516710efe00a8b6c876f005457c43a7802a2ea21d1c01516f50e6600a8ac4872700545354389802a2e4a1bbc01515a50da600a8b4886bf00545c4432b802a2a8a194c015151d0c9600a8ba2864700545d8431b802a2b72187c01516a90c3600a8bca8617005452d4309802a2f5a183c01516390c0e00a8a448603005452f42ff802a2d8a17ec01516e10bae00a8afc85bf00545e742d9802a2da2163c01514ad0b1600a8b3c858300545ea4265802a282a116c01515e9079e00a8b9683bb00545c741db802a2f1a0e9c0151555068e00a8a7c828f00545434113802a15b207ec0151459038600a8b1281bf005453940c3802a2ada050c015165d01a600a89d680c700544e4405b802a2b9a02ac0150c25012e655854b093d011e02580c300aa062407e814327520c4c02383b501ca016c5208371043a4bfa02dc29506e2047202ac6110eaa012c06192ed25d6038403491e10142062c07e81432752015402d82c712e6018c1f0931881430054214826d08b211840d1848b0ea60ed43558147045901a611d82c304b60cb41da4047828e0d447fa81888063037c3f787bd094601a4160400783b60af41a880a10cf60eac05082d106a201143a481d319b62c84324826503ce044c11f8031008e2bac0034031802a090432481db03ba05f42b68031133a1032132c1dd096e12c41cc41d38142011415e87490cce09940bd92ed03a5052e19593a904d5011e0a5804685770bc4a2b425784ae2e7215bc14d03210aae37086fd0a420c8ca2842a98dfa148413942a7830605d42ac42a589ba39ba147c0371531030633180c0851b179c95742878d060a32055c15f0fc6220ca2886af0d6202aa122cb7f2a6d087e99a83cd05920204147420786e6469c801900b24e2192c1258165048a008c1f38494840b10c401141b58dfa1344a10816e833f1bf409bc6e705ba176a085c6db05e2042c14340758e661cdc35786b10c4601d41b6412f8e1604da062c0c5002d049e81584d102de18a43b641178ce60ada087c353020f06d433680bb033e0aa419440cf8842081202dd2ed05220b1402d406388b6112c05d810705b1016e08791e080871d4402140538d12010a00ac06300b61d1c17e812f002a033c57440158e8e016c031812f002a0e24a448393170900560298747002a016c3448063087604bc2b283890b06045c24d852506fa3d3ca438f5280a7014c097805b00c610e4067d4890711016e00a874700c60bf409786e50e9a2bdc5528053140a0df411982dd04c22efc525856500b620e44218fc30f5a1f2c1b684b5167e0c3a037c439006e279200ac74700c604bc3a680150e9e2efc022835112122dfc03740158e9e018c097897d0726018c3a7897d0936014c32a874d00261d1c09794890bb20f245dc873b06a22424384801480df04440e6807680c71d1c0378b2900de033c031805326ea10e413c8a9880c71d3c0318b84819f01bc17e8ae880df0bf403787471572033c3a68af6819f0bf40678ad50d124dd403240cf85fa15843a68af7019e3ebc56340cf8e9e04bc37e82fd2a3229b42b08adf0a42112424981d507820c6c4e5406f825e014c03787470e9e033c3a693752266098401b85fb151227945bf89b906fa07541038449071616ac37d834728e20582067c747024e014c0378747139e2c543a7812f0dc6057c10f8a75008a13345bf8111253901be3a3874f0aca01bc03180ce843f0b741f1823306fa2e6a067cfaf050501be2b2805309e201bc8fe863706b60eac9ae80ce80df04bc37e874d0e462dfc265806f166e) (ReplayFast.packedGroup 6 0x3d6a06cc2d10766478406c40bd8ea20b2c1d483b312fa145c3a4835b0022044c39486a9017a10140dd8132817b003439c404f92fa4824032838100f100fe01f83e104ba15e4073403f820a19e4027803f0af2143493780bd06ba262c07240e78cf212c42d4898b0bae469c051404f8cf2041401f926f017a124439c89fb009e039693880a281b3090c0c6405f9f3e4a64141403380be00ca049c32f0ac6079203fc08902da069c167405f83aa0492019c3ff024900c60bf94a90225007e34483da801b003467a87290e561d54aa08032801b0034023861101364bb435a80e526c2039c03f808124e23e8c049808d201618e44c8895502ca008c1f483b90032185435581cf0e36273a006c04721ea01f404092ed2706534462381f3046200cc7258f131a9a3a947b2800d02620954018953f282606442af914d003e25f2018c61101fe017c0c8826d039e14ec344801f036200c43c8405f85e600ac385831307e900ce118861127064bb41da835107ee09bc019802b251100cea68938325da1c7413790f500fa026ca9f94130322157c0e7914d12fa336c0e2820f00220cda006d0f500fe02049c194d101364bb47898d4d1eca00cc006953f00ba14e400f897d0abe16ba006cea51c9604c400982f9005a03fc08680d9027a017c91d83ef03da3bcc7af800d0ef908c67218f4b03363a720f9d2ed04624e0c87a954100fa07cc26983b5028301540a0423184624bb40c4837124ed08c6976832d04624e0c1da4231865a06249d482310769092604d810524e2083c8ba807d06e643d20f0d469159904ee5ba8249060a369477682811e0d01a603489bf06fe26aa06dc39900d20df40d140cd85ea0332053c2751f4501961a6897c805f0c240328afb0ea2073c0dc81e1005e2824161839515160ed41a8812506fe04ea017c06515f60c241c08233014e2cec881888b0f5607843a882e90ca606e41ca80db024a00bc0ac825f02be2e5212fc751039e5112053c1e106121d441748653039e019457d9173141208cc0538125005e056412f94451729097e0f091731412019457d8309014e04943a882e90ca608cc0af802e814f019457d830903c245cc50483810dd6436c44587ab04661d4417486530372073c1458159031a029c144825e85170c241c082331f360e2c06d41e186121d4417486530372073c0328afb14ba024450481e116764fc405d818d02b203fc190810f024907863a882e900ca29743398afb046a0c24329910311160a2c47181e117290a2e2d98bc283c30784092875105d202445048789062d0786184875105d2019452e84e315f504ee5e1860f02763d62032c751039e02245ca81e1230e01945e141e18ea20ba404893611411070e0d981b70041053e17381b90c9e4ee401d81c3029e0782039c073227509ae2ae8b3a84bb12c4a9e403b8cda02ec01d839c84b305b4089400d84120032118c0e5052a087418992fe8427193c1a8862b0ace043c7f182e7294e0af41a086cf15dd001e003864e83c711a486140ab812226940f185510156271c50481fd8d12030a055c0ab0789078e04883c5134a2d3c4e384e3024a017415e852b1411073e13683da83073a0c71681991b1d024604881cf030507561c1837d076d073e15a8309039e04949d68bc2839f0c24046864f15f61bac0e682d28307024452e40f18ae6081a06dc3511f6e193a048c689072e1c14048830b0a6604941c18be9110640ac7e180c3002e0d947448a3a81231c141cb87270d120244078801306a24d5c02280db02862462078c12506fa0e0c1354091846219cc15a83970e96057432b81830b9203c4092809103aa073c0f18be911161eac3da882b04ba1a0434894fb0bce1824a0b884d03d241c49a5828a83c70e5c0c180f1024a1c14344821304d502461cb818301e20494344809103c6179c3d387ab282e1ebc44581e9108a3eac1c6826a81e31c149ab87bf0e4e0d440fe801301e2267412c8289839a193a12cc0910bce526474483bc830709640c18689024a09ac9d680c315c909ae06183b684b31c141cb825883071c141cb81830426049412cd3b911e6193a109c2791d120e220c1c2b504621bac12c81cd0c9e138c09240af815e2dba090c36f024902be0908ac3077e15ec5a3874905d2194c0c180af007a04920c1c3bf0242089c56141538e960572090cb6f020f1d2406140af93aa0efc09082e902a605741b180af059a0ebc315810705062d6c48481cd0bbd02be0ae83bf0dd62494491945111162d6c84487fd015e50ec0c18283110e0f1c109868b168e3c5c2b893bb07a102be1df86eb28a2222c3fe8b5b092e02bc144862b021e0a0a0a9c2e9077e194c912888b0ffa054c135849716b60a2414191732a0e40bc51981cd15862d0c1e08a3901562d1a135c3bf0ca6489444587fd04d62d6c0c1c18305060a261e385df08860734a514183817640b4a838019039a060a135c3bf09360a0c33680bb2a0e52a40e68b5b03070f045a14153877e0ba43299225111620ac37582b1058628cc339900f0d2253ec2f38497050619b405d8b5b29522eec93f8b6f29322d82090c9d5024227541688667077e2d6c1b581530176179c14186ab0bbe07349bf415386d60c6405d828282432d6c24b83bf0242222c3fe815309560a0a0a9c3c70bbe110c0e68b40824344d41df40cd8db6))) (q (q (ReplayFast.packedGroup 6 0x2b4408d8a3b29b6048208dc09122e61d2c0ae8b11093607f456880af00ca194c08d837f0241024603281fd026a02444e3814982be0a5a048c13500ca07f40578091044e1d2c0ae865300f24894446827300061bfc566413593c2024409a8003170d04d64f080af00ca07f4568838107da0dbc375812521b60b74142888882371474199406583fa0edc1c4815f02a606b433681490cfa1c04393874b012e046c18a822f06162f44057838d00ca049486687dd104e4a62032c727002604d40328e730e8239ea0d6c149000606b20a4c38902a607440fe83b702920f1413c81252a0a0dba0a4c66d029107461c481fd076e057c0a98727035a0c2c11a838d0d0610a418f91931052415c866812506a6080c0f84153878619541c481fd076e057c0a9830d1f3e209441490570006082c185415387860e240fe83b702a6073e33885b502be1954210849b1f3e20943fe882b11c653c422294fb0d1a08d411c85f524a1072613389d081df03bc2c98ca6838f1d6c5e841c58dc21b9c1c941b188da31040d841bb9b4e0c146ad410b8442042c29641a59ede37240d28e5c8363360471041ad81220f12033c265056a0c02001c397265e184434187050e4e3e4c13e8201090a0fa41d7839f00160cf403382470005069e375861b221e3e620ccc49529a2122a0b6c23b02d9063e11d8c5104b64682018c0e90952007a000c0010061001e0038030831b1a241b1418796ae00c20bfc689285105c60f7803082db07440184157991a00c20a8cc690061053e34484568287102c01841378d122602098c2e1006104beaa28030823b4ec401841178e9200c208ad4b30061043e42a8030821b1a2430b410b8c1a00c2081c679006103fe333803081e3199401840e9895600c2073c75100610396355803081b307e4a1840c393ca09942ae89ce80d7030c00083b500d6030c00083b5036603940838a1704ae400c177913d1fc609ec06c40e5a8264f2c08e40d9837e089412b8a16819b0c0451f8a2f22be293a065c4290952144c23292ed092219fc43f93e68187030c1ed401b8036066c0ce827f1ac103263728244817b159c08740b58caa045a04fc4d507d5025e39382868127042c00740678d9207aa02cc72300cd00ee1c08b72806300c401d858307b500c6174875b072e184401d85830a2e00c402c8093013e085c04b409f80620dfc1b78a78812f15f45a240938e0a030c018803b0dd601fc404875d21aa3e648d9811106fe01142be8a8280b3030c382803b0b06145c560805900ff1bf42c18b7f102620bc43a90250b0e16249ee811f0332125c0d5819b068e056c2068f69067e026c2a5928080b300c486a857d159d00ee049809f00fe00c402c8b91012e2dac4be86eb0372023457b815f22964a6459b882700762234a6a409f80b2098203fc36312f9016603f809716d625f402c80310426011459b81112206222422682e880b32bdc04b8b6b099600c43758aa506fe0b7405a805914b208dc82b809f111e1874398405995ee2a9405a897d0abe016459b82dd006245cc8278a04816b02d404b897d071627a400581fb062d02d64e2897c813f1bf41744059806225f4a238058812f1c2c049897d012e529c002897d03720d8c046803115ee057c2ae8b37029e00ec1c58f9b1409025e0498097154a00c44be8093007a014457b403d82be00f41bf82dd0c4618841b687df0a89025e049897d294e2e42049c74b12f901461c780f080630b043ad82c100620b1c16c82e90dfa15ec0ee80c3045a04dc1b7832a80831b9c26887210dfa21a40a888130bce44648eb403f89a21bf41a2833d023e0d1c27c91db075900c6160803106560b643a582e905ca0e9c37e86e7018608b439182dd296a0774268812710e61c4c2f3920303b616d4139879280630dbc16040258222505200ece9d1b5a06747a54001800200740be803f0ac61d443a483a9076600942c08046804b0094000801d030e1d444be86950d5200fc33282cb0062048c11486cb0daa06b4252860480630094000801d02fa0ea41d9818e804b00741d493a924ee050c327837102e2014200ec03f0002158c3a886950e92199416582d707520ecc00e872b24e2040c35a80cb049600940c4837508ba033485481150b01009600e872b0d2a00fc33283a924e2040c065824b00020b2c16b86b50d5205fc0b2823f00460ee4a7e401d807e00042b1875112fa1a5435487490cca0b2c1d483b3003a4e0c01280a30c8e0e140d64025859600fc000856307660ea416a8749075e1aa434a8751003a4e0c33282d72152102424780310a06055c203401d8ac60624976844f09b60e140c740018ea225f435483af0e9200fc33282cb05ae0ea41d9835b29960324000894d098200740c5870b004a05cc09491a680030b2c16b803f0cca1aa4a6580c90e920ecc3a8835b0d2a0ebc1d48001085247e420583850f660102000c03f0cca1aa4a65874907661d441ad8695075e0b4416583a9244e022400081c7049a07240b0812e8097044c1ad403f817a1d44354804b07660b4408988a3075225f416582d505ae036400e8cc9016a0abc01f80e880973eb434f82d705961ca404f869507520ecc02580cb00021534212404b82d605b434f82d10d2a0b5c39480970d4a1aa41d7897d0e920b2c1d982ed038e12f41fb93f90096007404981d9130a) (ReplayFast.packedGroup 6 0x126c026805d03ce1ba4184405d804a013400984fd05be02c41844025809a0c8c02b800b03ce19cc180867105be189c175902705fa057c0b783950049015e02683230026017402b4065872a019202ec00b03ce0bac8288825211215cc18982df0612437c1eb4057809a0bf417580130caa01741ca805680bb0134175801300ba002c02682fd05d6004c0f3842102be05bc012c823100a0134009865500ca0114012830880cb20a482b82eb03a6019413283f7228501960dc8823101620944158a8b005e0b7c373853680bb0bf432a80578602002c06781e6809b15ec1cb80130eb61d2c026849b07da2f4432a80570c4e10841bb83690c220dbc03281470a420b74373848106be1a3c00185e707a64abc1c684731ec1015e009875b0e96013424d83ed17a21954308805706ee0da41b78065028e148416e86e700ba000c1af8671090101761e98673071a08d47b0827108f2214c3178db1105e415c2c681950159015e032831d06de0e640d181cf1f520b7417f88290006415c46b83c8809b0fb418d830f07461344210816f06de208c032809306521b9c00182dd283e0c92009c013058a045c00982c5072e1c140268e8901c1013600982c50786041c0268057060e0174141852109a20dbc06f8059033e028400180fc80830b74020405d80261d6c162405780261d2c16240138036004c3a5805714ea2cec32781cd01ce01845944057809a002c01e8b148027006c02b801f002500a60d581a88027004c58a804d167600a453a83d9145e01740b689ce80bb2c7c370837f0e6622343af88831f860b748a18223032e0d82014cb1f00ba01141418007068604444e780b3099600ea009c001009a14fc0af8227139e03fc59d821706fe29d400980292256011400382e70232044c385806d017e05cc633406b8432031a02bc01b009a015c0a4811680af1d6c2bd8b0d009a0a0c08b80910dc21bf4290836f14de4d4c27188891456202c0018b0f0e25014e2b9805280a339c472081a11e8d010e0e3801e8073148c03d8e5880471924120823d070d008600080e48037400c01c801b075e010a00dc039071e00840739271011a4d840dc805102ca094c01191a70c72402c1779125169e056400d8107076a0634038859b0b2e021c02b81b10742060c1ae825107d211f40614057831a015a010c165169e0e3c00d810700d606cc0bc80210b023dba035c1070072007c0008165071e094c9388023234e18e480582ef224a2d3c1da806b00e30034077406b8b02021c0ab90f080870e3c19d821d037d00e60828039028a034c010c175071e06e412981b7234e05e4938802300da192c1c7927105de449404693610036010c14f834b004214f414c81f924ea14b40b185d10249010e1f385d680730e3c9b08373234e04a400e401ba34e092c325900b20060e2c93882ef0086006c1b9810700e201ac077803906b20d5c5a781650b02008c1f38087091e007c098406b80fa0e2c93891a70496400c0828023077201aa03ec38b06e6010c9b09003003a49c408291a70496081200ec01d07ba01f2035d1a700e201ac9c0407d80020ed2035c38b24e2469c1259003020a008c038864b20164d84021801b020e1cac0358b4f0b020f9c247843101d604b40c8845104b101c68d386392016400c1c5804300360dcc083872b024643d4a6883b5003e020403e80e500e20414124832d26a24e649924071a34e0dcc021801b0716041c80190f524e2092c1778089169e05942c08023229a021a035c0710a161602028c1df27260ed2021d00306e649b41c5816502f2010c1038f970349010e0d98b4f020e006c1c59271234e092c80181650046160421881b706e60f9c2eb840f0762029c0b0822101a2227c06c821b0dbe05e4046817526c200c412b806b153e26ec54481d314ea430c060888a803706e4073801b06e60e2c023809500865344077936100a2007204ac0950716006c0778373001902561c5801b008e4c74280805501c502261c5800c8037014400d40878e16027c1fa401b871649c4129900302ca008c8d3864b2016039c0c6808d26c2166c0dc8373003a00e400d83e9091e015e97682b6803706e41c5837301ce4d84801801d00720d5c1d78107031a02248d38159011a2d440a6838b03224bb405c83a10036033201cc38b24e20dcc30183b4803b0f748ba81370769002e2b8843328e6039ca61855f062e271444881670d9e1d2c04381b900164ea41ee931d025609a4022805300fa032c87a82c9003a015c106819d037605a2005c1b9010e27142b8855f277651cc0b38433112203bc36786db00160cfc9ab8039056d021e4e286cf0db615c42af93bb28e605ac0b3843311220c5c07387290b0606e41d483a5072a032c10f811b010e4ea498e812b066a064402992ed092e0254127823d03960fcc0bf818105262c943378f3901561a4442e875d09b2100488182a2815704e402b81bd02761e5a043c571138a157c36786db062e07d41a082bb03fe021c0c892ed1755021e4e286cf0d8e157c07394730ae21ca40bd810104de014c11594d1021a25e40438e950faa1c44055411b82960aec0d7409382ba0e8c1878303033e0ca2007c09302f2003a048c75b00ca02443a5815d023602bc32981fd0dd6489484c888320564a640ac815f009a02ec0d3948b21d1046e032865303fa)) (q (ReplayFast.packedGroup 6 0x6c0128653002a17ec00c4015803e000c012801500161b8400d80910b86220c7e18027156219cc00b807b007a01ca013c01b012200940018093004e00f420f807a804f00fc15a8072803300a400c94db0059005600f8071004a006c0018653003e10ec02480270086013400583670029013637086530ce6013a021c6e10036002c1b380428093093c012801b0006194c00f804d009212cc2f886fb03720fe428d81d712ba021424b8052809301242f886710dc2015c043807b06fe2fa457082b91112127424c820921ca202c1a4944a80af19c43708653009f536c11a804f001601d2027c15f0115013637b8002804f0224013804c804b006c001801f03720e5401786e1004a2a2c8b982c3031e004c1da81e9068e0d4419690f9009a2b341bf80d502b2002c150806a808701e484c8084804b007c00d802f072a000c03180910dd6170c4459089004a010c04783e30059009600f801b005e000c1ca80630dd602442e1888b2112002c0378025013601d2012c3e3007a0072001c01f0b0601a402b801b004a01748b9872300b2195c119839500c6013c04886e705ba002c028815f233e133400187d913a606d402d902700bd018e02280a30c9d015e0318673003e160c033936123be015a033c0a100a2018c02c80670036195c034805d071a029c3ed87b510562114340926b03d2179c04c805a814f19cc20f808d0f1e209443340a39fc60dc2050c00b003d0196008897c8007000c03240678006019a018c0030061007e001801e8097000c025402f800600ba04fc00304d5001600180048137000c147406f800601ba00ac0030029025e00181c0806f000c01b4095800602ca049c0030a9d004600180108123000c1fb408f8006272a046c00307ad02260018a52810f000c464408580062b1a041c00314fd02060018afa80ff000c5ca407d8006160203dc003142d01e60018ad480eb000c5444073800628fa035c003171501a6001830880c7000c180405f80060bf202ec00305d5016e00182de80b3000c13240518006079a027c00303a501360018a9e8087000c53640418006282201fc00313c900ce00189d8805b000c574402b80062d7a014c003149d00760018b848033000c54c400d8e521b1c36784d3030900261ad8003822e1d2c00c8009097e1d042be8091005212fc2bf81fd0012003400c874b0e8215f4048802d27521a0c393802b006645d40828bd301460214a6f814f0b520fbc001801d0cda1012019c02b097e003400c874b0e8215f40488b7f026500ae0048019001a12fc0fe874b0e8215f4048802d08f255044be82a5032e00aa016c029005a2dfc720402d833600ae5bf8e9880532dfc7a340198e96010a006c00d0e820034004873d0afe2f442be809103661c9c00c802900aa0612014c05102f23d4a00cc1b916fd00361d5861080130e5c997836f0af600243ad800d003207f402e874b063645cc049401983fa00343ad800900320e4c0fe839906ee2f4437980910d060e5c382846f055201fc43e8809075a0c14a0a401983fa01748b98bd100320f4c1b48147071a147437984cb05ba07f41f6809100b21bf41cb835f19de4c9c43485e710263304a4c401983fa01748b9815f0032068c1e482dd110900660fe805d0cda45cc5e887270122148434180f7072e1c1400c83e507be0f2c372806a80331bf429084d102be0fb437382dd033e016409383cd10e601041d68c61068e2f4c05183ce801b02443a586830eb6002407c800d06fe194c5e881fd062229dc30d83970e0a11bc3ae807e801b1a0c329800d244a222c4448883111a1ff4415880520561d7c15481fd0dc21d2c329824f11d6239c00c801300be126c062891f088a023c2c58673016a02a40f187710c0e04fa00cc0790b0e032424b83c1003100360fe8abb0a42186c4a7888906622b32004c75b03fa011c0148033009a14840068009007e3e5c016802b02120aac03982e28013002401fc1fd008e00a40198521001a047c37e857b05c6410401f881302b2208494c402983fa0202006c1fd010207f40198397009e00340fe8029008d003602781fd008e2f440e4800d055615f4171404f97a200240ad81c9013607f402386fd0e4e1c14006857d05c62f4c07a83cf0dbe0d1c1d6827310f90036a02800c801307f402381b9010600cc29086fd00120e4c03181c507560ec41d981ab00ba2f443938705009e0fb417184d100b6047c9d481552082058440a88031fc620c443989ad0b1a1a2c07d405b867e0b6c629805a809f10b42b1935d067e0cec36d92751f6a05dc05b400987562b240fe81b9010600cc0d582e302be0022023c07b01b500fe0fe874b17a201343938397008e1cf439f803f03164ea460b403f80ea020c2b182e3009e1b940ad93a903124bb40768291053a0ed4193803f00f601a40d18279073101d60278132809b07f4026807d00f601d4040407d83fa15ec171807d01031d2c041407d802607f402686e12186220c815888b1056120c828837a80eb01d4446875f0026126ca76407b80d20e0c1c08a6080eb07f40099165009901ae37e87e3105a21cc2c385890e2e03ec201806a80e3477c00940198176006404b406d82be084403a405d809a009402e82fd00da004c24d86550b0e20c440a880b0612176447d887705be0f54146406d8a3a0bf202ec013004a) (q (ReplayFast.packedGroup 5 0x12a007c003001a05b4001897d003e00343758001000a00242b18013218622343af8587092e197c07f801b020600842f383190031003600d800d0122478a006c003003e25f4446875f0b12161c06e88831f8622244058815100a1bac00d8091001a003c7cc93dd107a21dca40818707f608640cd8193006a438c17d81e0801f006c048812501022de4020400d80360244002808501062de40194001800a25f40088003001e0014006807d07620eac28b80011eaa3cfc7918e5b0536085407981751c15003e0018005001a01f41d881b30a2e000415e917524ee007c73d8f551e7e3c8c1318e0a801b0ec41d581b3001e1b6c006400f800a06cc0d5897d003e003c8ba913b0039003e00f81ab12fa003c2b1801d8b12004c417875d2206002a007c00307620eac19d8005001e10cc1538045003e06dc28b801b000225f4980817702d6008c24290f51ea600740fb804703860fc479e8d531e422ddc01c80d68047000c1d883ab0676011400f80050a2e000401282bf05e2009c93a80b70045009e00183b107560cec0db81b3000205b408782ad2622042c95788f2804b000c1d883ab0676011400f80050a2e000419f8709004a008c07f801d055a09da012c24f1fc602da011c3ab000a145c4be92090b9d003e0d983ab07620ce4007800d801a4d6200fc00500c90076001811c802f000c07f801e800b000c0028fad02d6134c2bc843302061ca400b839503320f9c02a813c802f000c385800509a615e458c872900020ed40a08b16800b006c01180790016001403a801712fa0f64039902700d6175400e4023802e002c370801b12fa008c292802d099a002c89a80371112011440294408047000c005897d00da005c00d8023012203fc8a590d50a4a004c41780250b0d008e4be800b02be005c37080450222149456586210d7d005e001801b002e002c03f808102be089c04f8041004604ba00bc01b024a002c03f8081002e01b200fc031003d009624b801f8006000405d859502e1005e1bf838301024d84020400b811a009402d8017001601a400f897d106e004a012c003002e002c0348b7f003e040c009870909fa017c37e911d0119007e00b801f2276000c2b1935b001604540bb8008803f000c00b856301e2040c07481430776008200bc00300a200544be806916fe1b9400084cd011a025c1bc80450c9e004c08881cd02a213ac35f85e7101a1884923401581ce000e00f802f004a006c001801f0dc200541a8864f0c56073400b80bd00c2004c014802d014a00f200bc017004e00f60058004804f193c0e6815f00c60e2c7cd80610871005e32781cd0036018401640158006) (ReplayFast.packedGroup 2 0x2a000c00d80050a2e000400f800d008a001c0048111275205f404e807d0ac6003c05784cb0016010404a803b0101003e0068005008a4ea400f80010a2e00240be809d00fa158c00981110c9e073437280770016430c4448805282a00aa006c00b001a003c0008005002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31653 : (runProg 6 (evenMask 217) (s31653,get4 s31653 0) p31653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h91 h94 h96 h103 h106 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31653 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z961 91),(R Z5186 u63 63),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),Z6038,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R Z7135 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z5390,Z1135,Z1135⟩,⟨(R u103 Z2018 103),Z6330,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2845 117),(R Z7395 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4496,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,Z5673,Z1296,Z1296⟩,⟨Z2219,(R Z6618 u47 47),Z2219,Z2219⟩,⟨(R u121 Z3036 121),Z7625,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4713,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,(R Z5824 u114 114),Z1509,Z1509⟩,⟨(R Z2450 u79 79),(R Z6936 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3420,(R Z7819 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z5229 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z6110,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),(R Z7192 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4162,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,(R Z5412 u124 124),Z1172,Z1172⟩,⟨(R Z2053 u39 39),Z6402,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2901,Z7456,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z500 15),Z4608,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1338,(R Z5693 u114 114),Z1338,Z1338⟩,⟨Z2248,Z6682,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7678 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4731 u63 63),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1637 96),(R Z5844 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2494 128),Z6985,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3782,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5294,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6178,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2745 117),(R Z7252 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4238,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1208 u32 32),Z5555,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2072,(R Z6484 u47 47),Z2072,Z2072⟩,⟨(R u121 Z2930 121),(R Z7509 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4651 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),(R Z5790 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6826 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 Z3247 128),Z7725,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z833,Z5107,Z833,Z833⟩,⟨Z1712,(R (R Z5860 u114 114) u124 124),Z1712,Z1712⟩,⟨Z2576,Z7025,Z2576,Z2576⟩,Z3555⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z5331,Z1103,Z1103⟩,⟨Z1970,Z6273,Z1970,Z1970⟩,⟨(R u53 Z2762 53),(R Z7297 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4307,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z5572 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2140 42),(R (R Z6556 u46 46) u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2947 57),(R Z7558 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z618,(R Z4679 u114 114),Z618,Z618⟩,⟨Z1448,(R Z5808 u124 124),Z1448,Z1448⟩,⟨Z2382,Z6904,Z2382,Z2382⟩,⟨Z3341,Z7782,Z3341,Z3341⟩⟩,⟨⟨(R Z913 u114 114),(R Z5169 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z1796 103),Z5970,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,(R Z7091 u46 46),Z2662,Z2662⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R Z5191 u63 63) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z6054,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,(R Z7163 u46 46),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,(R Z5396 u63 63),Z1151,Z1151⟩,⟨(R u103 Z2023 103),Z6342,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2859,Z7425,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z5678,Z1305,Z1305⟩,⟨Z2224,(R Z6638 u46 46),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7641,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4717 u63 63),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5830,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6942 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3460,(R Z7838 u46 46),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z5234 u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6126,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2731 53),(R Z7198 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4174,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1178,(R (R Z5416 u63 63) u124 124),Z1178,Z1178⟩,⟨(R u103 Z2058 103),Z6422,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2905 128),(R Z7475 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u91 Z535 91),Z4614,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1372 91),(R (R Z5697 u63 63) u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u42 Z2256 42),(R Z6702 u47 47),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7691 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5076,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5848,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2498,(R Z6992 u94 94),Z2498,Z2498⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3787,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5298 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z6210,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),(R Z7261 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4249 u63 63),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1216 96),Z5559,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,Z6506,Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z7516,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4659,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1410,Z5794,Z1410,Z1410⟩,⟨Z2322,(R (R Z6845 u47 47) u94 94),Z2322,Z2322⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z7737 u46 46) u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z5113,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5865 u63 63),Z1735,Z1735⟩,⟨Z2613,(R (R Z7031 u46 46) u47 47),Z2613,Z2613⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1115,(R Z5337 u124 124),Z1115,Z1115⟩,⟨Z1974,(R Z6282 u47 47),Z1974,Z1974⟩,⟨(R u117 Z2787 117),(R Z7304 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4386,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R Z5576 u63 63) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6570,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u57 Z2951 57),Z7576,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4686 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1470,Z5812,Z1470,Z1470⟩,⟨(R u78 Z2390 78),Z6910,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3355,(R Z7787 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z917,Z5173,Z917,Z917⟩,⟨(R u103 Z1803 103),Z5986,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2667,(R Z7108 u94 94),Z2667,Z2667⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z5204,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7168 u46 46),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3881,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1158,(R Z5402 u63 63),Z1158,Z1158⟩,⟨(R u103 Z2027 103),(R Z6362 u94 94),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2883 u64 64),(R Z7431 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,(R Z4511 u63 63),Z440,Z440⟩,⟨Z1316,(R Z5684 u124 124),Z1316,Z1316⟩,⟨Z2237,(R Z6658 u46 46),Z2237,Z2237⟩,⟨Z3072,(R Z7656 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4722 u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1581 96),(R Z5834 u63 63),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2483 128),Z6952,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3472,(R (R Z7849 u46 46) u47 47),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5281,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6146,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2737 117),Z7222,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4182,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1182,Z5527,Z1182,Z1182⟩,⟨(R u103 Z2062 103),Z6442,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2918 57),Z7481,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4636,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1379 91),(R Z5701 u63 63),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2273,(R Z6721 u94 94),Z2273,Z2273⟩,⟨(R Z3180 u64 64),(R Z7695 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5082 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5852 u63 63),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2507,Z7004,Z2507,Z2507⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,Z5305,Z1087,Z1087⟩,⟨Z1961,(R Z6224 u47 47),Z1961,Z1961⟩,⟨(R u53 Z2754 53),(R Z7275 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4286,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),(R Z5563 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2095 57),(R Z6522 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7523 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4666,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5798,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2336,Z6861,Z2336,Z2336⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7756 u47 47) u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z877,(R Z5159 u114 114),Z877,Z877⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5869 u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2635,Z7077,Z2635,Z2635⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),(R Z5360 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2007 103),Z6298,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2807 53),(R Z7357 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z387,(R Z4410 u124 124),Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5580 u63 63),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R (R Z7593 u46 46) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z645,(R (R Z4692 u63 63) u114 114),Z645,Z645⟩,⟨Z1487,(R Z5816 u63 63),Z1487,Z1487⟩,⟨(R u103 Z2429 103),(R Z6914 u47 47),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3375,(R Z7792 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z941 u27 27),(R Z5177 u63 63),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨Z2671,Z7123,Z2671,Z2671⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z5223,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R Z6090 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2718 u114 114) u124 124),Z7183,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z4135,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z5407 u63 63) u114 114),Z1165,Z1165⟩,⟨Z2042,Z6382,Z2042,Z2042⟩,⟨Z2897,(R Z7448 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z472 78),Z4602,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1334,Z5689,Z1334,Z1334⟩,⟨Z2241,(R Z6674 u46 46),Z2241,Z2241⟩,⟨Z3076,Z7665,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4727 u63 63) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1588 96),(R (R Z5840 u114 114) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,Z6976,Z2487,Z2487⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),Z5285,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),(R Z6160 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z7235 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4187 u63 63),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1198,(R Z5531 u63 63),Z1198,Z1198⟩,⟨Z2067,Z6470,Z2067,Z2067⟩,⟨(R u57 Z2926 57),Z7496,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4645 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1386 91),(R Z5705 u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6800,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u128 Z3196 128),(R Z7708 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5086,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1689 65),(R (R Z5856 u63 63) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7014,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,(R Z5309 u63 63),Z1098,Z1098⟩,⟨Z1965,Z6242,Z1965,Z1965⟩,⟨(R u53 Z2758 53),(R Z7283 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4302 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,Z5568,Z1231,Z1231⟩,⟨(R u121 Z2126 121),(R Z6546 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R (R Z7528 u47 47) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,(R Z4674 u114 114),Z599,Z599⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5802 u114 114),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2346,(R Z6897 u46 46),Z2346,Z2346⟩,⟨Z3323,(R (R Z7764 u46 46) u94 94),Z3323,Z3323⟩⟩,⟨⟨Z892,(R Z5164 u63 63),Z892,Z892⟩,⟨Z1779,Z5954,Z1779,Z1779⟩,⟨Z2649,(R Z7085 u94 94),Z2649,Z2649⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),Z5386,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2012 103),Z6314,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7385 u47 47),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4480,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5584 u124 124),Z1288,Z1288⟩,⟨(R Z2212 u47 47),Z6602,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,Z7618,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z682 78),(R Z4705 u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1498 u94 94),(R Z5820 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2438 103),(R Z6928 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3413,Z7810,Z3413,Z3413⟩⟩,⟨⟨(R u91 Z952 91),(R Z5181 u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1828 4),(R Z6020 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,(R Z7131 u94 94),Z2675,Z2675⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z5187 u124 124),Z966,Z966⟩,⟨(R u4 Z1837 4),Z6042,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,Z7140,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z171 68),Z3873,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z5393,Z1137,Z1137⟩,⟨(R u103 Z2020 103),(R Z6334 u46 46),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7402,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4499,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,Z5675,Z1299,Z1299⟩,⟨Z2220,Z6622,Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z7633 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4714,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1518,(R (R Z5825 u114 114) u124 124),Z1518,Z1518⟩,⟨Z2454,Z6937,Z2454,Z2454⟩,⟨Z3422,(R Z7833 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z5231,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1881 53),Z6114,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2725 53),Z7193,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4167 u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,Z5413,Z1175,Z1175⟩,⟨(R Z2055 u39 39),Z6406,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z2902 128),(R Z7457 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4609 u124 124),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1339 u94 94),(R Z5694 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2249,(R (R Z6690 u46 46) u47 47),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7679 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4732 u63 63),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1638 96),Z5845,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2495,Z6987,Z2495,Z2495⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5295 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u46 46),(R Z6194 u94 94),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2747 117),(R (R Z7254 u47 47) u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4242 u124 124),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1210 96),(R Z5556 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2073,Z6486,Z2073,Z2073⟩,⟨(R u121 Z2931 121),Z7510,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4652 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1392 91),Z5791,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6831,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3263,(R (R Z7727 u46 46) u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z840 65),Z5108,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1720 42),(R (R (R Z5861 u63 63) u114 114) u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2581,(R Z7027 u46 46),Z2581,Z2581⟩,Z3559⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,Z5332,Z1105,Z1105⟩,⟨Z1971,Z6274,Z1971,Z1971⟩,⟨(R u53 Z2763 53),Z7298,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4310 u63 63),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R Z5573 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2145 42),(R (R Z6558 u47 47) u94 94),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2948 57),(R (R Z7561 u46 46) u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z619,(R Z4680 u114 114),Z619,Z619⟩,⟨Z1450,Z5809,Z1450,Z1450⟩,⟨(R u78 Z2383 78),Z6905,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3351,(R Z7783 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z914 u114 114),Z5170,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z1797 103),Z5974,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2663,(R Z7092 u47 47),Z2663,Z2663⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z5192 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6058,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2692,(R Z7164 u47 47),Z2692,Z2692⟩⟩,⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1152,Z5399,Z1152,Z1152⟩,⟨(R u103 Z2024 103),Z6350,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2878,Z7428,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z4508,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,(R Z5679 u63 63),Z1310,Z1310⟩,⟨Z2228,(R Z6642 u47 47),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7647 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4718 u63 63),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1553,(R Z5831 u63 63),Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6943 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3467,(R (R Z7843 u46 46) u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z5250,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z6130 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R Z7199 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4175,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1179,(R Z5417 u63 63),Z1179,Z1179⟩,⟨(R u103 Z2059 103),Z6426,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2908,(R Z7476 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R Z541 u79 79),(R Z4619 u63 63),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1373 91),Z5698,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u42 Z2258 42),Z6716,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7692 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,Z5079,Z758,Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5849 u63 63),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2499 128),(R (R Z6997 u46 46) u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3789,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5299 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z6214,Z1954,Z1954⟩,⟨(R u117 Z2751 117),(R Z7262 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R Z4250 u63 63),Z334,Z334⟩,⟨(R u96 Z1217 96),(R Z5560 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6510,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2935 121),(R Z7518 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4660,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5795 u63 63),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2325,(R Z6852 u46 46),Z2325,Z2325⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z7738 u47 47) u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z859,(R Z5114 u63 63),Z859,Z859⟩,⟨Z1739,(R Z5866 u124 124),Z1739,Z1739⟩,⟨Z2622,(R Z7034 u47 47),Z2622,Z2622⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨Z1975,(R Z6284 u47 47),Z1975,Z1975⟩,⟨(R u117 Z2788 117),(R Z7340 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4387,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5577,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6574,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7583,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4689 u63 63) u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1471,(R Z5813 u63 63),Z1471,Z1471⟩,⟨(R u78 Z2394 78),Z6911,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3357,(R Z7788 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z924,Z5174,Z924,Z924⟩,⟨Z1805,(R Z5990 u94 94),Z1805,Z1805⟩,⟨Z2668,(R Z7114 u46 46),Z2668,Z2668⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z5205 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2715 u114 114),Z7173,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3970 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,(R Z5403 u114 114),Z1160,Z1160⟩,⟨(R u103 Z2028 103),Z6370,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 Z2893 128),Z7439,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4512 u63 63),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1322,Z5685,Z1322,Z1322⟩,⟨Z2238,(R Z6662 u47 47),Z2238,Z2238⟩,⟨(R Z3073 u64 64),(R Z7657 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4724 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1583 96),(R Z5835 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2484,Z6964,Z2484,Z2484⟩,Z3477⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3761,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5282 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6150,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2738 117),(R Z7224 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4183,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1183,Z5528,Z1183,Z1183⟩,⟨(R u103 Z2064 103),Z6450,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2920 57),(R (R Z7483 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4638 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1381 91),(R Z5702 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6761 u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7700,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5083,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5853 u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7005 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5306 u63 63),Z1088,Z1088⟩,⟨Z1962,Z6226,Z1962,Z1962⟩,⟨(R u53 Z2755 53),Z7278,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4290 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,Z5564,Z1224,Z1224⟩,⟨(R u121 Z2121 121),(R Z6524 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z7525 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4668,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1422 91),(R Z5799 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R Z6874 u46 46),Z2342,Z2342⟩,⟨(R u128 (R Z3311 u124 124) 128),(R (R Z7759 u46 46) u94 94),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z879,Z5161,Z879,Z879⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5870 u63 63) u124 124),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2636,(R Z7078 u46 46),Z2636,Z2636⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5361,Z1125,Z1125⟩,⟨(R u103 Z2008 103),Z6302,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2810 53),Z7365,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4414,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5581 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2191,(R Z6590 u47 47),Z2191,Z2191⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7602 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4694,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1495 u94 94),(R Z5817 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2432 103),Z6917,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3378,(R Z7794 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R Z942 u27 27),(R Z5178 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1822 4),Z6010,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,(R Z7124 u46 46),Z2672,Z2672⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5226,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1865,(R Z6092 u47 47),Z1865,Z1865⟩,⟨(R u53 Z2721 53),(R Z7184 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4143,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1166,Z5408,Z1166,Z1166⟩,⟨Z2044,(R Z6386 u46 46),Z2044,Z2044⟩,⟨Z2898,(R (R Z7449 u46 46) u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z478 78),Z4604,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1335 u94 94),(R Z5690 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2242,(R Z6677 u47 47),Z2242,Z2242⟩,⟨(R Z3077 u64 64),Z7671,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4728 u63 63) u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u91 Z1592 91),(R Z5841 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 Z2488 128),Z6977,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5289 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z7244 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4188 u63 63),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1203 u32 32),Z5551,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2068,Z6474,Z2068,Z2068⟩,⟨(R u57 Z2927 57),Z7501,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4646 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),(R (R Z5706 u63 63) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2293 u124 124),Z6801,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3209 u94 94),Z7713,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z811,(R Z5087 u63 63),Z811,Z811⟩,⟨(R u65 Z1694 65),(R (R Z5857 u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7017,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1099,(R Z5310 u124 124),Z1099,Z1099⟩,⟨Z1966,(R Z6254 u94 94),Z1966,Z1966⟩,⟨(R u53 Z2759 53),(R Z7284 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4304 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z5569 u124 124),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6549 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7534,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4676 u114 114),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1431 96),(R (R Z5804 u114 114) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2347,(R Z6898 u47 47),Z2347,Z2347⟩,⟨Z3325,(R (R Z7766 u47 47) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z895,Z5165,Z895,Z895⟩,⟨(R Z1787 u39 39),Z5958,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2658,Z7086,Z2658,Z2658⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R Z5387 u124 124),Z1129,Z1129⟩,⟨(R u103 Z2013 103),Z6318,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2836 117),(R Z7389 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4483,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1291,(R (R Z5585 u63 63) u124 124),Z1291,Z1291⟩,⟨Z2213,Z6606,Z2213,Z2213⟩,⟨(R u57 Z3001 57),(R Z7619 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4706 u63 63),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1499,Z5821,Z1499,Z1499⟩,⟨Z2439,(R Z6929 u47 47),Z2439,Z2439⟩,⟨Z3415,(R (R Z7812 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5182 u63 63) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),Z6022,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2677,(R Z7132 u94 94),Z2677,Z2677⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R Z5189 u63 63),Z970,Z970⟩,⟨(R u4 Z1838 4),Z6046,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,(R Z7142 u47 47),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1141,(R Z5394 u124 124),Z1141,Z1141⟩,⟨(R u103 Z2021 103),(R Z6338 u47 47),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2847 117),Z7411,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4500,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,Z5676,Z1300,Z1300⟩,⟨Z2221,Z6630,Z2221,Z2221⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7638,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4715,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5827 u63 63) u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,Z6940,Z2472,Z2472⟩,⟨Z3424,Z7835,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z5232 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),Z6118,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z7196,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z225,Z4171,Z225,Z225⟩,⟨Z1176,(R Z5414 u63 63),Z1176,Z1176⟩,⟨Z2056,(R Z6410 u94 94),Z2056,Z2056⟩,⟨(R u128 Z2903 128),(R Z7458 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4611 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1340 u94 94),(R (R Z5695 u114 114) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2254 42),(R (R Z6692 u46 46) u47 47),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7682 u46 46) u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5070 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5846 u63 63),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2496 128),(R Z6988 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3784,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z5296,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z6202,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),Z7259,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4246,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1212,Z5557,Z1212,Z1212⟩,⟨Z2076,(R Z6494 u94 94),Z2076,Z2076⟩,⟨(R u121 Z2932 121),(R Z7512 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4655,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1393 91),Z5792,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6839 u94 94),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 Z3292 128),(R Z7728 u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u65 Z843 65),Z5111,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1726 42),(R (R Z5862 u63 63) u114 114),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2582,(R Z7028 u47 47),Z2582,Z2582⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3832,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1108,Z5333,Z1108,Z1108⟩,⟨Z1972,(R Z6278 u46 46),Z1972,Z1972⟩,⟨(R u117 Z2782 117),Z7302,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4375,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1256 u27 27),(R (R Z5574 u114 114) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u42 Z2151 42),(R (R Z6560 u47 47) u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7562 u46 46),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4683 u114 114) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1459,(R Z5810 u63 63),Z1459,Z1459⟩,⟨(R u78 Z2384 78),(R Z6907 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3352,(R Z7784 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R Z915 u114 114),(R Z5171 u63 63),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨Z2665,(R Z7103 u46 46),Z2665,Z2665⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z5194,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R Z6062 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z7165,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1153,(R Z5400 u124 124),Z1153,Z1153⟩,⟨(R u103 Z2025 103),Z6354,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2880 u64 64),Z7429,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4509 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,Z5680,Z1311,Z1311⟩,⟨Z2233,Z6646,Z2233,Z2233⟩,⟨Z3060,(R (R Z7648 u46 46) u94 94),Z3060,Z3060⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4719 u63 63),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1567 15),(R Z5832 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6949 u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3470,(R Z7844 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5256,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z6134,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z7206,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,(R Z4178 u124 124),Z251,Z251⟩,⟨Z1180,Z5524,Z1180,Z1180⟩,⟨(R u103 Z2060 103),Z6430,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2914 57),(R Z7479 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4620 u63 63),Z546,Z546⟩,⟨(R u91 Z1375 91),(R Z5699 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2261,Z6717,Z2261,Z2261⟩,⟨Z3158,(R (R Z7693 u46 46) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z765 15),Z5080,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1649 96),(R Z5850 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2500 128),(R (R Z6998 u47 47) u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,(R Z5301 u114 114),Z1070,Z1070⟩,⟨Z1957,(R Z6218 u46 46),Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z7269 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4252 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5561,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6514,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2936 121),Z7520,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4662 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5796 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2330,(R Z6853 u47 47),Z2330,Z2330⟩,⟨(R u128 (R u96 Z3305 96) 128),(R (R Z7744 u46 46) u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z864,Z5136,Z864,Z864⟩,⟨(R Z1760 u106 106),(R (R Z5867 u63 63) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R Z7050 u47 47),Z2623,Z2623⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,(R Z5339 u63 63),Z1121,Z1121⟩,⟨Z1976,Z6286,Z1976,Z1976⟩,⟨(R u117 Z2789 117),(R Z7353 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4406,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z5578 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6578,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z2953 57),(R Z7584 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4690 u63 63) u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1472,(R Z5814 u124 124),Z1472,Z1472⟩,⟨(R Z2395 u106 106),Z6912,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩,⟨⟨Z930,(R Z5175 u124 124),Z930,Z930⟩,⟨(R u103 Z1808 103),Z5994,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,Z7119,Z2669,Z2669⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z5206,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7178 u94 94),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z4122,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R Z5404 u114 114),Z1161,Z1161⟩,⟨(R u103 Z2029 103),Z6374,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 Z2894 128),(R Z7441 u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u42 Z456 42),Z4596,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1328,(R Z5686 u63 63),Z1328,Z1328⟩,⟨Z2239,(R Z6664 u47 47),Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z7660,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4725 u63 63) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5836 u63 63) u124 124),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2485,Z6966,Z2485,Z2485⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3762,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5283,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6154 u46 46),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2739 117),Z7229,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z264,(R Z4185 u63 63),Z264,Z264⟩,⟨Z1186,(R Z5529 u124 124),Z1186,Z1186⟩,⟨(R u103 Z2065 103),(R Z6454 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2921 57),(R Z7484 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4640 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1384 91),Z5703,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2290 u106 106),Z6781,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3183 u46 46),(R Z7701 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z797 78),Z5084,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5854 u114 114) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7006 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3806,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1090,(R Z5307 u124 124),Z1090,Z1090⟩,⟨Z1963,Z6234,Z1963,Z1963⟩,⟨(R u53 Z2756 53),(R Z7279 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4298,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1226 96),(R Z5565 u63 63),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2123 121),Z6526,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z7526 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4670 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),Z5800,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2344,(R Z6875 u47 47),Z2344,Z2344⟩,⟨Z3317,(R (R Z7760 u47 47) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z882,(R Z5162 u124 124),Z882,Z882⟩,⟨Z1765,(R Z5871 u63 63),Z1765,Z1765⟩,⟨Z2637,(R Z7079 u47 47),Z2637,Z2637⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),(R Z5362 u63 63),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2010 103),Z6306,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2819 53),(R Z7366 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4418 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5582,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z6592 u47 47),Z2198,Z2198⟩,⟨(R u121 Z2979 121),Z7607,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4696,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1496 u94 94),Z5818,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2433,Z6923,Z2433,Z2433⟩,⟨Z3380,(R Z7808 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z945 91),(R Z5179 u114 114),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1825 4),(R Z6014 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,Z7126,Z2673,Z2673⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5227,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R Z7185 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4154,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,(R Z5409 u124 124),Z1167,Z1167⟩,⟨Z2046,(R Z6390 u47 47),Z2046,Z2046⟩,⟨(R u128 Z2899 128),(R (R Z7450 u47 47) u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4606,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u94 94),Z5691,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2243 42),(R Z6678 u47 47),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3078 u64 64),(R Z7674 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4729 u63 63),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1594,(R (R Z5842 u63 63) u114 114),Z1594,Z1594⟩,⟨(R u128 Z2492 128),(R Z6978 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z5290,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,Z6170,Z1925,Z1925⟩,⟨(R u117 Z2743 117),(R Z7245 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z277,Z4218,Z277,Z277⟩,⟨Z1205,Z5552,Z1205,Z1205⟩,⟨Z2070,(R Z6478 u46 46),Z2070,Z2070⟩,⟨(R u57 Z2928 57),(R Z7502 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4647 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1389 91),(R Z5707 u63 63),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6803 u47 47),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 Z3243 128),(R Z7723 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5103,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5858 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7020,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1100,(R (R Z5311 u63 63) u124 124),Z1100,Z1100⟩,⟨Z1968,Z6262,Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R (R Z7287 u46 46) u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4305,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5570,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),(R Z6550 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),(R Z7535 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4677 u114 114),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 Z1432 96),(R Z5805 u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2376,Z6901,Z2376,Z2376⟩,⟨Z3331,(R Z7773 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z901,(R Z5166 u114 114),Z901,Z901⟩,⟨(R Z1788 u39 39),Z5962,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2660,Z7087,Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3863,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1130,Z5388,Z1130,Z1130⟩,⟨(R u103 Z2014 103),Z6322,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2843 117),Z7390,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4488,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1293,(R Z5586 u63 63),Z1293,Z1293⟩,⟨(R Z2214 u47 47),Z6610,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3002 57),Z7621,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4707 u63 63),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1505,(R Z5822 u63 63),Z1505,Z1505⟩,⟨(R u103 Z2441 103),Z6933,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3417,(R Z7813 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z956,Z5183,Z956,Z956⟩,⟨(R u4 Z1833 4),Z6030,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,(R (R Z7133 u46 46) u94 94),Z2678,Z2678⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z5190 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z6050,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,Z7146,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5395,Z1146,Z1146⟩,⟨(R u103 Z2022 103),(R Z6340 u47 47),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7418,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4504 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R Z5677 u124 124),Z1302,Z1302⟩,⟨Z2222,Z6634,Z2222,Z2222⟩,⟨(R u121 Z3039 121),(R Z7639 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4716,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5829 u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6941,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3430,(R (R Z7837 u46 46) u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z5233,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),Z6122,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),Z7197,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z4172,Z228,Z228⟩,⟨Z1177,(R Z5415 u124 124),Z1177,Z1177⟩,⟨(R u103 Z2057 103),Z6418,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2904,(R Z7464 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u91 Z529 91),(R Z4612 u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1370 91),(R Z5696 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u42 Z2255 42),(R Z6694 u46 46),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7688 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5072 u63 63),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1640 96),(R Z5847 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2497 128),(R Z6989 u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3786,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5297 u63 63),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),Z6206,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),Z7260,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4248,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1213 96),(R Z5558 u63 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2082,Z6502,Z2082,Z2082⟩,⟨(R u121 Z2933 121),Z7513,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4658,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,(R Z5793 u124 124),Z1394,Z1394⟩,⟨(R Z2320 u46 46),(R Z6843 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7736 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5112 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1729 42),Z5864,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2585,Z7029,Z2585,Z2585⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1114,(R Z5334 u114 114),Z1114,Z1114⟩,⟨Z1973,(R Z6280 u46 46),Z1973,Z1973⟩,⟨(R u117 Z2783 117),(R Z7303 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4385,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5575 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6562 u94 94),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2950 57),Z7567,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4684 u114 114) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1469,(R Z5811 u124 124),Z1469,Z1469⟩,⟨(R u78 Z2389 78),Z6908,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3353,Z7785,Z3353,Z3353⟩⟩,⟨⟨(R Z916 u114 114),(R Z5172 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u103 Z1802 103),Z5982,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,Z7107,Z2666,Z2666⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z5202 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z6070,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2713 u114 114) u124 124),(R (R Z7167 u46 46) u47 47),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,Z5401,Z1156,Z1156⟩,⟨(R u103 Z2026 103),Z6358,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2881 u64 64),(R Z7430 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,(R Z4510 u63 63),Z436,Z436⟩,⟨Z1313,Z5682,Z1313,Z1313⟩,⟨Z2236,Z6654,Z2236,Z2236⟩,⟨Z3061,(R (R Z7649 u47 47) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4720 u63 63),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5833,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2482,Z6950,Z2482,Z2482⟩,⟨Z3471,(R Z7846 u47 47),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5257 u63 63),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6138,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R Z7212 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4179 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1181,Z5525,Z1181,Z1181⟩,⟨(R u103 Z2061 103),(R Z6434 u46 46),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2917 57),(R Z7480 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4624,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1377 91),Z5700,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2267,Z6719,Z2267,Z2267⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7694 u47 47) u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z5081,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5851 u63 63) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2502,Z7003,Z2502,Z2502⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R Z5302 u63 63) u114 114),Z1076,Z1076⟩,⟨Z1959,(R Z6222 u47 47),Z1959,Z1959⟩,⟨Z2753,(R Z7274 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z4278,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),Z5562,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6518 u46 46),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2937 121),(R Z7522 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4664 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),Z5797,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2334,Z6858,Z2334,Z2334⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7755 u46 46) u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z875,(R Z5137 u63 63),Z875,Z875⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5868 u63 63),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2634,Z7071,Z2634,Z2634⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z5355,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2004 103),Z6294,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2806,(R Z7356 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),Z4408,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5579,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u42 Z2162 42) u46 46),Z6581,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7586,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z644,(R (R Z4691 u63 63) u114 114),Z644,Z644⟩,⟨Z1473,(R (R Z5815 u63 63) u124 124),Z1473,Z1473⟩,⟨Z2428,(R Z6913 u46 46),Z2428,Z2428⟩,⟨Z3373,(R (R Z7791 u46 46) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R Z938 u27 27),Z5176,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,Z5998,Z1815,Z1815⟩,⟨Z2670,Z7122,Z2670,Z2670⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z5207 u63 63),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z6086 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2717 u124 124),Z7179,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z4127,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R (R Z5405 u114 114) u124 124),Z1163,Z1163⟩,⟨Z2030,Z6378,Z2030,Z2030⟩,⟨(R u128 Z2896 128),(R Z7444 u94 94),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4600 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1329,Z5688,Z1329,Z1329⟩,⟨Z2240,Z6666,Z2240,Z2240⟩,⟨(R Z3075 u64 64),(R Z7663 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4726 u63 63) u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5837 u63 63),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u128 Z2486 128),Z6973,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5284 u63 63),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1914 117),(R Z6158 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R Z7234 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4186 u63 63),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1192,Z5530,Z1192,Z1192⟩,⟨(R u103 Z2066 103),Z6462,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2922 57),(R Z7486 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4642,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1385 91),(R Z5704 u63 63),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6789 u46 46),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7707,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5085 u124 124),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u1 Z1663 1),(R Z5855 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7009,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3809,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,Z5308,Z1093,Z1093⟩,⟨Z1964,Z6238,Z1964,Z1964⟩,⟨(R u53 Z2757 53),(R Z7280 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4300,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1228 96),Z5567,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),(R Z6538 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R (R Z7527 u46 46) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z595,(R Z4672 u63 63),Z595,Z595⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5801 u63 63),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2345,(R (R Z6878 u46 46) u47 47),Z2345,Z2345⟩,⟨Z3321,(R (R (R Z7763 u46 46) u47 47) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z885,Z5163,Z885,Z885⟩,⟨Z1773,(R (R Z5872 u63 63) u124 124),Z1773,Z1773⟩,⟨Z2639,Z7083,Z2639,Z2639⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),Z5382,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2011 103),(R Z6310 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2833 117),(R Z7367 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4420 u63 63),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R Z5583 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u47 47),Z6594,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z7613,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4704,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1497 u94 94),Z5819,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u103 Z2435 103),Z6927,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3412,(R Z7809 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z5180 u114 114) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),(R Z6018 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,(R Z7128 u94 94),Z2674,Z2674⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5228,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1877 53),Z6102,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2723 53),Z7190,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4158,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R Z5411 u63 63),Z1169,Z1169⟩,⟨(R Z2052 u39 39),Z6394,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z2900 128),Z7455,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z493,Z4607,Z493,Z493⟩,⟨(R Z1337 u94 94),(R Z5692 u63 63),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2245 42),(R Z6680 u47 47),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7675 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4730 u63 63),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u91 Z1597 91),Z5843,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2493,(R Z6979 u47 47),Z2493,Z2493⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5291 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6174,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z7248 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,Z4226,Z281,Z281⟩,⟨(R Z1207 u32 32),Z5554,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2071,(R Z6482 u47 47),Z2071,Z2071⟩,⟨(R u57 Z2929 57),Z7507,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4648 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1390 91),Z5789,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,Z6824,Z2295,Z2295⟩,⟨(R u128 Z3245 128),(R Z7724 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u1 Z819 1),Z5106,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,(R (R Z5859 u63 63) u114 114),Z1706,Z1706⟩,⟨Z2573,(R Z7023 u46 46),Z2573,Z2573⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,(R Z5312 u63 63),Z1101,Z1101⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R Z7290 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4306,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R Z5571 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2138 42),(R (R Z6554 u46 46) u94 94),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2946,(R Z7557 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z615 15),(R Z4678 u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1447,(R (R Z5806 u63 63) u114 114),Z1447,Z1447⟩,⟨(R u78 Z2378 78),Z6902,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3337,(R Z7779 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z911,Z5168,Z911,Z911⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨Z2661,Z7089,Z2661,Z2661⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R Z5389 u63 63),Z1134,Z1134⟩,⟨(R u103 Z2016 103),Z6326,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7392 u46 46) u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4491 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,Z5672,Z1294,Z1294⟩,⟨Z2216,(R Z6614 u46 46),Z2216,Z2216⟩,⟨(R u57 Z3013 57),(R Z7623 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4708 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1507,(R Z5823 u114 114),Z1507,Z1507⟩,⟨(R u103 Z2444 103),Z6934,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3418,Z7818,Z3418,Z3418⟩⟩,⟨⟨(R u91 Z958 91),(R Z5184 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),Z6034,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,(R (R Z7134 u47 47) u94 94),Z2679,Z2679⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31653 ok31653)
