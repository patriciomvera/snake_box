import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s28620 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539303) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 927853678659469356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393151171) (lf 124807723843652) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941675) (lf 122056528855072) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 112159112134700) (lf 1646745) (lf 1646745)) (node (lf 11879653543) (lf 1144026463994478646) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 1153035863212032012) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 882806688208945208) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 918836587491065914) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 1022405085873045518) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713690646) (lf 140752387686414) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 140204310257855)) (node (node (lf 14563942553) (lf 86865042833438) (lf 14563942553) (lf 14563942553)) (node (lf 8523341879) (lf 124805307924512) (lf 8523341879) (lf 8523341879)) (node (lf 6241853473) (lf 122055857766422) (lf 6241853473) (lf 6241853473)) (lf 3440943))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 1035947767908483116) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 1044959922079203408) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 140752387866660) (lf 1941733) (lf 1941733))) (node (node (lf 7453250302387237781643) (lf 138547525812268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 9298122885732774887482) (lf 11745452171) (lf 11745452171)) (node (lf 122609439694991) (lf 675618015605342222) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523800679) (lf 1153035866567475262) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 927853682484691020) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918116) (lf 1022405086275698708) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804116066455) (lf 1153030366190682132) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 102815008776339) (lf 7896044219945569435678) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551768223) (lf 140752723410980) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076771388835266596) (lf 999895884634652698) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205))) (node (node (node (lf 1613957) (lf 139646903238663) (lf 1613957) (lf 1613957)) (node (lf 1026919682161262724) (lf 9297996778346138517550) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107553867) (lf 17181687907) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 999913477626265638) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723237347941498886) (lf 1144009971924451374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 9298185947122674466894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448525) (lf 720654011879129102) (lf 14027448525) (lf 14027448525)) (node (lf 16577798329) (lf 936857580318883910) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237015) (lf 1135020364855738446) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1022418280549646358) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388745191374874) (lf 7010483406417541988374) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3260687)) (node (node (lf 18144022454287) (lf 837765192095219756) (lf 18144022454287) (lf 18144022454287)) (node (lf 1441185969377509408) (lf 1022418282294476848) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870068535266394278) (lf 747685505248051232) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457359))) (node (node (node (lf 598041) (lf 981871589245796382) (lf 598041) (lf 598041)) (node (lf 8486285992611741450374) (lf 9371783757939645825076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 999890386136907788) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906513073) (lf 999907980739133488) (lf 15906513073) (lf 15906513073))) (node (node (lf 2214731791) (lf 102263641554998) (lf 2214731791) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 1022405085738827788) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1153025967741452302) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 140752388292696) (lf 2072827) (lf 2072827))) (node (node (lf 3825410071) (lf 1135026961925505114) (lf 3825410071) (lf 3825410071)) (node (lf 483373) (lf 124804905271322) (lf 483373) (lf 483373)) (node (lf 122610245099727) (lf 999900282412793878) (lf 122610245099727) (lf 122610245099727)) (lf 3195163)) (node (node (lf 105014166282391) (lf 112155286749228) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758931139) (lf 124806918537272) (lf 13758931139) (lf 13758931139)) (node (lf 15638257865) (lf 7969849211738563002400) (lf 15638257865) (lf 15638257865)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3260777) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1035940071326973996) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1022431477910601798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 140752387833888) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 113258757996588) (lf 1006739467) (lf 1006739467)) (node (lf 12416524453) (lf 1135026961187029046) (lf 12416524453) (lf 12416524453)) (node (lf 12322785372643846045710) (lf 140746884349964) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2023603) (lf 1153035866164822072) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 963872583899070522) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1022418280012775438) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 999883789603913748) (lf 122610110881991) (lf 122610110881991)) (lf 17249067261)) (node (node (lf 50031738707979) (lf 981871586225520670) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576148527) (lf 140752723378208) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520221224992) (lf 6125039693076896153626) (lf 193520221224992) (lf 193520221224992)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1135032458745249836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 124809469689944) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 828753597075750950) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 95661135872007) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 9298185936127558189114) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 7010456380421731205134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986798647) (lf 122058542121022) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243006692703223812) (lf 1026932871938015239) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101167217803412) (lf 1022418280415428628) (lf 101167217803412) (lf 101167217803412)) (node (lf 9076770979996205891734) (lf 140747421220884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 10805797013) (lf 9371783745845017919518) (lf 10805797013) (lf 10805797013)) (node (lf 1144019321196232862) (lf 1022421580158320678) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1062977070778040484) (lf 891797394789285914) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342661))) (node (node (node (lf 319495) (lf 783713205641134110) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 8486430111093989425198) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980235) (lf 140754334580840) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 140748629180454) (lf 17114718383) (lf 17114718383))) (node (node (lf 113810124972175) (lf 927840488345157684) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510351) (lf 9298194958719975735382) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 999889286759481358) (lf 14027432137) (lf 14027432137)) (node (lf 17248755897) (lf 122059078991942) (lf 17248755897) (lf 17248755897))) (node (node (lf 84022336846697872777953286) (lf 981902375571374166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840811) (lf 1022435872735952918) (lf 3959840811) (lf 3959840811)) (node (lf 122610245066907) (lf 720658409925640214) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 34636831121423) (lf 1135002771930857516) (lf 34636831121423) (lf 34636831121423)) (node (lf 13624713411) (lf 1022435874480783408) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 7010555469509138186272) (lf 1908841) (lf 1908841)) (lf 3244369))) (node (node (node (lf 1187975) (lf 1134993975837704199) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 9298086853637220974644) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 999895883695128588) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248690353) (lf 1153035865627951152) (lf 17248690353) (lf 17248690353))) (node (node (lf 3288473613) (lf 113258757996598) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 1022418279878557708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352149) (lf 891790797719519246) (lf 14564352149) (lf 14564352149)) (node (lf 2072701) (lf 140753059430504) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 1035953267681312868) (lf 5972893717) (lf 5972893717)) (node (lf 8389091373) (lf 1022407286104293408) (lf 8389091373) (lf 8389091373)) (node (lf 122610245034143) (lf 8560145016600784257046) (lf 122610245034143) (lf 122610245034143)) (lf 3490079)) (node (node (lf 122608365609119) (lf 125351036895276) (lf 122608365609119) (lf 122608365609119)) (node (lf 15369609413) (lf 140752723574840) (lf 15369609413) (lf 15369609413)) (node (lf 1908937) (lf 1153025968949411872) (lf 1908937) (lf 1908937)) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 270353) (lf 1026933971449659436) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 138003609075782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056363) (lf 999895885305741348) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 125353251864620) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 1144052852273938486) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945547) (lf 5682272792713718054926) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859795) (lf 882809986743828542) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 3825639461) (lf 1022435872199081998) (lf 3825639461) (lf 3825639461)) (node (lf 119311441649815) (lf 999890386673778708) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 10671579275) (lf 9297942726354516951070) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 1022418281489170468) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 7305631313796454940698) (lf 843875) (lf 843875)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1144052852273938476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 140754334449752) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 855775194840023078) (lf 7449927727) (lf 7449927727))) (node (node (lf 13758505101) (lf 837765197262700590) (lf 13758505101) (lf 13758505101)) (node (lf 3020201997) (lf 9298122895628379537484) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092016033906830) (lf 999883789201260558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023639) (lf 1153049060707205182) (lf 2023639) (lf 2023639))) (node (node (lf 10268876947) (lf 1135019265344110668) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 124804502618132) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549287205854838808) (lf 7231817313704694988822) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3195149)) (node (node (lf 87971266199692) (lf 9298122870339612098590) (lf 87971266199692) (lf 87971266199692)) (node (lf 516129) (lf 1022431475763118118) (lf 516129) (lf 516129)) (node (lf 108203214782563847118798918) (lf 140747823874074) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743))) (node (node (node (lf 1368199) (lf 837756396002066439) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 9371927869829187059758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 6493974566855176880140) (lf 14698504387) (lf 14698504387)) (node (lf 17248936145) (lf 1153022671488221232) (lf 17248936145) (lf 17248936145))) (node (node (lf 113811198828687) (lf 1026919680147488820) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458762415) (lf 9298194960918998990938) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 7010555459613533536270) (lf 6107619411) (lf 6107619411)) (node (lf 140753998905528) (lf 999917878491414608) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 118208171532435) (lf 1135024762768031830) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911211163) (lf 1044959918186889238) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868826) (lf 999889287296352278) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326229)) (node (node (lf 34636696838159) (lf 918833285130780716) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 140749300326448) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 1153018272367902752) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424599))) (node (node (node (lf 1187973) (lf 95666437472300) (lf 1187973) (lf 1187973)) (node (lf 7046766631) (lf 8486529193584326639668) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 828739303424589836) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362329948336) (lf 140749300269104) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 5436219409) (lf 125353251864630) (lf 5436219409) (lf 5436219409)) (node (lf 3288719401) (lf 1022431474018287628) (lf 3288719401) (lf 3288719401)) (node (lf 118761350267028) (lf 999913476015652878) (lf 118761350267028) (lf 118761350267028)) (lf 16980590828)) (node (node (lf 10268893333) (lf 1144039658738401380) (lf 10268893333) (lf 10268893333)) (node (lf 8389042221) (lf 1022418281220735008) (lf 8389042221) (lf 8389042221)) (node (lf 140202699579551) (lf 7969885235038023893014) (lf 140202699579551) (lf 140202699579551)) (lf 3260709)) (node (node (lf 122606218076303) (lf 918836583665713196) (lf 122606218076303) (lf 122606218076303)) (node (lf 56630151028807) (lf 1022431477373730878) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 1153030366995988512) (lf 909387) (lf 909387)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1026938369496236076) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 1022435876628267088) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 1153025969217847332) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 126450682658823) (lf 11476787339) (lf 11476787339)) (node (lf 3959791659) (lf 8043708259921224646714) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945487) (lf 7010438366023221690382) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389566565) (lf 999907981678657598) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 10403111059) (lf 10403111059)) (node (lf 7852171301) (lf 140752723230734) (lf 7852171301) (lf 7852171301)) (node (lf 118211661586583) (lf 1153022669609173012) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 14698111123) (lf 837756396002263070) (lf 14698111123) (lf 14698111123)) (node (lf 69823216607263) (lf 1022431475628900388) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859747) (lf 8560009910810986151962) (lf 1859747) (lf 1859747)) (lf 3522875))) (node (node (node (lf 565253) (lf 8925921287) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 918829986595913774) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 17181728860) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 891803991859052582) (lf 1958119) (lf 1958119))) (node (node (lf 43432789794827) (lf 1135002772535476270) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941189316623) (lf 9298185946023162839116) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 7010483402019495477262) (lf 5436465169) (lf 5436465169)) (node (lf 17249001705) (lf 1153035866970128452) (lf 17249001705) (lf 17249001705))) (node (node (lf 12147957909) (lf 981897977524863054) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 1022401787874983958) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 1153006177068728342) (lf 1777865) (lf 1777865)) (lf 3326221)) (node (node (lf 10335977612) (lf 9298194927933650157598) (lf 10335977612) (lf 10335977612)) (node (lf 466993) (lf 138003608813606) (lf 466993) (lf 466993)) (node (lf 128108608413863) (lf 999889287967440928) (lf 128108608413863) (lf 128108608413863)) (lf 3457357))) (node (node (node (lf 598021) (lf 927828393717252126) (lf 598021) (lf 598021)) (node (lf 96218610196643) (lf 1135006070465806388) (lf 96218610196643) (lf 96218610196643)) (node (lf 51132458688525) (lf 7674584201973245181964) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906709713) (lf 1153025970023153712) (lf 15906709713) (lf 15906709713))) (node (node (lf 7600842271574581174406) (lf 1144013270325116980) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 1022395190134030348) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 999900281875922958) (lf 1728707) (lf 1728707)) (node (lf 1024123) (lf 1044957173300133968) (lf 1024123) (lf 1024123))) (node (node (lf 963857191877664902) (lf 1026940570734198874) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1126004372998013082) (lf 1022407285701640218) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869901) (lf 7010555464011580047382) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 88521357615247) (lf 1035926877187244076) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 1022421581366280248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257893) (lf 1153022670414479392) (lf 15638257893) (lf 15638257893)) (lf 3211609))) (node (node (node (lf 1253521) (lf 8925921324) (lf 1253521) (lf 1253521)) (node (lf 3825606697) (lf 927843783054671926) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 1153025967607234572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 855785090444673080) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 138547525812278) (lf 14026940559) (lf 14026940559)) (node (lf 97318457376912) (lf 1044959917515800588) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 122055320895502) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884832141374)) (node (node (lf 10805780629) (lf 1144040758250029158) (lf 10805780629) (lf 10805780629)) (node (lf 4228341791) (lf 1022424878290599968) (lf 4228341791) (lf 4228341791)) (node (lf 1144036915530088606) (lf 936831192039817238) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227943)) (node (node (lf 122608365592727) (lf 1026922976333217836) (lf 122608365592727) (lf 122608365592727)) (node (lf 98530627489893313900199942) (lf 1044959920871243838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1153035864554209312) (lf 1958125) (lf 1958125)) (lf 3408231))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 8191210140627843104910) (lf 963882476215304236) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486173379) (lf 124809469526084) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958115) (lf 1044923081460252704) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 112155286667271) (lf 1646761) (lf 1646761)) (node (lf 12416524455) (lf 1135020364117164086) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 1153040261258608652) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 999907981276004408) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 918836587625283642) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 1022407284896333838) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1153049057485979662) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9445881521099734106334)) (node (node (lf 14564139161) (lf 837756396002181150) (lf 14564139161) (lf 14564139161)) (node (lf 4228243487) (lf 124809469231136) (lf 4228243487) (lf 4228243487)) (node (lf 6241787937) (lf 140747555438614) (lf 6241787937) (lf 6241787937)) (lf 3457327))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1135026961187029036) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 140752723771472) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 999895885439959078) (lf 2072813) (lf 2072813))) (node (node (lf 1155085) (lf 139646903238700) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 8412697184591615311930) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 999881590177972238) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523800663) (lf 972881979291402302) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 963882479369502796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167217918100) (lf 1022407285298987028) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061571270) (lf 999913476418306068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 102815008776331) (lf 8043618172535514284062) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015844126878) (lf 140754334023716) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474179749) (lf 1153018271965249562) (lf 128108474179749) (lf 128108474179749)) (lf 3227973))) (node (node (node (lf 1105927) (lf 86870344433694) (lf 1105927) (lf 1105927)) (node (lf 1026919682362613892) (lf 9371783754641110941742) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893214411) (lf 17181728990) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 1153035864956862502) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590043142) (lf 98965106638900) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169870) (lf 9298194954321929224270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858316945) (lf 999887087736193038) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577667257) (lf 999913479773749318) (lf 16577667257) (lf 16577667257))) (node (node (lf 30238650343447) (lf 1144027563976278094) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716906541208) (lf 1022424877619511318) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696388745191309338) (lf 7231844335302459260950) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3293455)) (node (node (lf 34636831121435) (lf 918829986595848236) (lf 34636831121435) (lf 34636831121435)) (node (lf 1597507) (lf 1022424879364341808) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 999890387479085088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490127))) (node (node (node (lf 598057) (lf 1026907585519583262) (lf 598057) (lf 598057)) (node (lf 1035920284480454790) (lf 8043699249423435006004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59929625468941) (lf 7231916387398939181068) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248886993) (lf 1153030368069730352) (lf 17248886993) (lf 17248886993))) (node (node (lf 3288473615) (lf 112159112134710) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 1022407284762116108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 882783598464761870) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 127558247841884) (lf 2089211) (lf 2089211))) (node (node (lf 5972893719) (lf 1144034161046044762) (lf 5972893719) (lf 5972893719)) (node (lf 1024059) (lf 124809469181978) (lf 1024059) (lf 1024059)) (node (lf 140202699612375) (lf 1153022669743390742) (lf 140202699612375) (lf 140202699612375)) (lf 3244315)) (node (node (lf 122606352326807) (lf 113254932594732) (lf 122606352326807) (lf 122606352326807)) (node (lf 15369543875) (lf 124809469427768) (lf 15369543875) (lf 15369543875)) (node (lf 1908965) (lf 855771896305139744) (lf 1908965) (lf 1908965)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 2214846489) (lf 1135019264605519916) (lf 2214846489) (lf 2214846489)) (node (lf 8486430125394151096454) (lf 1022435875957178438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 6789149506826970382372) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 117656804573228) (lf 1812045835) (lf 1812045835)) (node (lf 15637749925) (lf 1144034160575987766) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551566) (lf 140752387670028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056419) (lf 972878680756518968) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 981886982274367546) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 1022424877082640398) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 1153006176934510612) (lf 135804653084887) (lf 135804653084887)) (lf 17249067261)) (node (node (lf 10404224882845061103626) (lf 1026907583170314270) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148511) (lf 140754333990944) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520221159456) (lf 6493974574551758274586) (lf 193520221159456) (lf 193520221159456)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1144039658134208556) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 138003609223256) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 999900283486535718) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270128132100) (lf 95666571755566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288703013) (lf 9298194943326812946490) (lf 3288703013) (lf 3288703013)) (node (lf 8781587041621250719886) (lf 7231817309306648477710) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986667575) (lf 140750239793214) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 1026932874287022156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 1022424877485293588) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 140752387735572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 10805797005) (lf 8043699237328807100446) (lf 10805797005) (lf 10805797005)) (node (lf 139650795946142) (lf 1130507971215212582) (lf 139650795946142) (lf 139650795946142)) (node (lf 1062975421309026468) (lf 1153035864151556122) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162439))) (node (node (node (lf 581639) (lf 810734803405406238) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 9298086850338686091310) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198019) (lf 1152999579327774732) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 140752387883046) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198713999) (lf 963869285364187188) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155303) (lf 9372081014206750490710) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1153011674090078222) (lf 14027432081) (lf 14027432081)) (node (lf 15638143161) (lf 140750776664134) (lf 15638143161) (lf 15638143161))) (node (node (lf 84023517438318590189256710) (lf 1026938371710943318) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124557991190806554) (lf 124804636835862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 999887088273063958) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 17044242358287) (lf 1144009971319816236) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624729795) (lf 124806381666352) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 7969786161343779700768) (lf 57731273498697) (lf 57731273498697)) (lf 3260753))) (node (node (node (lf 1253511) (lf 1134993976576671774) (lf 1253511) (lf 1253511)) (node (lf 2751782949) (lf 9298122882434240004148) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1153018271025725452) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153052362330144976) (lf 972874282710007856) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5435957261) (lf 117656670355510) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 1022421578413490188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564237461) (lf 999907978457432078) (lf 14564237461) (lf 14564237461)) (lf 14020088513050675347548)) (node (node (lf 3825475609) (lf 1135032459349426276) (lf 3825475609) (lf 3825475609)) (node (lf 434221) (lf 1022408385615937568) (lf 434221) (lf 434221)) (node (lf 140202699612319) (lf 1153025968278323222) (lf 140202699612319) (lf 140202699612319)) (lf 3522847)) (node (node (lf 87421577519247) (lf 126450682740780) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 140754334187576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908905) (lf 882793494069411872) (lf 1908905) (lf 1908905)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 1035941170838618156) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 1044959921408114758) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 1153018272636338212) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 125351036813319) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 7896125300132025040954) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300559) (lf 5903633721598635327502) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 999906882167013438) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1035930177937129530) (lf 10403094675) (lf 10403094675)) (node (lf 3825639445) (lf 124804099964942) (lf 3825639445) (lf 3825639445)) (node (lf 135804250415255) (lf 1153012774004375572) (lf 135804250415255) (lf 135804250415255)) (lf 3195139)) (node (node (lf 12550660251) (lf 9371729702649489375262) (lf 12550660251) (lf 12550660251)) (node (lf 34638307647519) (lf 1022421580024102948) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876195) (lf 7674566195271317061658) (lf 1876195) (lf 1876195)) (lf 3309881))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 88255274414891845003001860) (lf 810743594062610478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 15235530844) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 999903582021468198) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 927837189810274350) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 9298140910026889052236) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1153006176531857422) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 7674737355146901635140) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1144026464464650316) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 124809469132820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777879) (lf 7305604289999667413014) (lf 1777879) (lf 1777879)) (lf 3244301)) (node (node (lf 87971266199692) (lf 9298140884738121613342) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228325425) (lf 1022435873809694758) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 140752387784730) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663))) (node (node (node (lf 1630343) (lf 837756401169678366) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 9298194936729743179822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 7010483400919983849484) (lf 14698504331) (lf 14698504331)) (node (lf 17248936113) (lf 7969849220534656024624) (lf 17248936113) (lf 17248936113))) (node (node (lf 6420178585566483398790) (lf 1035926879402246196) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 9372081016405773746266) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 792711605917188110) (lf 5839151123) (lf 5839151123)) (node (lf 135255501242552) (lf 1153040265822011472) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 711652314142883974) (lf 1135024762902249558) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 102816351084699) (lf 140752723296278) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331803290) (lf 747680007689912342) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162391)) (node (node (lf 10551816850933027127318) (lf 927840484519739436) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 55530236715075) (lf 140752723509296) (lf 55530236715075) (lf 55530236715075)) (node (lf 1621353597059530792) (lf 7010591498306157215776) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3473751))) (node (node (node (lf 1253509) (lf 95666571690028) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 9298185932829023305780) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 999900281741705228) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153052362061512880) (lf 1044957171152650288) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 9731956877) (lf 126452763508790) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1022435872064864268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14094467220) (lf 1153035863346249742) (lf 14094467220) (lf 14094467220)) (lf 2089087)) (node (node (lf 10805780631) (lf 1135033558861054054) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 855771896774901792) (lf 1564735) (lf 1564735)) (node (lf 140202699514015) (lf 891795195766030358) (lf 140202699514015) (lf 140202699514015)) (lf 3309861)) (node (node (lf 122608365592731) (lf 927843783054671916) (lf 122608365592731) (lf 122608365592731)) (node (lf 47834057990211) (lf 1022435875420307518) (lf 47834057990211) (lf 47834057990211)) (node (lf 909355) (lf 7969930276531855818784) (lf 909355) (lf 909355)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 1135024762163740716) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 124808529150032) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 999913477492047908) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 126452897726508) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 8412643141396086767674) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967695) (lf 7231799294908138962958) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566517) (lf 1153030369009254462) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1144016568860000314) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 140754333843470) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 999903580813508628) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 12550627467) (lf 1134993975837900830) (lf 12550627467) (lf 12550627467)) (node (lf 105015911243935) (lf 124805576359972) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876069) (lf 1153009475872096282) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 1155205) (lf 112159246352389) (lf 1155205) (lf 1155205)) (node (lf 810740302977712260) (lf 981880382318624814) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 17181925468) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 999907980068044838) (lf 2089199) (lf 2089199))) (node (node (lf 43433863667727) (lf 1135002772669693998) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 9298194953222417596492) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436448841) (lf 7231844330904412749838) (lf 5436448841) (lf 5436448841)) (node (lf 17249001689) (lf 1153040265016705092) (lf 17249001689) (lf 17249001689))) (node (node (lf 1253525) (lf 1026933973798649934) (lf 1253525) (lf 1253525)) (node (lf 3825655861) (lf 1022405086409916438) (lf 3825655861) (lf 3825655861)) (node (lf 1777817) (lf 6051252714582900473878) (lf 1777817) (lf 1777817)) (lf 3162383)) (node (node (lf 10738630796) (lf 9372080983420424912926) (lf 10738630796) (lf 10738630796)) (node (lf 466977) (lf 1044959919260631078) (lf 466977) (lf 466977)) (node (lf 131407143297191) (lf 6494001599448057430048) (lf 131407143297191) (lf 131407143297191)) (lf 3490125))) (node (node (node (lf 204817) (lf 963857190736281630) (lf 204817) (lf 204817)) (node (lf 127005338443943) (lf 7600896326860307644468) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140421) (lf 738667310877016076) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906709681) (lf 7674728336952530599984) (lf 15906709681) (lf 15906709681))) (node (node (lf 7600842271574514024582) (lf 1144013270459334708) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 1022398488668962828) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1153022669206519822) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 140752388227152) (lf 1040507) (lf 1040507))) (node (node (lf 963857191810515078) (lf 1026940570868416602) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126002723126591642) (lf 1022424877887946778) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369947) (lf 999895884366217238) (lf 8389369947) (lf 8389369947)) (lf 3293463)) (node (node (lf 105014166282395) (lf 1135006070465789996) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953940559313576148996) (lf 1022424879901212728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908967) (lf 7231979448788838760480) (lf 1908967) (lf 1908967)) (lf 3227993))) (node (node (node (lf 1384593) (lf 102263507337260) (lf 1384593) (lf 1384593)) (node (lf 7046832169) (lf 1135009369000722486) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697804) (lf 999906878811570188) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958515) (lf 999903583229427768) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 139646903238710) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 140752723214348) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 1044913185855602702) (lf 65426915254295) (lf 65426915254295)) (lf 1720444884832075838)) (node (node (lf 12416393365) (lf 1144052852743716988) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 1022425977802244128) (lf 8523341883) (lf 8523341883)) (node (lf 1144036915530023070) (lf 999913476552523798) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260711)) (node (node (lf 122608365592719) (lf 1035930175722176556) (lf 122608365592719) (lf 122608365592719)) (node (lf 98531217785703672605851654) (lf 140752723623998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 972865486616985632) (lf 1941731) (lf 1941731)) (lf 3424615))))) (node (node (node (node (node (lf 286727) (lf 3211625) (lf 286727) (lf 286727)) (node (lf 8191210140627843072142) (lf 981896874993221676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023044291) (lf 140752723673156) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 140748226527264) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 112159246352428) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 1035945568885194806) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 122055186677772) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023651) (lf 936849883737489464) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 927843783054671879) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1022408384407977998) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 999881590580625428) (lf 122610110882003) (lf 122610110882003)) (lf 9445881521099734106302)) (node (node (lf 1269787) (lf 918821190502809630) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 138003608764448) (lf 8523341871) (lf 8523341871)) (node (lf 5973352481) (lf 1044957169407819798) (lf 5973352481) (lf 5973352481)) (lf 3522863))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 1144034160575987756) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 140754334384208) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 1153018272770555942) (lf 1941709) (lf 1941709))) (node (node (lf 9887652990688889487364) (lf 139646432804871) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758539) (lf 9298140900131284402234) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 1153003977508569102) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523800631) (lf 999917877283455038) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 981896878013235276) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 1022408384810631188) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8191327264458147414166) (lf 1153035863748902932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 120409073901723) (lf 8412553054010376405022) (lf 120409073901723) (lf 120409073901723)) (node (lf 139650796044462) (lf 1022413883576811558) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307497435301) (lf 999903581216161818) (lf 130307497435301) (lf 130307497435301)) (lf 3260741))) (node (node (node (lf 122887) (lf 86870478651422) (lf 122887) (lf 122887)) (node (lf 1368103) (lf 8043699246124900122670) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 17181925598) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 999917875672842278) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044522893318) (lf 837768495797583924) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524510375) (lf 9372081009808703979598) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448521) (lf 8560009904213916385294) (lf 14027448521) (lf 14027448521)) (node (lf 17248887001) (lf 1153035867104346182) (lf 17248887001) (lf 17248887001))) (node (node (lf 30238650327059) (lf 1144027564110495822) (lf 30238650327059) (lf 30238650327059)) (node (lf 1531963) (lf 1022425977131155478) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 7305631311597431685142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326223)) (node (node (lf 18144022421519) (lf 981880382318559276) (lf 18144022421519) (lf 18144022421519)) (node (lf 4765294659) (lf 1022425978875985968) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1153012774809681952) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178833))) (node (node (node (lf 79791760605869320014184452) (lf 1035914784774340638) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035923583082487942) (lf 9298077846437966217268) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947140) (lf 7674638245168773726220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248886961) (lf 7969930285327948841008) (lf 17248886961) (lf 17248886961))) (node (node (lf 5435957263) (lf 113258623778870) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 1022408384273760268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 999906878945787918) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 17181687900) (lf 2056411) (lf 2056411))) (node (node (lf 2214797333) (lf 1144034161180262490) (lf 2214797333) (lf 2214797333)) (node (lf 3959857197) (lf 1044959918455324698) (lf 3959857197) (lf 3959857197)) (node (lf 122610245099679) (lf 855766398747000854) (lf 122610245099679) (lf 122610245099679)) (lf 3277083)) (node (node (lf 105014166282383) (lf 117653515976748) (lf 105014166282383) (lf 105014166282383)) (node (lf 13758963909) (lf 138003608961080) (lf 13758963909) (lf 13758963909)) (node (lf 15638241481) (lf 999903581618815008) (lf 15638241481) (lf 15638241481)) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 270367) (lf 1144026463994478636) (lf 270367) (lf 270367)) (node (lf 8486466154191170060422) (lf 124807858061382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 7305658340891777351716) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 119855693643820) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 1035953265466703926) (lf 12416589993) (lf 12416589993)) (node (lf 12322920480632667160590) (lf 999880490666328078) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 122058139467832) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 981886979388424199) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1022425976594284558) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 7010483405318030360596) (lf 122610110881943) (lf 122610110881943)) (lf 2105599)) (node (node (lf 10404368998033136959498) (lf 1134993975837818910) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216705591) (lf 1022408385884373028) (lf 69823216705591) (lf 69823216705591)) (node (lf 193519952724000) (lf 7010483408616565243930) (lf 193519952724000) (lf 193519952724000)) (lf 3473719))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1135033558256893996) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1044959922616074328) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 8560118003799113007142) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797121270329483268) (lf 837765197128482862) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 9372080998813587701818) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 7305604285601620901902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2089207) (lf 1044957172092174398) (lf 2089207) (lf 2089207))) (node (node (lf 1243022085866012676) (lf 1035940073541779532) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638441930775) (lf 1022425976996937748) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 5903651740395191353366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 10403094669) (lf 9298077834343338311710) (lf 10403094669) (lf 10403094669)) (node (lf 516153) (lf 1022424878693253158) (lf 516153) (lf 516153)) (node (lf 1892455) (lf 999917874867535898) (lf 1892455) (lf 1892455)) (lf 3211591))) (node (node (node (lf 1171591) (lf 86870478733342) (lf 1171591) (lf 1171591)) (node (lf 56628540137507) (lf 9298122879135705120814) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698537163) (lf 999880490532110348) (lf 14698537163) (lf 14698537163)) (node (lf 17248936169) (lf 7010591507102250238000) (lf 17248936169) (lf 17248936169))) (node (node (lf 113810124955787) (lf 981883683739484212) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524477583) (lf 8486529214475047567450) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 999890386271125518) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753999036632) (lf 1044957172629045318) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 84023517546404981246148614) (lf 1026938371845161046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 124809469149206) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 8560009908611962896406) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 34636696870935) (lf 98959670804524) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161600707) (lf 124809469362224) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 792721501521838112) (lf 57731273498665) (lf 57731273498665)) (lf 3342673))) (node (node (node (lf 1384583) (lf 1144001175697211422) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 8486484157588052852788) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 7231952416195958210572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153052362330144944) (lf 1153040263674527792) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 3288604689) (lf 119855693643830) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1022424876948422668) (lf 1450033) (lf 1450033)) (node (lf 14497235140) (lf 1153030365788028942) (lf 14497235140) (lf 14497235140)) (lf 140754468946156)) (node (node (lf 5972959257) (lf 1135032459483644004) (lf 5972959257) (lf 5972959257)) (node (lf 1024053) (lf 1022413883174158368) (lf 1024053) (lf 1024053)) (node (lf 140202699579599) (lf 882787996511272982) (lf 140202699579599) (lf 140202699579599)) (lf 3195173)) (node (node (lf 122606218076311) (lf 138546787041324) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 1022424880303865918) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 891800693324169248) (lf 909421) (lf 909421)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 10805829777) (lf 1135020364117164076) (lf 10805829777) (lf 10805829777)) (node (lf 4899528773) (lf 140752723689542) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 828752497564123172) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 125353386082348) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 9298077849736501100602) (lf 1400875) (lf 1400875)) (node (lf 122609573945543) (lf 6124994650483552600078) (lf 122609573945543) (lf 122609573945543)) (node (lf 1728691) (lf 1153029269497610302) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1135009369605242938) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 124809469083662) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 999895884231999508) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 14698143899) (lf 6862999530218191224862) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672815) (lf 1022424878559035428) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 720660608948895770) (lf 1892579) (lf 1892579)) (lf 3391803))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 9297969756748374245422) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564335817) (lf 16846143580) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 1153025969352065062) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 963865986829303854) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 9371927886321861476428) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465229) (lf 6125039686479826386958) (lf 5436465229) (lf 5436465229)) (node (lf 17114783959) (lf 999907982081310788) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220755) (lf 1144026464598868044) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 1044959918052671508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 7674539171474529533974) (lf 14564384969) (lf 14564384969)) (lf 3260685)) (node (node (lf 10738679956) (lf 8486529181489698734110) (lf 10738679956) (lf 10738679956)) (node (lf 4228325409) (lf 124805710577702) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 6493992592248802672672) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375437))) (node (node (node (lf 139271) (lf 918821194328277022) (lf 139271) (lf 139271)) (node (lf 88859811120682653817520134) (lf 9372080992216517935150) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 7969714092754625363980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040730801) (lf 855780692398161968) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600770206283894702214) (lf 1135006071070359604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904807) (lf 9298194966416557129828) (lf 105015105904807) (lf 105015105904807)) (node (lf 1761491) (lf 999895883829346318) (lf 1761491) (lf 1761491)) (node (lf 140753059381432) (lf 122059750080592) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 7895918115861830975622) (lf 1144031962022789206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078634) (lf 140754333909014) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126020317460381850) (lf 999890386807996438) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211543)) (node (node (lf 10551816850933027094542) (lf 981883680853491756) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 55530505183301) (lf 140749300523056) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621353596925313064) (lf 828750298540867616) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3490135))) (node (node (node (lf 1384581) (lf 98964972404780) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 9298194940028278063156) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027697860) (lf 855760901188861964) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153051262549885104) (lf 140752387964976) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10805715087) (lf 126452897726518) (lf 10805715087) (lf 10805715087)) (node (lf 11879702697) (lf 124803965747212) (lf 11879702697) (lf 11879702697)) (node (lf 14497120404) (lf 999917874062229518) (lf 14497120404) (lf 14497120404)) (lf 1720444884832141422)) (node (node (lf 12416393367) (lf 1135033558995271782) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 1022421579755667488) (lf 4228341815) (lf 4228341815)) (node (lf 1144036915530088654) (lf 999907978994302998) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3162407)) (node (node (lf 105014031999119) (lf 963872580610506796) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630151012419) (lf 124809469476926) (lf 56630151012419) (lf 56630151012419)) (node (lf 614443) (lf 936836689597956128) (lf 614443) (lf 614443)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 1144031961552699436) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 124809469624400) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 1153035864822644772) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 138547391594540) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 9298086856935755857978) (lf 11745452195) (lf 11745452195)) (node (lf 122609439695047) (lf 7305586271203111387150) (lf 122609439695047) (lf 122609439695047)) (node (lf 7852564533) (lf 936853182272372798) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 1144016568389681159) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 1022399588717477908) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 1153025968144105492) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 14698111115) (lf 1144001175226859550) (lf 14698111115) (lf 14698111115)) (node (lf 140200551866543) (lf 124809469263908) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 999890387076431898) (lf 57731139018789) (lf 57731139018789)) (lf 3522881))) (node (node (node (lf 1220741) (lf 113258623778823) (lf 1220741) (lf 1220741)) (node (lf 1026913085091496068) (lf 1135002771930923054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 127558584352872) (lf 5302231115) (lf 5302231115)) (node (lf 1958095) (lf 1153030367398641702) (lf 1958095) (lf 1958095))) (node (node (lf 81604190059559036492267526) (lf 1144009971790233646) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 9372081008709192351820) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448785) (lf 7305631307199385174030) (lf 5436448785) (lf 5436448785)) (node (lf 17249001657) (lf 122058944774212) (lf 17249001657) (lf 17249001657))) (node (node (lf 12147957909) (lf 1035941173053407310) (lf 12147957909) (lf 12147957909)) (node (lf 11511025036863824265240) (lf 1022407285433204758) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 6125039690877872898070) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 1302559) (lf 810743593928343596) (lf 1302559) (lf 1302559)) (node (lf 401441) (lf 140752723427366) (lf 401441) (lf 401441)) (node (lf 135805189808295) (lf 6789149504627947126816) (lf 135805189808295) (lf 135805189808295)) (lf 3408207))) (node (node (node (lf 335889) (lf 981871589111578654) (lf 335889) (lf 335889)) (node (lf 127005338427555) (lf 8412553066105004310580) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 999889286625263628) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919761) (lf 882802290162434096) (lf 17248919761) (lf 17248919761))) (node (node (lf 1187857) (lf 102263507337270) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 1022399588180606988) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 855762000700489742) (lf 14698602707) (lf 14698602707)) (node (lf 1007707) (lf 122060286951512) (lf 1007707) (lf 1007707))) (node (node (lf 1677910037) (lf 1035947770123173978) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1022425977399590938) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 1153018271696814102) (lf 68725718605901) (lf 68725718605901)) (lf 3326231)) (node (node (lf 122606352326811) (lf 1144013269854748716) (lf 122606352326811) (lf 122606352326811)) (node (lf 11953940561512800755716) (lf 1022431476971077688) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257865) (lf 7305766425083811184672) (lf 15638257865) (lf 15638257865)) (lf 3277145))) (node (node (node (lf 1646737) (lf 102258474057735) (lf 1646737) (lf 1646737)) (node (lf 7046897705) (lf 1144016568389681206) (lf 7046897705) (lf 7046897705)) (node (lf 1062962225558880396) (lf 1153029266142167052) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 1153025970560024632) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 139646432886791) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1022398488803180558) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788998) (lf 140747018567694) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 14093884496544902529086)) (node (node (lf 14563877013) (lf 1144052852877934716) (lf 14563877013) (lf 14563877013)) (node (lf 4228309039) (lf 1022431475360464928) (lf 4228309039) (lf 4228309039)) (node (lf 1144036915261587614) (lf 1153035863883120662) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3309863)) (node (node (lf 7010483411371519295630) (lf 1135009369000722476) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821732469624815622) (lf 140754334236734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 999917875270189088) (lf 2056429) (lf 2056429)) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 8191210140077751713934) (lf 1026932871938015276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023109831) (lf 140754334285892) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 1044957170078908448) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 113258623778860) (lf 1138699) (lf 1138699)) (node (lf 11879653541) (lf 1135024762163740726) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551622) (lf 1044912086343974924) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023635) (lf 999913478834225208) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252850316) (lf 927843786880041018) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1022413881966198798) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1153003977911222292) (lf 119311441748167) (lf 119311441748167)) (lf 9408965512754617893054)) (node (node (lf 50031738740763) (lf 927828389891768350) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1044959918857977888) (lf 8523341855) (lf 8523341855)) (node (lf 193520221225040) (lf 140752387751958) (lf 193520221225040) (lf 193520221225040)) (lf 3309873))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1035953265466703916) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 124809066020952) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 7231952430489609371686) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 139647037456428) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837765199679471754) (lf 8486529196882861523002) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125297862) (lf 5903651735997144842254) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 1153040264614051902) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836929063844724740) (lf 1026932874152804428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517749035156) (lf 1022413882368851988) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571222) (lf 122055723548692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227913)) (node (node (lf 8043618172539877081226) (lf 9297996769550045495326) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139650796044446) (lf 1022418281623388198) (lf 139650796044446) (lf 139650796044446)) (node (lf 1062977070778040516) (lf 1153025968546758682) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3293509))) (node (node (node (lf 188423) (lf 783713199668314119) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 9298077843139431333934) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698520779) (lf 140753059471464) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 122056931508262) (lf 17114718415) (lf 17114718415))) (node (node (lf 96216999387275) (lf 918833289090400308) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155307) (lf 9298140915524447191126) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448465) (lf 1153009475066789902) (lf 14027448465) (lf 14027448465)) (node (lf 17248886969) (lf 999917877820325958) (lf 17248886969) (lf 17248886969))) (node (node (lf 47832447049751) (lf 981902375437156438) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341787) (lf 1022431474689376278) (lf 4228341787) (lf 4228341787)) (node (lf 122610245066955) (lf 7674566193072293806102) (lf 122610245066955) (lf 122610245066955)) (lf 3178773)) (node (node (lf 34636831121431) (lf 1026916379263352876) (lf 34636831121431) (lf 34636831121431)) (node (lf 13356277955) (lf 1022431476434206768) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 6789194540624220913696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601))) (node (node (node (lf 1106053) (lf 1134993976442454046) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 8486430114392524308532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 792710506405560332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638077617) (lf 936845485690978352) (lf 15638077617) (lf 15638077617))) (node (node (lf 2214731789) (lf 113254932594695) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 1022413881831981068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564352197) (lf 1153029266276384782) (lf 14564352197) (lf 14564352197)) (node (lf 2056379) (lf 140753058463836) (lf 2056379) (lf 2056379))) (node (node (lf 3825410069) (lf 1035953267547095140) (lf 3825410069) (lf 3825410069)) (node (lf 8389091381) (lf 140752723329050) (lf 8389091381) (lf 8389091381)) (node (lf 140202699612367) (lf 999903580947726358) (lf 140202699612367) (lf 140202699612367)) (lf 3408159)) (node (node (lf 122606352326799) (lf 119852807667756) (lf 122606352326799) (lf 122606352326799)) (node (lf 15369576645) (lf 1044959920468590648) (lf 15369576645) (lf 15369576645)) (node (lf 15638241449) (lf 8560145022098342395936) (lf 15638241449) (lf 15638241449)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 270361) (lf 981897974504865836) (lf 270361) (lf 270361)) (node (lf 8486466157489772093574) (lf 124809469542470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056395) (lf 999890387747520548) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 119855827861548) (lf 9597722763) (lf 9597722763)) (node (lf 15637815465) (lf 1135033558256894006) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300615) (lf 1153002877996924942) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 140752388030520) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 981886982408585274) (lf 1812127763) (lf 1812127763)) (node (lf 3557187621) (lf 1022431474152505358) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415303) (lf 999887088138846228) (lf 135804250415303) (lf 135804250415303)) (lf 2105597)) (node (node (lf 10671579283) (lf 1144001175226777630) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705583) (lf 1022413883442593828) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 7231844337501482516506) (lf 827491) (lf 827491)) (lf 3522871))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1144040757645852716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 140752723837016) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 1153022670817132582) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758472331) (lf 837765192095219719) (lf 13758472331) (lf 13758472331)) (node (lf 3288702989) (lf 9298086866831360507980) (lf 3288702989) (lf 3288702989)) (node (lf 8781650092566125265038) (lf 7674539167076483022862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023655) (lf 140752388079678) (lf 2023655) (lf 2023655))) (node (node (lf 1243022086067363844) (lf 1135019265209892940) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 31339772698647) (lf 1022431474555158548) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 7010456384819777716246) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 10805747853) (lf 9298086841542593069086) (lf 10805747853) (lf 10805747853)) (node (lf 516145) (lf 1022425978204897318) (lf 516145) (lf 516145)) (node (lf 57731273252903) (lf 122056126201882) (lf 57731273252903) (lf 57731273252903)) (lf 3227975))) (node (node (node (lf 1237127) (lf 837756401035460638) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 9298140893534214635566) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 999881590043754508) (lf 13893197963) (lf 13893197963)) (node (lf 16040927441) (lf 999900284157624368) (lf 16040927441) (lf 16040927441))) (node (node (lf 113811198697611) (lf 981883683873701940) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155279) (lf 9298185953719744233562) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1153012773601722382) (lf 1728595) (lf 1728595)) (node (lf 140753999036600) (lf 140752388145222) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 118207768879251) (lf 1035945571099918422) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 138003608682518) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868874) (lf 1153009475603660822) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293461)) (node (node (lf 34636696870927) (lf 837768490630152236) (lf 34636696870927) (lf 34636696870927)) (node (lf 8338874188302428700867) (lf 1044959919931719728) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 999895885037305888) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408215))) (node (node (node (lf 1646727) (lf 1144001175831429150) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 9298140896832749518900) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 7674674273965792755724) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469257216176) (lf 122057602596912) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5436088337) (lf 119855827861558) (lf 5436088337) (lf 5436088337)) (node (lf 3288719405) (lf 1022425976460066828) (lf 3288719405) (lf 3288719405)) (node (lf 14497235092) (lf 936826793993306126) (lf 14497235092) (lf 14497235092)) (lf 17181942010)) (node (node (lf 5973155865) (lf 1144039658604183652) (lf 5973155865) (lf 5973155865)) (node (lf 1024045) (lf 1130500274231050272) (lf 1024045) (lf 1024045)) (node (lf 122609976598687) (lf 999906879482658838) (lf 122609976598687) (lf 122609976598687)) (lf 3227941)) (node (node (lf 105014032031887) (lf 139646432886828) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 1022425979815510078) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 999907979665391648) (lf 893003) (lf 893003)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 981902372551442476) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 140754334302278) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 855774095328395300) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 126452763508780) (lf 10403045515) (lf 10403045515)) (node (lf 3154485291) (lf 7896134307331279798330) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 6493929531958414721038) (lf 114912858267791) (lf 114912858267791)) (node (lf 1126035161941164210) (lf 891817185998585918) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161191059) (lf 1135009369000722439) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 1044959917650018318) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 1153018271562596372) (lf 122609976631447) (lf 122609976631447)) (lf 3293443)) (node (node (lf 12550627475) (lf 9297969747952281223198) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672799) (lf 1022425978070679588) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 999887088541499418) (lf 1859779) (lf 1859779)) (lf 3506491))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 837765192095285294) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 127558583386204) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 7305793449980110340134) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789811215) (lf 1035923580867362862) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994343) (lf 8486529206778466173004) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465225) (lf 6493974567954688507918) (lf 5436465225) (lf 5436465225)) (node (lf 16577781975) (lf 999913479639531588) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925139) (lf 963883579015348302) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 140752723279892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 999883789738131478) (lf 14564384921) (lf 14564384921)) (lf 3293453)) (node (node (lf 10738679948) (lf 9298185920734395400222) (lf 10738679948) (lf 10738679948)) (node (lf 4228259873) (lf 124809469280294) (lf 4228259873) (lf 4228259873)) (node (lf 135805324288199) (lf 7010501426313609642016) (lf 135805324288199) (lf 135805324288199)) (lf 3391821))) (node (node (node (lf 598023) (lf 918821194462494750) (lf 598023) (lf 598023)) (node (lf 88859811120685952419553286) (lf 981883680853508148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 720652912367501324) (lf 1679437) (lf 1679437)) (node (lf 17248919785) (lf 999903582692556848) (lf 17248919785) (lf 17248919785))) (node (node (lf 7600842263877932630150) (lf 1135006071204577332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 9372081023002843512934) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794259) (lf 1153018271159943182) (lf 1794259) (lf 1794259)) (node (lf 2056315) (lf 140751447752784) (lf 2056315) (lf 2056315))) (node (node (lf 963853893275631750) (lf 1144031962157006934) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078618) (lf 1022405086678351898) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956382669815962) (lf 1153012774138593302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227927)) (node (node (lf 88521357615255) (lf 1026919677798285356) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953832472922519257092) (lf 140754334122032) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257893) (lf 999900283083882528) (lf 15638257893) (lf 15638257893)) (lf 3178841))) (node (node (node (lf 1646725) (lf 98965106622508) (lf 1646725) (lf 1646725)) (node (lf 7046766629) (lf 9372080995515052818484) (lf 7046766629) (lf 7046766629)) (node (lf 936861435992506508) (lf 999903580276637708) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974965) (lf 1153049059767681072) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 138547391594550) (lf 11879456911) (lf 11879456911)) (node (lf 11879702673) (lf 124809469067276) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1153040261392826382) (lf 1761367) (lf 1761367)) (lf 14093884496544902529086)) (node (node (lf 14563877015) (lf 1144040758115811430) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 1130507970812559392) (lf 4228341807) (lf 4228341807)) (node (lf 1004422578034032798) (lf 1153030366324899862) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211559)) (node (node (lf 122606218043535) (lf 981886979388424236) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687948871) (lf 138003609010238) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 999913477223612448) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 1026940568519524396) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 138003609157712) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 122056797290532) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 138546786959367) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 8043744288718243676218) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 7674521152677973508110) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 999913479236878398) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1144016568994218042) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1022401787740766228) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 1153029266679037972) (lf 135804653068439) (lf 135804653068439)) (lf 3547567)) (node (node (lf 14698373275) (lf 7600896314765679738910) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866527) (lf 1044959919126413348) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 1153012774407028762) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567))) (node (node (node (lf 1351813) (lf 138547525812229) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 1144009971319881774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 138004280361064) (lf 6107537483) (lf 6107537483)) (node (lf 1958063) (lf 936839988132839462) (lf 1958063) (lf 1958063))) (node (node (lf 81605370651179753903570950) (lf 1144009971319816199) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 9298140911126400680014) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 7674566188674247294990) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577798361) (lf 140750642446404) (lf 16577798361) (lf 16577798361))) (node (node (lf 1482901) (lf 1135020364721520718) (lf 1482901) (lf 1482901)) (node (lf 12416622761) (lf 1022408384944848918) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388745191374922) (lf 6493974572352735019030) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3244303)) (node (node (lf 18144022454295) (lf 95661135872044) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825606689) (lf 140754334040102) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 7010510433512864399392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440975))) (node (node (node (lf 598033) (lf 981871586225405959) (lf 598033) (lf 598033)) (node (lf 783718705347707014) (lf 9297996781644673400884) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132727140365) (lf 1153011673955860492) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248919729) (lf 1153029268558086192) (lf 17248919729) (lf 17248919729))) (node (node (lf 1140973581) (lf 102258474139655) (lf 1140973581) (lf 1140973581)) (node (lf 131404458745999) (lf 1022401787203895308) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 999903580410855438) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 140751984623704) (lf 1007675) (lf 1007675))) (node (node (lf 2214797335) (lf 1135026961791287386) (lf 2214797335) (lf 2214797335)) (node (lf 483381) (lf 1022431474957811738) (lf 483381) (lf 483381)) (node (lf 8389369933) (lf 828744800982728726) (lf 8389369933) (lf 8389369933)) (lf 3162395)) (node (node (lf 88521357582479) (lf 102258474139692) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490495683) (lf 1022435875017654328) (lf 13490495683) (lf 13490495683)) (node (lf 15638257833) (lf 7674701306558673305632) (lf 15638257833) (lf 15638257833)) (lf 3359067))) (node (node (node (lf 1384601) (lf 102263641554988) (lf 1384601) (lf 1384601)) (node (lf 11342766245) (lf 1135019264605519926) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027648652) (lf 999913475881435148) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 7674728341350577111096) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 139647037456438) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 1022399588314824718) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 1044957168870948878) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304358756543)) (node (node (lf 12416458905) (lf 810734797835304990) (lf 12416458905) (lf 12416458905)) (node (lf 4228309023) (lf 1022435873407041568) (lf 4228309023) (lf 4228309023)) (node (lf 6241853521) (lf 999917874599100438) (lf 6241853521) (lf 6241853521)) (lf 3408175)) (node (node (lf 8191075032088930599054) (lf 1144016568389681196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217821735768226848774) (lf 1022435875822960708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 1153040262600785952) (lf 1941707) (lf 1941707)) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p28620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x402e37186e71fef2ab41b08a309747244c33385db0bd6172452e858f201e1b94371860f0c0a14bc5d18ad312fa2b5c62285330a762b2c2ba808509a203dc17b84ab14aa0fb43188f738d4e13f47b985b098931bf47fb89408e63207c3984ba39226199c2ed85eb0b9229742c7900f0dae183c30286e71746301c61dcc3b1715301e0c08bab820202125d1c04d00a624644ba84ab0c5a1a8447c8941071a1bf441988130ffa3f1c299895292272974807868b0d061814336866b0d9e402c146810512262e8c0428f4100a617045d589749227244c5d1c03f008231245d1859d180d244e08286830d9e0a3480580851e82181434586830b82014c3738bab06c6244a5d5cc49177e16bc60b4aa9849e2eaa52ed00f0d161a0c3028a5d1552178c336866b0b4e1b3c14681050082021480a86e720330dbc80bc36310fd40563739013923240461b088a0a01f1a0c30285e90cd610d4366500d82060212554c6e715520dbc1b189f895531b9c55483611451297634186e7201629743688beb03020eec5c54a5d8bc60d0452e8aa906be29ca52ec3410bc60db41b18a5ca0171a0c36681830d9d40261fb893a987730942c18c3aa00f14ec36850058a6615d4622495992b625640425003849e1b8c37383a504ca2eaa800cf5709dd1ca6394812910221d323e4c72710321f227ffc30d06853ff630886051e82021402682ea8edf20643b74ffb92de25c40424ff981f202127fbc8331fae3f1a7fac37b17f93fce0c180849fe318fc1734fef84e608ba7f6c3cd078e13b27f5c309060e3e327cdc6e30c923e6a3ccc7990f3e1fa27f4c6e30d66190438243378d560cda376c6e50dd93f9e37086ec9fcb040410b47d190361f427f1c4d70a9d3f863f987c29fbf060c1468fdd820a02127edc79f0f313f663c68fd790261ff2161c2ef058517de14c85f69fab101c2df4fd38dbe061c2a14fd18fda162a3dbc7b71f9f20943f74f758b223dd27e6c6a10c5a1bd27e5c0f701a93f2630586910aa90cde0a383369f8f0fdc2d84f898e423e227e2c30709da3f0e1f080309f8313042554f91888611d2779c43301093bbe3738eef06b63bcc18383091f213c363738f0c8ebf20743af4f639ec60192777c6e70c260a8c1528eee8f271fac3c94fbf89a213fa7dec6250cd53eee40785f69f7318ec3814fa5889a3e927dbc6b50e053e3e3738695060e0c247c785568e331c644114f7f8dba10fc30d8f7e9f6b0a7c30a4fb387d211d27d8c69509dd3ebe41687de9f131b742a185410be23e227d6c6db0df520ae31986fa8fe31a9437c47218db220ac41787210e3220843f08fac8e3b1c743f84fad8a8615042f786790dd53eae08c815a9f531a9437a4fa789b2136c018452b851e0be2292c52b0d0e149237bc6350db61a941ca86f69f4b18f430a4fa3889e112c0184fa18db61bac3c28f9f8db61a8431686f68b6b16442da4f9d8b2a190c20386b70b8d3e6e1ce87049f330a1413f85a8901b16542cc82608eff17dc160880d104a1dfa3f3c71d0fcd3e5e30d855d1e231b6c7ca86eb10421c843ef882b1e213e5622086330db619dc33c86f51e4a14fa7c9c8250fc13e462298f8f88a200c27c6c449088a00c2792cf250fc13e2e7bc88309f1319f437a4f878b2e16640184f858d461bd23dcc8130f713e0e0d081a300613e0626a85289eff20bc38c87e110561c84410855d0dd619e429f4f7d8db61bda7b6c22504cd1e167b6882a8e3f1c7c3c2471b8db61c6a7bdc3b906653de640d87fa9eef0a6c1604f7587ee16d27b9c7fd10261f4a38dc297070a1c6a3c1c5f70fca204c407471b8dfa20cc38d878305de0b0237ac6db0de93dc63d588029edf1f7c7b6c82d10413dae40987829ed3036c06c802500f205527b3c25f0c8a098a7b2c05104be19147974f6390221ca27b0c3c708153d7e020809508da02ca7aec05105020b2c12f411789ba154208ac117022a1a5a7adc30106a93d6634486950a451416282850b0d2d3d5e01e817b01093d562dc842d1e793d4e2ca85bb0c293d4610e823c9e9f014c1e5844308113d362c9859707d53d2e6ee841b1bcd3d2624e83cb08113d1e11182a69e873d0c7a2840f081a12541e384749e8b109c21484749e8712742084f3d80a23cf2000c00b00020aac1174f4180a20a0c0424f3f8a96185279ec263005e103279dc51b0a2a1a5a79cc053085a021279bc5d9047d3cd60d483269e6706bc193476d903e1db2797c27f1e5d3cc60bf82169e5f014410e82629e5b014414082648f5720743d54f2b886e0212794c64b09613c9e78485869e4b1c644174467896a10f42334eed9dda155a791c40100613c8625a858a9e03163c34e86191e013c7e18083268de31b843784f1d84020b3c0ff4f1b8b26169a78cc75710321cfa78bc4d71e2b1b9422385549e2704fc0da4f118db618cc22086f50cfa14fa787c6e11e1b18ac378479d8e3e1e72785c4310d993c2677b87ec9e0f051c0e94ef18dca3bc2781c6e51e053c162c983e90b551e5641287949de313742268ef09e07137422685549e0308b42d04eff896a161a77ec6db0fbe1f843908719104220bc37585ed0de93bee36d8635052e1bdc77cc5f7105e20944064ef7905a20aa77ac13f06453bce2aa869506b53bc62b0854e9ddf1554776c4e309ca00c2208c3cb08213bae21e83f7090d) (ReplayFast.packedGroup 6 0x137c2708030a093183430580a11f0d411e0dd81b5012202ca2d9c62d0b65411607c84932079410e24790418796102a81fc6850d9940f604d80d4a077013402882e4a073178c36650378dba1b6c5694fd58d6218f42ca85db1fa940d62c7859115a9122e21e84b5091540ce74783bf1c1140c635086a315913c2e67082b91c693b8e7718e1f0b3a3af22d3cf0b0b4d40be35886d0a05b1ac429986d0a01700a4227900aa057138429b8528a0531a24813c6cd0d9e060c1a150258c7a110c2564d8f89ae1a5a6a1c06d004208fa65dccbb1a86072c6c750239b2a35240e58cc0a04318f42608670a03f14e4366501b8c7a17a4262866a9f9f164431886a92035208e7e78822a037093c2d94e0d8b2a3832716c6ad1059019e0338e2d06de403e1b1887aa00b1ab47cd4e2d80ce38b41b78bab10e93dce11688a2915b0d8c4564e37807a00fc78f88d89c5b0db403349778ebe062a40dc97706fa0bf419d858f0c621aa4127881b066617243c785b30f3e2002713c03d007606ca706c5db0d5e203a705c5db184b18e433647c190261f02033c06706d62272033c8d5008200f401f8c2500ce010401e8d3b8d9613d261dc30b0d2d30c67ec8aa8984b0c9460bc69509e52eae01e803f1e3d1f0e17787c295530bf419d833294bb1824338406780ce00fc5d0806700821efc4b58c050b3a311a4afc26b177524fe16482cf06b923be0328aa9015920b631d8704903700fc0208e0b1c5a1674713480f8c7217022fbc5711f71019e02087bf12d601cc038801700ce1b5c2fb897b0d5a3ee431d86cd0e0a14bc4078867042e083447b81531036051c2998950903700fc0208d4d1a86167469d480f8b1e019c00c801b007e010403a80770ad615c42b983a112be254449f84091172097c47b84d10c6e16fc4b983f7049e3dcc706859d1c6d17de2fb8687007a010427947c3852e0b022fbc0410bee24fc31e866b09661304366853312a214bc497803d0f861fee4af87df89ae13ca3e1c6db087e13442ac853f0fbe20b43f685868bef12043e1863f0cd601c403b85f709991f0e0388075113a1f0c4b9863905f219b23e1c6a1117218cc47b824f0e351efe2c98a5c8df71fec40d87be8bef130449f86330de612cc02088ef0876184c303860b088e1bec4b98fcd1066204c3e0880f091602d43e185f712d629762f185a68bef25cc350858f0bee22e41c2889d0c323bea2fbc58f0db629741cd8915113a18642fb4a5d807e0104173866714ba3ac474a859d1c311f0e039807110ce085c2bd820d1c111bee31986db0bb61abc2df83ed090e1f0c3f988350df629761c088f691df00ec020847c8daf23bc36b49138a66148a477c03d00821a3427947f790261fda3fec62d0b611c9e40c872700c91f263e480648daf1a0c80789130bd618143fe867114ba1b5c4778bab18752fae0ba8084977f0b2c1304bab980e2d5436847d78fae1d4e40e875296ab05fc5d548ef8c0a185c307804d00a612ac47786cb16aa2fac5df4815904a20543404beb984a305c2418b1a977f1a3402780530d0614a449b8c3109f2305a5aac04f16a923be307804d0c0a014c255804f0dca1b8c4778b55177e0cbc5f54bbf80a22efa477c8ef11d223fc788c55b1e212e2e24184f9126d1ff648985eb201e199c3fe8b8b200a406a80ec36706d221da80dc6830da21a3480047298e520192802cc3117ae1a3434186110c0a013c026805100a62d5458d8bbf05ca305c29482b909f222d23a4c81f0e912e2e489866702062f5c1de8b8aa00701940528aa98e621c923fec6670d961ff40818beb15522f5a3fec6cb0cce17ac5f58bd70ffa02140c08aa9877e2e2a3fec605009a184402882e5009e2fac5eb8b5516362efc19782b911551bf6085814a8daf244c2ed85eb0b92297480786e30dae1a0c30886050ffa19c455486d120061bf480d86830da21b9437184c72009406e29d8084a02b05dc0a9500b881a12c237ec58f009a01444be897505ca18b435088bb11f2093c37e85b295532aa4801c6e30dce3ff45568ff586ea2a42624c919071a23e25d1c33510621e2e40d878a9553244c36586050ffa19c42ed85eb14ba403c8058aa900d605ec5d18c4904c600bc801859b0d1a13047fa5003974631245fe82db2005402e30287fd0ce2131c07c806912261b2c2ed85eb201e400e5fe86e30c2218143738ba3074e0b94131802f0816311437286e30d1a1a0c0fc85290ae93fd61f584f095531b8c3088605010a3d04026897d05ca2aa23edc8190fb51cee40e873a98931b8c30886050dce0b9417183a703f631125d1c6e30dce3fd23fec9130bb617ac2e48a5d201e1a0c3338ba30da2402c6248079068205d43fe4ff5874a2ff23fec6e71ffa0be43fe8ff49ffb0dec1c08a7a8ffb2ff416787fc9feb1b9c555835f14e91ff62c786d70d1a1a0c30786050dce3ff480187fd1fe93ff6350862d1ffa14a237ecf8b0df9400e350862d09563ff61f686fd1f1616c27fac6e715420d7c53547fd8d4218b437e883310261ff47e38a9d06c22852624c5eb0bb61a0c368900b0cce17242c786d70d1a183c3028ff505ee3ff40428f3906e60b3c02789750a5212ac31686a11892254a7fac5eb0bb6402c3738f2d15523fd45558a4114f60e148014ff58dc61b9c1d28ff495531b8c37383a512ea22ec47c83851551)) (q (ReplayFast.packedGroup 6 0xc048268f5a9fa710fc7e94337849e0cda874cfa30c2942a632190a8a1cf023c01850e5849e0b02871cf8b1f9d4386354824f1f9e3f667ec8332a1bf0c041ab50dd8e421be286dc2a506b143660ad8fab02360d5a7dfc1471f7d435e0a386ab1f7d43560bb8158a1a7110c2bb50d185060992867c19f074d433609f84eea197135427750c987c213b2863c301064543161c386dea18705cc0a950c1833e3bba85fc19f1e293c2637c8f090b1142f61808696a1770d6c85cc29f07551f263e484bea16f1f9c41a86f8a10704ec84150b58c2e1a6437550b38132036a858c2a3215f0a947d350ad827e13d2855c17f010919163578644a153101c2534efd888e3f8a3c2cefd0a7e17bc2f886eb0f0a1bd2853cef70a7e17c437a50a58d9a16fc29783ed09f919162ec8644a13b1f9c2a046458b7e17142fc86451f32427412f50a389ae13b2850c6450b7d427e110823aa13b08742d4509b878e102282ec55f20ce12d482e8828a133157c25a8ed69f8704fc1818fc309e5425e26a84ec818f0a8406382e6a12b37e46f88483198d424e26a8696a1230a1412f508f90521baa846c17b0685422e7c9853ea1130f5c3cd80648bcb08346ff8df109f2353a2d3c5e50b4d421e40a882e8d031f9c3405085812e034a841c11102a542060ba81528ff30a341a1448d888213443fc87ff1f263f843e68545091a072c281507f85ce0ba414e8262a0fb0a7c1aa507b812e036a819d0331ce941e63b083d6a0ef025c7e55075812e0352839c6ad0e0541c6353883310623f5c3e887fd09fa1724837c52f0da941b6223854ea0d711347f1506989a241662ac9058a0cf157c832c61b0dd53f163148fc49f6718a42238fb2902f12d440b505b8c36157482d8f6f0dd5418e07c80d8a0c31f043f2505f8c8e3eda82ec71d0b0d18ae3158fe6a0b713442ae9059887e14fa82acdb3037e361a815ccc7038e3292805c28704853fbe220853e9f8f10fc2a14fc587d23c6a7ddc61b0abe3e827b4c5250a4613840a94f4385360d2a79bc6ad1ddb191c3814eeb81ee0362254c6070951363e1e3840c977f1c4438a4b5586123f12477c03311dd24fe1448f369057013482a4825803a402a40fc6e51dd9169e2c985a6903b1a9c7e3471b8c6a1c6a40cc0531e85205e3178eea8b6716442d9414f829e40aa409c6e51b1d2046373893e8dfb011c37e47fd8b221ff22fbc6e30bed202e0288bbe90130a345aa4807806e3fba3f9c17506851fc60278f688fd71b6c3f8400184e600022d8c5910b6108c601b8230846700dc119422f806e08ba1ecc03907b10f5e01c83d687b700e41ed40a9806602a2055c0330155029601980a4814f00cc05340ad806602b20a6c0470299052e023814a8293011c0a4412b806a04aa05ec0450179030602280c0817f011405f40c5808a0312061c0450185094e024825284ab012412a425180920942097c035025d0f7601c83dc84af012412b412d806a04b2094c03502510fee02583fa87fb012c1fe43f980960fe21ffc04b07fd1be636d86f88027204400947a590221e923bdc8110ef51dc640887708e6b204439a47d5902220223a0c8110e811f2e40887ca8f6320443d847af9032201a3d1c8190f451de640c87788eaf20643ab474b90321d2a3cfc8190f5d1e3e3cf878e8ed71e7c3b547cd8fe61f523ddc7f30f751da63f987688f53204c7dd479b8f361ea23d9c79b0f991e863cd87b28f0f1fac405477d8fd61e1a3bac7eb0ef91dce3f587728e27207c3894761903e1e82396c81f0ec11c4640e87108e5720743ba4681902e1a02032c72d00c91c9639580648e471c9403247158e460192009c71500251c5e38b80128e271c4c00947e1905e20943f085448dbf1b6c415434b8dbe0d2a375c6d90dd5150e36e85428a8b1b742a2453f8dba14fa2a0c6dd0a81167e2c7859e8b43163c2d0504180a64102821c053208540f6026903ca02b013c80a4e2d8dc638b2416c6e310593f2e0268fca901f1654407502589824092810c62520411b5e37086d69f731b8c7dc4fb78dc63eda7b6c0511ed93d9613f8f649ecf01447b34f998b263e627b0c0531ec13eae0278faaa0af18cc7c241178dca045a7adc6e71eb53d260298f489ea309fc7a84f55850a3d5212fc05104bd0986028826084c70144131426780a2099a206c0530819102e029840a8813014c204440f80a6103a208c05308211c1637187048e071b8c38147078dc61c1a132c05104c908f601f823c8aa71b942a945518dca15421aec6e706b9155e37285568a9f1b942a745558dca15527f1c6e51fc51bbe37086ee8453166411443cf8b2e0f3a06bc04d01ad036e02680da8b8f16542e34155809e05520abc04f02ad056e027815a82b3013c0ac40d9809a0362069c04d01a5035602680d4816700ec0594153809e054a2d4c5930b5117162ca85c48b8716542e145c18b2a17022dfc5950b7d08ee01f823a848700fc121423f807e08fa120c03f04810fae02083ea86ab1b9c1aa43578dce0d5a1acc6e706b10d6e373835a8b57164c2d55045809a411281bc6d9206d350e01f8d428f7f18843df4fc98dca3f22406c05110193d360208f4c98bf0abc1558c5e8e231c44009505581a60264829c09b0c29049e03281270e921c92828c40d0b2e0f3434b504f8d2e048c824504d8c1a0a9415186972097) (ReplayFast.packedGroup 6 0x104c020917700a602141438db7050236fc10d828d1ba60f1c8af8de107d613ac2cd9172818f03cc89e405780ae314c02c915f22b6378202cc4131bce3d2c211841f1bbe376c07f846f22ea133202bc05900ae36dc01f82ed22ee104c063802b003e0bcc1458085020e32e407c8ddf083a45f46ed4107803e104c01f917705160214084802d014602d408385071bba10546ed85a322ca0faa283c4db08262dd45bb83d50a0d047e08f86968a0f0a2c015802d081a16dc2ec8697060a08fa179c4131bce3d2c211841f1bbe376c1ea91752135031e02c80571b6e0bb48af8de108260bcc6f38f4b0846107c6ef8ddb018e09fc2838cb9092e426c7b0850f101d141e6df8de7083e376c7a580591a1a45dc030805f082602241ea82b921361204060873f02ae1d2c6a083d3821604a2063cf4b1bce107c6ed83c70846377c029803f22ee104c5ba8b77010a0f4c1f585a507aa363c84d8643091e185410f86af00621704063825e87ab457c8aa8de087a703e465c8d0d22be378420984c322ca426c08585111a810bce02b8db70516457c6f08b7516ee0f4c6ee84151bb6139c2d186bf0d2e0884179823e87a7457c6f086bf00ae36dc8af8de108262dd45bb83d50e6e376c1e985070ede1a5a283c0530d2a141c2ec905087a7015c6db828b22ee00fc79c841d1bbe03e465c83d304791dbe02b8db705e70c6c17947378516457c6f08b7516ee139c2d18697044208f21eac0571b6e0a2c8af8de116ea2ddc1ea8ddb09ce168c34b8711844208fa1eac0571b6e0a2c8bb803f1e7210746ef80f9197208ec1e9c08900ae36dc8af8de100be018c2098b7516ee00bc10c821d044236fc34b82b90a0e378c20684610b5a029c8bc825285e70ee46e9405980ae36dc01f915f1bc245dc2098b7516ee13ac2748ddb083e105420e8de71bba377c1458f39027e01642db869704420ee449f8dd280af1c446ed82f3055a015c1e98d0d07aa0a146df821b0522374c02f8de308c202b4399876f0622201a388c3d31a1a457c2758de087ab00f48af8de122ee3ce46ee841509d6376a1e9c2f300ae0ab48bb83d30e220f546ee84151bb63bcc027804d1a8232e4085808923051c46030805f0016003c8c043d580ae0bcc8bb8053055a0f4c7798ddb22be378403083d50e9a46221eac05f00c61cd43b880ad07aa08c21e9c06100c60a141488dbf1ba6086c18a812f0e9e08ba179c2ad22be3784030805f00c6104c6f38f4b083e376c1e384eb1a1a0bcc39980a5015a0024005845702520fac3a6859b0ee208c2179d15f1bc2107c6ed84eb1a1a45dc030874b025204240858d41015314440ab4057855a015c6f38f4b0846107c6ef8ddb01f232e404483c722be378420984eb2306461c686810b0b3635041f585110986426a02bd18b1bb610746ef80f919720224156805f230a01ec8c58ddb083a377c07c8cb900ae003c20a8ddd055a457c6f08063082608c41ea80590b5a16e40548dbe80b3131c02c4057811210546ee82ad22be378402f80630826029439987370e5e1dbc3be873b00ae08c410c821b1b7e16e413082b322ba120402cc533081d015e20a8ddd00be016402b806307a61c4410c821b1b7e16e413082b305e5462e156918b0012022465c80f91bbe457c6f0806100be13ac6868de30252117c3a687350159462e156915f1bc2018402f84eb1a1a0294399874b231304bc18a86cb1ba5461e02f80632306003c11891858ede1ccc0525183a2be3784030805f09d634348c0c0a522ff442c094517d8b4608f28b5d16b07d545ee08681288153017c03182b90112094c05491798e621dda8bbc53b1bc2457e2108ddf084a457c6f35175892a37928b9cd0d062a45a28b8c6fd22df1d548b6c749025145ae2eb840aa2d301840318233025e1d3e3b9874ea2a702248a951678e621cf28b2cd0d00c2017c22b846f18a60224094910b014d458e09591170295458603c84cca2bf198c6f4515d811203028a9c0bf22a61cf28adc6c51bd14566087818d02961d5c3b151578826120420b84211bba37841e3840922ab14246f251538e62029a8a8c08f01e603528a7c44d0ad2155a791d04b225a148c0a88f22a29b0a1c11f514b827e45261918327051208f28a3c55b21b945160f4914382023cc289fc1c502be44d4087873f0eae052a779c0411de51b8637389cf0dce1b8489f914194be0d844ed513f8dce1b841b5835f13f944f604780b2a2770e9406883a6a2430d8c890513986de27d289bc10f029144d604680bea2670b6c1d5513198162ecc2d78c2ca25f1c943c385d4a25b412c293512b8d423e7c7c587fca2531a2434a8526a24f048c0184d8f884e363a892c21b045d448e16780f705f13e8634c8fa0a2430d8450d49cf86de0d8c1b689cea1730d6c85c8356a23f098c172511d82e6056288dc0f501b1446609591178e921d5288ac6351ef9444e0e58cb8a2230a7c7ad510f84ee3d8a886c39d053e3e6c344835ca2171cd43a647dd9ec61f723ebc7d70a6144260c2835a8fbb1f7429851078d461be2882c38721f9440e08c8154a20319f42f8853ea1ff0cec17e8334a1fb20d441490fb9f5a1be42f686770dd543e60a38334a1ef083478350f587461c12879c6430d6e101c2df459f845a1a742cf50f1872e1faa877c5f5069543b607380aca1770c0485d90dea1d7))) (q (q (ReplayFast.packedGroup 6 0xcc077815f037e011c38a87230ebe1cc40c5836123fd49ee0e79238a3bf07dc8ef52798852125c20452778946079c8a8475188ba1d44938522f887245b2360c6c10d2d3c6678c8148a2db060491747d98a6245b43ec527583ce085a939c46f099949c6075845d014d49be0eb8152a4db03ac22f926b8116029a914c6b50ada48a2934c2910109499e26b8554a4cb060407a8216a3eb060410b47938f261d6a8b7c15d22de47d2931c283068549860ee8216a4bf022406f80bea4bb06f410b525b8bc64966310866ca4af1aec7a5525583063d02716c70d1c59494e2158408a4a3135c2a8524f90de21b4042524d802e007c042524b802a0074042510383da440a924c461014d491e21a810309990f261e483eaa48b1ac4357840ca487012c1e29088a4830c6c11f523f8c86170204ac16522f5024e04980950c29440e2869102a47b168c1f5523b857e02f291cc483017d48de0e582b9017948d60e591348e5300d43945233878a16bc1fd523183de4212881c177220548be01d80fb010948b6249849b0c2948ae3b28735014d48a63238706a0bf15b482f52278ad2153a912c49f094a1852169c2c905a61852911c4f9029511ae07f846b012a02ca910c10d062a04aa820c42d0b724102887c03702c6011c212910ea43f009c069521d84d6086c119521b85220a242d45219894641d290bc4d50a6613c290ac4cd0c4a11f2909c0990592035a795c1051e55484604680bca41f0eec1de8bc0a41b025c7c3513f81c244fa905c04f02323e1c0c88152a3ef47dc5c88317165148260708b0ea40f0c4c0b3812aa3eb042c0a44bdb87762f6a4afd1f512be2e7a902c3172249480e0799201811e034a8ffc0e723fb022c052514d8b2616648a651fb81e2038c58751f983ce0baa8fbc31306222c8a8fac27704e22e328f8d1f10e4547ce07380ef15e147c63a4812ea3df0c7c8e751ed811e035a8f5d1eb179e09b45dd51eb84f609c45d24fcf88563f3a8e7c5930b32473a8f4c59d16f1479e0af814aa3cb012c0238b44a3c71a1434885950b2e14a429384950815309e8f185850b06309a8f1cc1b0b0230628f0c5930b320a2c11f51df893245428eec4d10a813d363158f4ca3b71e1c3924fcf8b2a165c284840c98631aa41be8fcf049e30c28eccc2f184616145c451d7885e0faa8aac03d22a947565cf8b35062a2f9a3cdc0650f360f728e9cb910b3a2f6a8e8c0ff0999473e144823e9853303c61484f9169947361488342a2ab044c0488f86a0df06740cc80308a33011c6528b1b1632012c0248ced199e14642dc85bd0d9a1b3c28891548a43089418545198092333c0258ced16362c6429082630056089428c91cd02ad02a60bb80a88a43012c676808300fe148467b8511081a00b40ab45218092333c141828520dd146628c85210d2d4736040807f1e79472e1418262a39316e42de86cca38f0c1c1518354a123171c84885bea38b16ac1458f1aa38703f40828478a3831af434b51bf8c4a46f626580fb08f546ee07a9084a373198432a8614a36f013c0268206a36746cc1ad51b587c211d27c7c6951f1d46ce30982a3054a207a8d8c4d10a8946be0a38d80a35b0a2412151939c1a382c8d58281232546ae31c85db0cd546a63a087648ceb1a8c2688674a34b13448d246758ab61e12339c6750bf219ca40ec5911039469e0b98154a34b156c7b7c6eb1ede3fba8d1c3b11cad46860a38d4aa33f05d40ac4f8f8aae114c7c7519d880e1adc291519b8a923bba8ccc43d090d465e77b8fcc8e171c2c7f35195850e0be28c9c10505f146461458242a31f1a1c26c86cd08660faa8c6c3f720ae20cc3e08486866b1e2c0a08334a3170fa43df5189843a097a857c6951b7e42bc1ad5187888e11441f54397872e3c1a8c2c1812307040c10b5181860a04cc191517d89ae43328bcc6870da545de0cf8f169dcf16bc773517587d213ca8b9c4dd1e2943ae37390eaa2d317ac0338084a2cb0ecc757411d823604748afc6bf0d2d456e0e59152a2af0afc128422f862a08ba8aac1750d8644f60ab8f4b823a046c34b47458f421d1279cc93f0e29376e0bb851102a911fe085812a88ef11fc2ff84769b7f0c1c151835a87ab10541e2812907aa0f5a65cc5af04a524fe3a9872b029209440de82b301a522fe0738033008e042c394475d82fe03d4779464f8cb2193c30a44af8f421d72254c4a9095d22be02580471ae922a63208706900f0e141bb837d14f91df645f88af071a22a23b7c5851dc11d461eb879b0e71003e0a4800f04a11cde1ea81288b970a3c36745b79db63b842bf8ee48b4b135c0ca85508a1f10b420745078d0e13ba1eac79b0ea10bce0b4917a820f181c2fc847c80c73b6c2c18ee480c3046480a405989ce1a5a02bc05f00c245dc8af8de100ae372402c810501ee03f46ef8cb918a6105c20e80891bba376c8ab84eb1a1a378c1ea845f014e1ccc397874b0e7604a405f8109021606f40aa8d4080b3015c6e480591bb6107c20e8de70cce377a02cc0571b9245dc02080591bbe105c2118ddd1bce0a3c79c405980ae37243338f4b020e115c02b8dc9082601048bb8053010a0a1c6db82811b7e086c1468dd300b2314c6f3915f1bc2018402f806309d6343418a9169025e172c3a3874d0e561cd412980a70566021c0448cb9092e035a083c0571b92) (ReplayFast.packedGroup 6 0x47e60f491f8a70718f42555199896a46622ebc6390bad48762ad855f140943a631e90e88e2f00dc38b921c827b13b427783e5027943be8778544a7030fac279537f887e3bea9bec52f09d94dee21884f29fdf3fbc9b6413d827a02129b8c64b26e14de67b08528a6ef109439353759fb620dc3cb87e709a23df42f88544a6e718fc172537181a20b929b7c4b30ce14db63198f7ca6d318d49b4536b8bfe181c33653698c66292a2e1c6390b854d9e0c7815104014d96057844908f54d8e30882e682e305c40ab53618176337a9afc2ff06954c5e31e9316a6bb046c0ad535b8c0e0b923c1c5910c621e0a9acc04f009a07f2977cf4b02b51f4e97787d2a33b06542a9452d82ea055a030c1950d6e101c8ce80610a594d5e1428264a6ab184c17344e38c7e1b9431284e29e37188478d45b58c5a16d29a9c1b5037602440d3535181ea035208bc195022d4d3e0d281168aa711342a9470b8c461c2a2a9c5690aa5045e2b28116a69b085c71350e5852e0bbc872534b8c261552974c03f007a0c9a88ac17125d13be61c291149ab318b477c4cd19b9235640e28cd0a693034417053478c7a13043374fef9e4a3fba9a2c4cb1e814d0e31f8fb4a68310b429244df8a4e149426f840aa67f0a0417c5317a5424082270c5270a4a1a3434884e109be014c98b5295888e4a527dbc5631f6d175e2eb866ea67b15ac272c19525ad138e2238f151f92138c2729317a62e185298ac62509824c5299dc30120f94ce666e8d65038a378a23cc4c1088611e2732c5831cc94466085815d22314cde2029090a66b08240d9507d873a41f2999c041007e16aa998c39f26594cbe32483a10e0d2efe31f83aa87eb0fd45df532d8326437a995c60b0d2d4ca63588301209a4c9a545d2b70d2d2946545837d14a14c9e180835aa1f31aac87c5325853e4c8e1cd8358a6431a24369531f839633e23bdc05100a6171a128c2510ef61d6298ec08304c14c6e396818aa633363c2535119a232052261dc02d005e30ea98bc2a1053a00c2637c4dd0d2d31b6637845b18d91c5e3b98716a62b110c23d5313805a069a988c11f034d4c3e1b08a22a61b269c1b0898ca6170ef41d78de2a60f09749834c719d0a117463853098bfe19ba983c6b7101d4c1603f807905f14c0e07e80b2a6030a3417c4cd99bae33646b052ff873a11ce14f835888db11b423986149c9b1ac42934dd39c9a0ef46e952fd8bb24bee35785c0a5f30e6c88852f795220df452a440580a6101401852f5809e013410250159eb2405429652f383260d62246c62f07ee12342da52f18b56471411d52ef9fae16d2976c29f07360d72845cf8509a2422c417478d86660b047b5878ca5d738641588c78a36706948d952e9822205522f9c5f31ef94b9e972906f0aa2154c272845300614b9627184510a9d4b8e6df823ca5c310b420451698bd245a2791c56f1e452d5634a8b549df31b6c77c47d982d21f62921c41524851e4e0b08792a31f139c8c7504d8dce4132828c05320a11e8e21287a285d3072c174527b81ca49ea8ffc10f23fd48de0469236a2b7037c8ad48bf82be22fa8c6c633231905360b1814ca57310bc95c500d809e4032910c167244148e60729238a467107c919522382c6488a902c26b24094b7e0b28128a2a7037c8a9475d85221d7265cc271197108be13a822e8a2705dc28952cf89324b3a920c289248148f6219923ca44f1134913512584d6449290cc1f124312076317881ca2bb037c8ae52dd850e08f22d9c6a10b65053e358814e8dfb057437e47fd8d421ff22fbc6b50bed202e140880aa31309fc8c44519808a14628f6c0f323d922a635988a8a137109c84d50438852410a36bc5fd0dad3d9610e8f649ec3109c7b04f51807e3d4277cc5911df23e7a66cc1c519b14ade18292b6a5b73e347f5819706b53ee63568fb8a5b308541098084a5af111c2a94ff3851a3fca96ac3eb005202ca969c2870475144e2898156900b1d8440252d188521254207414d89f2043c0a652cf83ee418a966c04702c61c9a965cf1b047908c6138859d043608c2909c0f701ae484c82945bf8d5e16fa964c00d01814b1e15082dd20a54b1607c849903e241d2961c63d0cde4b062ff84aca57f192c25547a384fa0f5e0b78726800f00e43d18727000e0f5a95ec0f721094aee0e09210a573010407f846f010a008c1f5523f81f2035a795c0ff247d027e1478f2a813b027c04e8614a56f0c0c01852b581fe06ea959c02f04794ac608284cca55f1264956c0f909994aae31e84432553189430a44658c3610fc2ae8464a01b05cc80652a78d6a20b27dcc70d1f7142f637390bca54b19241d08704a547066c0cb8f86a54318942219025253f0b4c07b882a887b10f4232529d8d0e1b42291c5970b2a1a4434285231e3310a420542e9a46a043c78c42e185d21824170529b8c4e1bc294cc5530aaa13742be529781ea41d294ac4dd0ac6153a763d0f1072e1da441a4cf599ea3b442418ec6a52715540ee854ea52306343af8746a2df042c8b7528f82ba0f4a946c51d02a94a2e398926aa51318842d4528780fe01ec10b523f88de02ca3c9c33d0f260522090c409247e103208fc121023d4a1622f928381124a0a782c6291e094a0e06f80a6a503086c128527f803e005c0be8435010949f62158084a473023491c51ff8116)) (q (ReplayFast.packedGroup 6 0x2ef436485291f82255c4a283f7234a2ebc607896511fe15f478b81f305d52ef65de8c46a3d30a242cc8593047930562ca85992395019e8fc88bd0c0617ec3648067086a19aa033c18323d222f430185fb0b2a16642cb86c90cd619b47f3828d020a098c926924b00ce00c43d08979177b2ef42d78c14a3d322f48f48c46a3f31a4427648ff91fe25e412788c0a3d31a4436484ec9743311c602859d174147668f48b86a28b1834349944b06b52fee3068693286d264e0f9835a917b22f436386cb0b2a166414882630c0618345fd82e305d603dc4c98f310cce47624c9c6030c1a0b8c333899323b12fee45e86c70b2a166414882630c0618345fd866705ca45140fd8c42a28b22f430686030b2a1664148826317f6199c17280f90bd21b1c365914523c6310c24c857ca28b05d492690809f0707947984bfb8d8e1b2c8ec9451228a310a4c9d1f9188522f6a2c86cb0522515c1a18bfb117a515451f837f132522f65fd9459117a516c40348bd8c1a1a4c2cc8597117a28fc460837514863e0c1ae4bfb8d8e2feca2cc6cb052218341d294590755516e30682910d965166a2b93ed0685515e348817b09dd5156363860d1eb6201c5fd54538d26164c2cc914aa8a3180c2fd866f0d8e19c2a27c1030ce151365708b6d055a2da2a25c8a711464a8aa24c28504c1511e140880ca88b273c7fb544384ea09e45c7544188de0faaa1fc69109e550f66068583181150ee2ca85970a221032897cb8d0b3a2eb2107c20f225d50e623d80fd1fe550de951835aa3d347a45b45435835e06a482454338ab22b4a55ac55b0abe2ad2a12c5990b2e5092a18c0f3010950be2fd86f0a85b2e845e982ad15f550ae0f08216a8530a1440654278d0a1a44349868b03c2076c8275425a0de3f22907d20f16e20ee45b654238b26166496e4be997d20eec5c4542197361674600541f8d22507621884eea5bf002496f520d82324832a0dc6010c1219b2875d2e921d5506608093009ff310d47fc54179c4239d41568c8a8b6b3f347c585b4a82b381476f85851dad38767348e1d055a3202960c5f92581504e2c185811da5504629986cca81f205c37d881ca81b17a42f58084a8173b5467c84831d91502676d8ecf090634029bac44d26e9501e25a93878ab619e49c35065a726501a33ccf930e32416433c9064a04708348114fc18c7a014c02684431f81501e80c8918a80b14cc2ba46418c821acc3bd5403838a37b42418df4a80318f42ff84910cd54ffe2158435094d4b262ed85bea4fb10ac0548511005a102280ac28304bd0b0e14b82c295531a941c08aa89ef71a2480a4f7788c611643d4417d82fa044428681568f43014c93e471f8c6e0bfc1ba86ab049e3dd4400871f0f1e3dec7bb406189ba0182032c0650e4e1e8439f92c907f541962ae9064a7fb070466f454f89ae153a9bac647096117ce268937521de0d2c41785f2a65710a42064f758d4e3dd2545c6e50c16114c54545578dca4cac2ab52e18d0e152438145c786ee39622e0c5c70b820f2c97053fba312097c1418320a7f30a2c11e53f7860e0a8c1ae4f7d87c613ca2f8c5430a8217c433e8f7c9eeb18bc7ba4c5b845a316a3c2c4d10d461e129fac4410a854fce0488030a16f42dc2a14fa18c2e3e829f8cdbf229531be3728c6ea7df00fc01e8324a7db064c993538b88864e2a375c6170abe12d437553eb9bc6381437f8e00a56319ac958866c9047208c2c553e99cbe167470953e781ee0b3499f529783b24a5a411c82321694f961c086f8a7c70d8c54c50a79f5e429a9f0c18521754f7e20084a6a697067c9a59326a7bb3ef498a902101fa14aa9edcea9039233e29ecc3810fd54f5e31a83851f591f4e3f390fc8a071f4c2814eed8ae63bb2848c403212125de4bb8746a7ab18949a153d38c4a281a9e8d3051fc94f0622093c0a79f178c33953cd8c761ab42d351dba3b6174a784c20d070e3c229e5c42b0819153e22685670a9d4df635886d2a6234df42c34fdf8ab23dfc87e86f90fce19f482c45a78c42178c92d90390b4e19ac7ef86ce8dd71a6437588230b15451e04e9310a11f442c94745ed8e423e248a38fad0fce19dc2f6908ea79304ec27a53c787ca13d29e2c4831af949a621b9268a78734040e28d86a78318cc84553bf8ad63ee24fdd39313f51bb6311870f0dd94ef62b98f36a777065478a53b9832a3c5a9dbc55b21694ed6113830aa7670604042842b086a12a2555c4d50a66149a4fdcaab06de27ea9d8c5711f713c961c085590a863c943f553af894e12ac0688578a75b188c3128a94858b0a0411182c504bd4eae3568706801f1d5c3bc800ea753022405e53a782b2054c3588f4aa74b10c4020804d01ee3fca9d1c3b71cf94e86221939f898211d2340c6dd20d21344340539d80261d940c55323853e064c991539b827e0c9a9ccc13f218d3ef6260863d1f794e5e0858728a72b10fc3d453938c461bc29a1c6e7268549ee046927aa46f038c91b45d78c42175a9c8c6a326d916d635085b488f3189423c459f8c32167a3aec04d0eb9490611092409e73012479c538f8c4a19b2525ca4d14a60fdc525538d886a13329c5c4c1094d4e261118266a6670b2c99f46278c4e4cca794c0d11e5110f625a843c8f6f161c3db843ca70f1fbc2c351638216458a9c2c3c707d543be3ca8f9321dd) (ReplayFast.packedGroup 6 0x16641eb8009011202345ac8b8b15be06a42778adb0d9604b49fc91f687af02d41f683d70b26165c21983eb08ae1a14060873d0e62029c5ac81030cc62f067989007042d2e962758af296b3180c305879f89562bc430686930b2616640d5942f035e4fe41ad8327165e274c5cc43d78b26165c21983eb056650a41eb8bb105722f1c147860b0bf611ec07d82f887af0acca148b8b0cce0f5c0198ae505722b9a1ebc79f02060acca148045174a283c5d3827907ae47d45d94a0f82063cc23cfc103008a0ae4333879f1e622f023cfc26f07ae47d45e443d788320f5a1ffc5930b2e2df42178b8b07d62b8422b80330112037c05391530e661cbc0de873b01820acc1ff942916d60ae43338b6c87ff1d2c3cf8045170e106c5078b7f09d62c849478b3b07fe2dc40b3827d0e4d0ffe60a8b8708360fb480083ff09ee467a507c41b008a1a4429787a309de2dc48f78b6904ee4b348418b3a86cb283c1b28b80941f0d94089860b07da180c05a84b30956283c5ed4b1f84c6257a52dc0b517b5283e30686930b2616640d5942f035e0d6c59891490b26166412089d317350d9630583ed0c0602d425984ab0226183434985930b320d945078bdb035650bc0d7835b163e452c1208b5913a70c5c52d8a6906d2274a601c6910b26165ca0e83ea97b7182c2c985fb0b2e11ec1f5806f283e2bb609a9434941f2d5c50784b30c16164c2fd859708f60fac218857f16fd283e3058603016a12cc25580410bf616642cb8b4316761bc4507894127e641bc0c789af03a22e0c5ba8bed1711283e3058603016a12cc25585990b2e2e24576906f0ab6283a576c60b0c0602d4255859500a22bb449e86c52001283e49c92a327c50d9630583ed0c0602d425984ab0d2206142aa83650ab6283c306869306b60da454c43658c1606141f68603016a12cc25586930b261664a178a1517b6452c1b28a6897db1bfc2bd4bdb8c1a1a4ca17835b15392eb62868576972b1c142ba4b8b8b26165c217944096f330742418c0e9687013c08c93f296571a442774aed96fa2dfc05a86030c16013c0298aed167612ac5c58b7a9617459c0524113822647e2576c6850d22013c0298528822714cc0894125a43a282a089c1251656044c88a8b43007a2c2ca128fc9035a06a45768b79172a51ec4224b5b92ba156c4ba4b0b8226300c2bc94710226300c71685788227300c08981e303f22de41d88bec82272d0c0898bdb16b5044e6018125165600f40899145032207cc7c38b0b17da0144a2c8bad28be300619888aa97b7300c0928b2b007a1834349818517b606bc0f381e906b62fb41a3813520ca41225edcbdb16f12ffe02690e697b730042c08bff180a1b245ed547b824a2cac0df81c516b64514585539f82223e1a995c60b0bf64e7a8a2c04d22892f0e2ca859726552e5615882af1786508c5ca53f38b32165c01d93f2901b0a04166880ca8f302240524125824a50fa918c2cf246151de3a48094a8eb117c0565465821a5192a39c317025551c637f8c04a8df077c10b546d81d61c8aa35c10128d305cca1541278216049aa31c1a90222518aa33c60b0bf611d4063546582ca04aaa31c04f209144961589124a8c306447c34a37870228daa2fc5950b320acc15f82671759517634e869b1451516e07080ed160d50d601e9434a87350e40df81c115fd5166301860d28af013402882eaa8ab14cc36949a986fe0dd44d454518b2a16641408262a89713ac36954399676072c5805145807a16642cb8097022600c2530c5930b324b7419040678bf6019c53088db0de225f41b88367228a247a530c067287223644ee836117f62982a1cc36b06be228c5fd89fea86f2cfc5a885af1689019e03386931de930b6040808306852f1634c905a917b2e0c5998af7117e2d32033c8bd00ce164c2cb8bc51e1e0faa5e2c08101062e7ea298342917b019c45e8691173e25f46168bc50102020c8668342a263512c6045001a0022dea5e2c5930b2e019c1f588bd173e25f461680410c061a442fd84ef02f640fc5e2866f09960214518833f06d629da5e2c669178930b602085930b2e10c41f586030c1617ec61694390cdd2e7e45e86030bf62e7c89886c90cd544c62c9859700ce2e7c21883eb286e010445e8c2d8c0617ec2658ff30d9219b25cfc8bd207e50dc45e80670c06164c2fd85950b2e2e7c2138f6107d613043378bc5851a182c34885fb08f613bc07e8f56973f2e7c5e24bcf883610646164bc58b2a0dbc5174b9fa86e47a40338c15117a1a442c9859722622f1420c9451289619a421783eb09de115c23784cb1eae0cfca2a900102da012c4af94590b5e2be45cf8bcf01d2515aa2ccb8d174a2b940769457855a23baa2ac60d0d2606a41ad9444a8a3305445e80670c0617ec259866f051a514404083430d224332a28c04110121614800544b984216bc5d8500196d616bc5c34bc5a3d22e5c03388bd0c06164c2fd85972002020c146833f07d619bc5e2846f15de0ab41b689dca00322f4a1b806700821a442c98597289651441f5945509964002a2ac6030bf619bc60488090b0a2deaa28c06707ca2ad4606544ba89602048be8342a897182c34885930bf6165c1f58f1709de45547ab84cb08f550de0338c15117a1a1430186910c1a164c2ca859700de013c026805312e225e41f586170d32)))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c2998d8f042e4a4c4658ac10371296e24b8f6085c7075c171468b80621a4434981df03b2048a171c5fb09d6300c305847b01f6060430185950a66296c17141d789d6300c0c086030c1617ec2ca81d70d1611ec29980fb14b7363c2559275094d075e36584eb180610c40818f4d0302075c2fd84c122d2013c026805115fe2c24582832f11d11d76089903f14b61d7458c4a5b8d0a1b4243bc433025b182c34885930bf6165c1f5812d09dd075e0eb8a5b163210bc08184810b26165c1f5869109de05e42ca8f610082013443b8c4294b7075c0818181042e075c020859509023d842178f4d09d6040c52d86cb030206f4a06804f009a014457f8afd16122eb45824a5b8302040c34286030c161a442fd866d042e4a4c4658a139fe61b3a465c595009a01445868b1716262c142d78b5a83af1204020860b0d221a4c2fd85990b2e075c2758c0308f62c640269151011e077c0ec912685c717ec2758c030c1611ec34286cf1632060407d843100823d04301860d274a45448f681e505c51a2e2fd84eb1806182c23d80fb03020104345940d009a2c520ebcb1901ea1a440eb817909dd075e10b81e7188504b60d7847a8183044c06081d7025921de34286030d22085c56081e303d23c542948b9483af044c05a81d714ce1a44277859509023d845bc80410c16164c2fd859708620fac23d81ab0d221a4c240860b0aaa296c09185fb030218342c985990b2e4d94018914b06b641942cc806d0b2608fc1a191f706c221da345c6910bf6164c2cb843107d6182c23d81ab0aaa03ec0c094051426085a0ebc11311961a4427781d7020606045c586850c061a2c10b81bd0372076c0ee8193169a2ccc3838bf520ca45bc1c68066975b0cbc8b74ac382ba458a345c69109de060405a80410d0a1a4c345904f15830d9410b41d7885e040c0c08b8b1582075c10b4ac18b26165c1f584570902010430586910aaa296c57b92830e5e1cec3af80df0112120452d80b5009e412408481811f72019c10b81bd284e4ea45b18bf5071e062a52dc1e31759232e0898b8b016a0104a31811309d616542408f6114b630a434886850a5202d42c9859915da04fc036894d047e232c445822d1739296e27585951ec21a4434285290c1606a42aa85750aee284e0f48e2c825b16542408f6116f6120c5be8b830b26165c21783eb08ae2e2c57092830e661d2c348812d164213bc0d9928f22062cea096c7db171601042758b7f083204b459d84f902c614c2096c135027602d4027920b209103060898595018204b45bd8f611426292624a8b82942716547b080b50c06182c5be84ad1f9e2dfc1ffc57f170104b608985930b2e04b42178b8b07d6115c1ff8aef22a606f40818a13168a05cc10b4a13a5061ccc3a5915b251e2d740d48b2c87ff10bc5c58103016a01041ff89d380a61a1434886930d16412409a84ef2876413a1ffc053180a0d960c79460825b02d408986030c161a442ca812d02260d9405a860b0c0612ac2c9860d0d2616645338bdb165a4fe40d5942f172e3ccc1ad89d286cb02d45338365016a180c30586910c1a1a4c2c9859507fe12ac6098b2d14b6300c22b81ab285e15545ae835b1582292456189fb06d2284a560cac114220da454d4a49806a108c07280450b9a12fc3e487c502ba05a439d8b45181644d40de8bad181d0ffe301860b0d2216547b084ad1f9e13ba1b2c0b50c06182c3488595181204b67b084ad1f9e299c27740c1816a044c1b283ff025a03045248a67835e2f6a524c12d0182308420d860b07da180c05a84ab0c1a16545338bf115d251448988bb105d60afc5244ae98c0617ec3374a67965e182c30180b509561a4c2ca859915d2202c8988c1917ba508c5cc8325062a299a60cc595127a0104a0f880895d3308402280b5178e47ec13d900d15d230640b483d70e522d1c08481e121012ba60bf860b0b2617ec2cb843115d14036610827b0c16164c2fd85970f3e10c40c08ae987d611ec1eb80fb28562d1a3cfc6850da5030634885930b2e10bc08183eb08ae03048a981bd0f3e47d4277479f8182164c2cb842f07d6115c8a981bd02061d0e0bc821681832e2c0228af908361e7c57380e304f603043a1817303ae460a3a1cb8b15ba06a456d83d782ba4e5a060c0e3085e2e2c0208adf01822b740e592350e7e1d2c3ab83d681832b7c046827b01c6106c0818045016a013c8068173209204240888adb0e52059c5748f4105122b9457182b90436030465c87750e851e7e5c58af9085e02d4020879f15be02345ac906f00b602fc39f874b0eae0f5c56e804f209220240888ae902ce2b6a837cb8b0206010483782b3288e2b942d782bf15d651a456f8b59016a1a1434886930d16165457b81e910ca3f940bc904e8f3f2e2c3cf81dd15ed41be5c580b500822b7c5ac808d018a1cfc3a5875707ae2b740279049021204440948ada96b3040c0e781cb15d651a456e479f82063012096c3ed025a037c071879f1716199c573412d8b26165c21983eb08ae0fb409687330e7e4a0c3cf81031716199c5738b590182030c04681bd15be3016348821703522e960c084ee96b30acc15c942915c91e7e05a8b58825b164c2cb843307d6115c1f680b50c06182c09681bd22a61e7c5c5866315f50f5e947810f15b6488c5d2412d8e96164c1f680b50d22) (ReplayFast.packedGroup 6 0x13ac601860b025611ec3338457015603841eb92830e661d2c947866916a50f5e8f28af915de2b7420d83d704e21c1ea288ae48d1717ec08981d709d6300c305812b08f619a459b42118b062cba095c0fd0b32164c96e81131716075c21880410d1604ac9d28ff30c16180c02984ab00a2010c02780ab026e059408981d709d61a4c1938595287a08445cc8b0f168e0c5c0e2916311a60fdc46442118156160c20b8b9b16962ed413583d6825702ac34581650226075c27585990b264b7409591f7025e1d3410887070b062e6c5f08c3304ea3f3c606804b10ef105c7b147078156044c5c587068fb7106c7b14211842202aa383c3bb17b91a2e055811303ae13ac5c58b2f0b062cc2298c5930b3208f45c7452381ee48c21ffd28b0e450d9696f80a685c7013c9cf4273838248e20ebc0ab0226075c5c58c2683af075c2cb81130b2610cc1f580ab0c1617ec23d866704e62f242c08bca84e7075c08984330bf6164c2cb83eb0c1611ec34884ef026a04ec0208365022601040eb84330b26165c1f5869109de04ec86691e10bf6182c23d827305c602ac333879f08ae16548f183ff1b1e148c29883bf17bd14c63638c2e84e7199ca21827304da2e449a28b8c8a47148c15685811735148e8f288ef0832160460642e38d1602aa0ebc11300821a441718b8b09de04ec09a81d706cb165c2cc804f0062482c0a98157209203340fb852283af0b8c34890cd0b2616641b2824101561654089842f23c6363c29883ff23ca2e2c34581131716075c05580e10b26165c21783eb08ae16542cc92830e661c9c1348b1e86cb0b8c34884ef026a04ec0558113171610bc2ca91e31b1e14c434583650156039c0198595022610bc8f18d8f23ca164c2cb83eb08ae2e2c0208599009a03e40188085010e09a4383479f81da039c573470787fe1c8c39880a70d172bcc2c08af48a632f3c605842518250ffe0b6815f16910d96588858116250b8e61380aa83af00dc0198ae2826f03bc904412b806a00dc59140c183f6129a056c3bf17b902ae08981d7015602b4060812b026e17ec3788041009a2fec0bc80f50d0a180c10b8f83027e079c383806717ea273c7fe413d88be0abc505412b82561e7a09bcb2b025703d40c0812b042d04b65a8841b168904ae0c0804d008203d4218808504d213ac601860b0bf616540ef81e705c611ec52d91e50cd2303c5a68c3d16662bdc5e6841b01d20f5a060c0ad01560304089812b025a1a445d2412d825a2bf410b81bd026e01b4027805115fe2c14a29916f065e0d0c5844137825a085c0208ac1180601043488693037202bc7c3812303c62c52098c06b042d04b62c9859700fa1a2a095c0410bf6299c0d48fc9035e10bc3788aed13a6232a056c0ab03ae044c056812b0cc6299a095c12b03ad02b608984330b26165c1f580ab0082182c2fd80f5015a04b4098818108f60b8c10b4131822602ac0568876825b10cc275812c815b198c0eb40ab8226075c0608b01015a02ac095c6910d8a13ba056c5930b2e02ac21983eb009a010430585fb0b3213ac5bf80ad16fa11ec21080f3011e00c40848111026204dc59d8ef323c2058c1348291050a0a3c5b48b7116d62db401b832f043603c479c40ad8cc602ae0958669085e2e2c09e8b690d22513405580ad09dd02ae5c58ae116da03a409e944d170e165452d8b7b0836012c2c98597085e0fac22b80f916d209dc02084eb228a2dfc0558b5716e2022c0bd88ef014e3d040b1873316d6400459d87790436094c15992cf170504ae09584eb16fe0ffc5be416f86f627ea095cb8716fa108c590812b15c203ac574816f02ce05a45b893a516fd05be09e8b69101a2dac10d8049170e09dc01b80410e461d240b7917b16ad05be4068b6b01ee01342cc8597012e48340188b3b02123ce4198923116e904ae590812b02ce05a45b886c916fd04ae02685970b320104047803102122c845be8b87027a2da413b86910a6203c45b6880d16d6086c1b282b3059e1f6c49f812b0e8e1cac65c816f16f524fe590831716d11f6e5ba8b69101a2dac10d8109011e03cc5908b3b066224fc3a3947286cb01342cb85990082023c01880f30d221a4c8f680d30fb60d9409147db8c06182c2ca81f702a24c62298cb87027a2da413b8b7d084614c402685970b320104047803102121ca459045318d22012c0238b7b167605be213943b09dd04f65c3804d0c1617ec09e91e916e209f40b78b212846300c01a816708f603cc2988b7f08622df45b680f1170e108c02085950a6614ec6c7808516f609fc025900123b514c6342852f0da505be8f48685289504f602680410d22164c2cb842f01f20fac0b78289239e02140c1813c82df2e2c570816f28460abc5b6416f96e209f42ca8a5b16f6106c02585930b2e10bc1f5845717162b8405584eb1642508c0b38b6d01d223ba055c5930b2e10bc1f5845717162b84348859516fe13bc212816f228a2d5c78b808b01561ccc3ed853109ee2e0c6c7849916f615dc27c81f71675075e06081d7171102b62758b210b26165c1f5845715c2010458c874d0e6a1dc405680ab01d2002c5b6822f274a2dc258ccb21009a4a3c59d920d03651d761488f568d170fac30585fb23790b8e2cc8597009a023c34541d78226010430586910b2a1d74275843103023d340eb82e30206)) (q (ReplayFast.packedGroup 6 0x4ae9628af68213039c03380ad23e6199c57c80e115b22034572808f15de16bc095804d241a0422095c0ab0b26165401f89670b3a2b8a084c0e700ce2b7c056942300ce039c05680e115b220345728ae3015647cc3338af90b3a023c57785af0b2616540848aeb038626d40fb8af682130b3c9678af680cf019c09b80ab07a2519a033c067015a199c34286690d99019e070806702122c3405580ad0cce2c5c2cc859325ba2c0c2ce803b01ba165421a812b15fe514458285af12d23fcc584832f151904ae21a80ab01c2019c0848b0d078a02b43338b170b32164c96e8b030b3a00ec02f80dd009e05dc0428281160a16bc09587a707b504ae02f805d0f0e1742076c05b00be03b2084c0e100ce084424a8b14811f125c108406780ce02ac1e8804d22aa50fa033c04d0076023c7c380ad101a199c2cc859325ba015406e86850d261654095812f1f96035c15982cf1022075c108810923be082c9978b8d172e2e4c03385af02dd042608480ab0c161a442ca8b39167a2cfc5a2943704360f1465c89fb0aaa06243bb42118b2a165c78c420b83ae023c01d82e323be2ccc055859d009a00ec0478f870212016c02f80dd0166115c39b83dd0155075e05686670cd2311a097c12b009a00ec0478f87021202b433385990b264b742408499092e04ba0c4c0ab0072164c2ca821b0b3a1c4c0c48acc825f1a4c34286910aae02b4406805501ba02ac01c860d0b2616545db8b9d16c62d346078c3d043604bc1e2859d0b5e48cc4da8acd0f5a07d4389835d03122a9a097c1bd0386034c1678bf4825704ac0de81bf22a212645b1412b815a023c026803b1f0e203406e812b01ae120424c8497025e2eda076c0ed029504be34886930282048c08480ad00b6037409791e7029230a4197927f051a2f8a097c0ad0eb21ec460780ab2466199c61e412d878a0fe2095c0ad011e013401d8f870d221a4c0a08123059e04ac08480ad101a013402d80dd23ce052427b8bc3025a0cc41978bef17b2488c146817b1ff22fca096c10917522ebc1969223174e2ecc146927e825702b416782b3009a20342cc859325ba01743ad8775025604b41d88ba8825b16642c992dd0076017406e8331065e2e4c5ec821b051a199c0bd8253010a2fe421485af17dd04ae3ba83b117264a045d4411384a20522076c7590f620fe2056c79f28b6013401d808f1f0e02ac1e88691026a13ca055c113015604ac056879f171603b2056c0ab0226075c27580ad1806082c0b2812b08ae164c2cc8365025a09a410888cb07ae09cc399874b025e4a3c1868603047e1b144af8c1523a90f5e134827b04ee14c2108c1d702562b9c13d821086cb02b4105811303ae13ac601845701560d944658af71f9e2bba1b2c0ab0226075c27580ad06ca1d542fd8c030c1611ec10584570b2a0f5c345810b251e07143a691e70e6a13dc9418d8f15dd1a2e08981d708621a2c607943b16991a2e7e78b4522062d72096c0ab0226075c27580ad06ca300c1058165006a115c02583ed0e46106c10888cb04e61ccc3a5928f0c061b145b28c3d220604b2301cc4316a6440c5b342738156044c0eb84eb1806115c10585fb0c1611ec10888cb0256164c2cc928321da09cc36293f9285909ce5b28b17258a30f2108cafb0d8a2be2056c0ab041604ac08981d708622e2c108943b168650f4345804b012a1d341398583178e02b461142738226075c10580ab171608445a1868b012a1d341b2873d086250eca1e804b02ee013c0b280350082306c20b82731ec62c4c13494308423044c5c580ab0416059401a812b03ae180c3a6821118362f2c5a58047186630e47e7943d082e3d8c13d8279186e1b1c5f0421182262e2c301874d015604ac0eb8583178e2d1c60e8c23008e3f3ca1e80ad815a02ac1058165006a1b1c61082110fb5180e10580ab0c06160c9478b468c07082c9478b4a86cb044c0eb820b01561d2404a84eb1806115c1b2928f0c062e2c3458b43168e160c5a5468b81562d7c2c18b608c07075c56f8add22062bda1b2c7310e920d92108c12b0b2a1664134826323d503b609580ab01de03b45e3420b8226075c10584eb1f9e2cca105c11303ae13ac0558b31165a0844055812b0226075c2758b2704162cd436583bf1651082e08981d709d62e2c56d80330156012c0958b2701da300c22b827b08361a2c5948c150c062c9407c8afd25060ae4399872f0e4e1cec10593a88d1704ac08981d709d62c9c1df80aa8c07106c095811303ae13ac593827b17162b6c055804b01da300c22b82090082060c3018afd009a3fe41448b23055a23bc0d9815f241a2c72301c11303ae13ac218818300823d0459285af15b604ac5938c0308ae180c3068595016a4a0c15c82e50e6622dc3bc808519720a2410d8b2287af075c08985950d16296c1eb8b5c8d172c347e78b1487af165452d92c5181d04ae08981d70bf613ac601860b025611ec33380ab041201042ca83d7009a296c406942312be22fc962920d187a303c20d88bc87af1a2c1eb88be9197039c04a910b24d522fe08981d709d604ac99a80aa8d1717ec08981d709d6300c305812b08f619a462143d78d16044c0eb84310bf613ac601860b025611ec3338105015601047e7910307ae2b6458b8b0d15fe106c45f827d04e22c2492a8b0487af1a2c08981d70bf6) (ReplayFast.packedGroup 6 0x163c30d836911ba082c352839526fe242a01dc6392591006e1b78881007e010400d85ab0076010423c81890416221c788888c80371894440401580e601c401e804100ea01dc00d921706ca09cc313820b12962564787892709a20054171905886cb01043df88f084e7006c139836f00821efc4b5427380821efc44842518d5e176c366401b84e600f4020921704a213d4279852f099e135c476801511d61a8c01d80410c7e006c96488f31f9a20c441787d11f2613f482c83f711c611e4472401b91d600ec00d804100ee0fb420484fd08f21f3c4718f9320b10b8e3f3883527b1094600a86a5008200f490b86db05c620c441788350fa23e4c38e8365071a3c3c10584f509e614bc26783cb128e13fc0a3885d111a0d8412843cb899e0054352905912463efc267905910aa22041b083cb032624021e5c4cf0d2a416448092ed10a90e3601e80410ff6010401e921712a200547c99069125e1344352803d0076010427a84770a5e12cc7df858d10ce08247138185032624541c682ff21dd0d962c7803d00821a6485a855b09e6133c34a84d7102a4ba417e88cc85d71a6483342e3a7b20052139c273008200f490b88211dee3ebc00a803b11d6415c472847911c641a43ef88ec85bb383444b4273802a1a944108ef727c908be21f855d2115005e01f80410c4216aa00ac03d00821f7c00a8963002e24cc1178f0f12f508be00a803f1e0a25bc020803d242e2554268803b0ab61a6430b8f6f08f2250a00bc01512c6005411788d90ab223ec039803f00ea0d0c00b833b12f6189c4b78f731c2908be00a803d0082005c4bd86ef09ea1b241174017802a005c1b193231235096e1578e10802f0054020803d242e2554436801700e605540388217041a082c2bc91a111f5005600a83a11c590946991890a802b005412888670e12401442783611085094600a836f108508fe0e58d4a845f00f40208c1727dd0056356801504231c347cd420b808200f43ef41d79b1a444c6a04015808200f43ef8017002a06f40d3807300e24d320c4c6170c3a22420b7c08901be2c2c9d4410980a20134309860705d503ce0848625021222bc310816f031235ec0248d55021218847a88d5101e6313c22e888312520ab42ce8d5b0cb636120c4c0491aaa04243108f511aa203cc62788af0852198432c93851ab636146b782ad0b3a224a079c8af008a328c0c491ed092e35ec0799201021218040248d551b02160c6a581e503b2359c69b835927ce0d1c6ad887d0212011465180491aaa0aac1578d51189e3d4431480c6831301246aa81891e5e35440228ca3059a356c1558189008a328c0248d5505b604242fc889903ae4eac45241d78092012c2da4189809235540228ca3059a356c08488af0b72361431286211ea2031c6a88c4f055a224c2ce816f9ade04de21393848213011465180491aaa22bc5a78b4d021203dc07c813705ae0b740658615208219ba09bc0451946042407c80f700f601246aa88af04ca16ec2dc866e8213011465180491aaa22bc5a78b4d021204ac912822304be22bc0248d55026e16e45a780451946042409584a5092e0a043374137915e01246aa8109169e0114651812b169a4e24912412b81ae00a4013809901363d4c98e840a8213011465180491aaa22bc0218b4f169a0b5c16682db05ba4b1c9128d670c2a035421d9041079619bc2598429208610242de825b04ba22a40848841010a44b4202818126cd0426457812b11ce20f41c6840502122412095c0450086012c24486330f8220cc37a86a51072021429b912c8213068418492ec81db08bc3a79220811f073c908406789d21a5a02dceb709063ad202ac06701560f44348805b00aa2cec0d784f280ab016c033805f035e01545be80e502110156033805b00be06bc2cc859302564b745b481ad16ae043c349860d06b617ec378805501560f442ca866723b2023c580808d01da2dec1e2813728a22dac800821b13f60d9c38b413796ae50e42c985950b3226dc56a81fd10164002076c06714920842047c5990b264b7405583d1035e199c8ec8693035a18341ad85fb0de2165440680ed011e400409989fb14e20d9c56a412b80b6017c03381af16da038c084cb01026a03b601d85990b2e2ffa02dc0ab07a21a4427680ed00b603ac06f8b0f00ce2df40c080dd042e079c60e40ed81ba02ac1e8860b086a4854076805b01d2037c5838499179903b60768109025504be05583d10b3a44bc8e9832f167904ae33386850cd21b3a084c181051a2e7a076c05b01d2019c5b68669171102b605583d123f1016e02d8aef01560f4434884ed1f9e2bda02dc05b00bf02ac1e8943e80b72b7402f805d01ba02ac1e8860b00b613e457b8af3015a2b6407280e315e22b9c21a866728a22be457285af242a12049198f710ba5016e02d8af115ee039456c80ad80ce2b840bc80dd24e9016e0338ae101560f1456e805b00be02b456c80e315ce199c57c81a915be043c5ac814b0eb21ec41fe85af0e0d02b60338ae101560f1456e80dd228a2b7c08780ad01da120405583d10c161a442fd847d248e13b2056c17924b9019e02f80dd0156039c07080ad00ce47cc56c8667101a2be4572808f15de0f142d7810915ba04ac56f810f037e04bc1fe84af23cd04be0478aef01560f4430584f915ee2bcc24c84352429))) (q (q (ReplayFast.packedGroup 6 0x6c733845d1cb9006e230801a90ab319c632845b18c504c60988101020603d40ed884310aa0eac1d383511e3e0b947a885d71e5d21560ed88430262040408180f500d201ec03e870d0ce619c42ed860110aa3c7c79a83a30606447a42ac01510861c3433886250ce64f349fc802f06060fac69d83228263076c09888550e1a1ab479886ce90ab076c1d38f31218d04c600a81db02625034427c34103020c8c8638689074e1c34368413183b604c2425c24f1079210e31d8bbe908300545fd90bc907b3dd47c593909073163c34e82fd1029206e34886870d1a4bba408c015086a3f72406d02b03a207246a7471782c205221c9c04b0e2d0cde1c983368b4f169c8c4480b860243aa2f9c6a30be51fee34a8f7a8f5b0e044d445c181ea3e0a2b0c6070b8101862b0806088ff057423f44a581f21292096c4150259082e227820a80e710ac03947a781c24aea3cfc56726e91e1e06f93a88e9f18849e940f3808e03ca39bc1d923750e6631e92a080330e649b0400d8072490a003c01508720a3c603400388ba001c39980a70006003400c471781de21da37dd30d06c60dbc4c14603889a4e0a2eecd8319fa0714702458b89aa14cc2774371914e0da448f401d803a18f40268053003a12a4255844d05d715e402dc053009e1ac42998f80803f17e42ff84aa803b00744a2860310dd00761b8801f05d61c5c37d8857096a135c02d801d0b16177200ec86310ae01bc01183eb00d20074010806d08c208f4059884509e63164116813f1095016e00f83710df601bc01183eb05d6135c029804d0b16016a393c57d1df91c5e30182ea8df7007c26b906d0b171c9c2be43d5821605741ea42eb86e2007c034801d004601bc42c893b0e9e20cc41a87f70e3a0bac4a08f0f12420fac059893b004201b42c584d709e604fc11e8889119208b4780846108b631622c5c85900d601a42c58717042e1bea38bc93b004201b426b84f3027e08f4444845d18b623222c5c04d009e35e467781c50b151bee026804f1bd6338c0e28d6c85d71d3c417871905d6248426b90bf0eed0dc639b86fb0e2e23241b888888e9f43c447447178e2e1bec39b801f06da3ecc46347178df61cdc00f804d009e157c25a85dd1af233bc2be874f10961a6c82e852f0e2d1d3e035806900a61e1a37dc737003e0144027874f0abe1bec42c9099096a17746bc8e3f0afa21341978e850d921c5a37dc7370e9e157c37d806b00d2014c026804f0eee12d46bc8cef0f0f085ca014777920e0da4444474f803e1d3c7d989208e9f007c3018fb310ad1bee00f874f0f0e24843bb885700d601a437d478786021cdc2c9801f00a6013c2af878710b21e7c2be89371d92360435184f91e111e7e3588c6e8f0f1cdc2af801f0bba1dde2be84dd26951d3e00f8447033e4a6239bc737253621aa38bc053009e1c5a39bc7370c07007c0358069042e0834301857d09ba1c9a38bc4dd0e2d1cde94d89408df7177437d82170c051c9e029804f0a661c5e3588528803f15ec00f47139aea120c6bd47078392071c651468b80d601a410b401f80d601a400f82170d16216449c8941041a156c700468b8bba180c34586fb809a013c2c18cf1038a35ea345c8610ab621aa00fc06b00d2085c00f893910c20834301401f803e0074026804f0d1621641068cc31c0208fc2ac8d9712423c340d3468b809a013c2ee85590c06160c6788d7b038a189e78788568c07014c0268df71986120c6f745df8afe37da2eec053009a502a2e8ce611bde0efc74145cba0d2418440b45bd81560f4499545bb9f7a408414784c10c4a110c98a847501fa0f44055934305f1169e00a863f1e5e1abc2d38f508b6b05d40a981590a3e3d2a2d8c63309a211047f784fd0afe121a01fc625007638342ca86d71c1646ac01f82c51e9e46e22d5c5df1849035682280d901aa133404c863f2551155e00a926887ff00cc1ff4531837e052a1fcc7410f6202fc00683f887b70f1420a83da89ff0a0c0bd831d068512be01980df0e29129624b80d489131354358891288f316c437d8486880b005434386cd253a0a4485543dd9d2e33742418e9c87af1ac4a0843cb802a1a3c7f58fb4871b0e346f483b31bb10e361df93a286cb05d49d342e382e6046493742dd82c6052a105c2a1019e0282054c015010a3fcc2e5409f802a041404f8a1280ef18842f185a880eb00540278bea80e71444054802d081901c674e8c7508ba3a42020c015027e0c8c8c086951f8500fe31286390992177433540198072117420e9088802b00541b18018802b00fc00a887a807f0dbc00c40159756005201eccb7057e36ea00cc015007a00fc78f820b122a0d8444e40178392074469f40158416005446a836f10e9005602087bf002e00540398071003201d403b825f0686383417182dd11f6206c7fd42dd80ea1c3435690270b920dac03a80150032097c43c8c3105b90b8e00a836b10e109ce63582b11c25082e3778709002e228c1b0836b1c6e246a0c4c24f1ee9016e02d8ce48037117c72d4017802e006c1c28189052e18d4177820b1df220cc7b582c1272609147068973049e23da105c0170d4a23dc35086a5002a188c387919311e5062600b93931139006e00a8017272622e200bc01706de0db443a4017802a2eac45680171756006c44883691221006e00d8bab201e) (ReplayFast.packedGroup 6 0x5c2096c48324721d140964a719bae0ee46e74a679c5e09b47284a5b84e209f46de4a4981121d42032c0450906105c0324a2b8f4210e48504a29859a289e140825e943f436c01847fb86121fea50ccd2f1b1a07146544a139426073c0e181cd1925284e0eb81c1037e3262004c2b9001108fe6cb823f1985029684780a48e53059c3944a119422284c644845b18f9284e22e845f1d7d284675c8c8108c23b5a503c70303d21c124fccc8308ba3aea4f4ccd70906398a4ebcc8f09063482001c41d000509ce62f827285d334646478d0b1a0e344c0b082e893a715647e949c7807627ea4dbc3e1006120e69ec86a5107220ba465c70d119526a634d8fba8aaf05fc081855687971a4c1e5498b8ab24a0a37bd0e30ded0056026801487f7120c93d874507f525ee2d192b3247925be07f842f24e51f6627c810b0fb108fe0e0823e9203192c9d748ed844a098a359d0510d66103244ac4d120e1207635286a10d462a1240ac0f701090ba619782e8862b205440e8895062a348c22f8d26912b3a3422f8e86903b386c22f8e1e902b3134639831518b90886110824090030a649af425b84b60aac1588c6884b7096c62e476f8ede3b6a3c7c2b10b3a0cda3a7c6b115551c2635893410d991bfe30085f928ad0cce35283328d6700b4017830a8c471f9483442d985b2411430a45bda7f20c82267c5bd262d0cde19b8a1f099e27e444a8896891b20d438e8f20866f0cdc9c98a28866f0cdc515848d06e61fac3f384cf13f2188c7c4818506da275c18093f08cff114422980308a070c0c11e448da72628a4246836d13ad123637f8502866f0cdc384848d13f219fc35989d70dff0c047ad82a322951ace1b68a288cff0cdc37f8fb88c47156c2ac8a291e1a281a246c3370e1226a219bc48d0d6a0cdc31189c6891b0cdc4e3848d144e1acc311cf9b0a0727e4267d3931351123650c89e91f72123450f856b1316051c2b38a110d5616b41fb84cf0b922074a0787ff140e1d3c3b487cd0a0214bc78b81851f5620644808e2d06e6074a267cfb91432123450f856714220fdc2d689e90ad6262c0a386ad203e1b3c207919f1aed123619b89c7091a23b44c5448d866e271c4f4837f041a25bc0c28187221a27e219bcfb9066e15ac50f85710c4627a219bc9e91316140c50880bb099e289c127833712f6287c354848d205a2862267c4cf1c19140e4f48fb90ace417c40a433793d2093c35486311f72158c2b38a191422051c7ba83f70a06200433f878f066d133e7f482b313d23ee426783a30ae215ac40ac623143d133e7f489e906fa3ee41cf898b099e159c82f8815143d133e7f4839f13163d4415989e91422133c05d89b519b60cec4eb8301064126d606d80d9004e01ec12f44cf93d21ab4416839f1316284405d82b312f6289c2ca8e0d131627a47dc86e30506097c1b2802701b632940a38a190ac6287c1068cc702fe3ffc267497b856616b412790d1199e41ec06d80d91b3e009403c80f502a637140df8d5691ab06944374841832a499a2a0c45111a9133e4eb88950a821ab426788408c470df435682b3143220b44bd89f907463bb4508871f144e464c31189a986c628a24bdc815073e262a40aca190d5613440a3854121fe1e247c9906906da2054503454193ae15043858a288a83225435688410a8206144484541912a1ab4420854109aa28622a0c30120fa271c998898b0706156c10685410fd21dac0e9814713d125ce44890cc92df051c26881d30ece3e4c8348541140e156c40ac62b1451200e03c83428f570dfc17e86dd09a2051c40a878921fd1cae11e832083430c240d083568ba7097c14182850d9d095621f8f24802316bc2e988030f561cac1fd801104a925ae26382f70196007e00f867092cf080c103821302ad258e9bd84ee92bf12542ba495583f2420a4a8c08b0315252e0859206928f037c8fe411381ea4862030c0611e0502f608781cb0319003e84e87ea80171fac37c8fad0fce4402004c26d001e1cfc05e80090016044a4a1c1e3222924fe0f48fe492670a1c19045b18fd61f347f083f70b611fae3f588351052156c87d49298852125c95647eb906a3eb44999393106a18cc37c87eb0d4624a2499d393106a3e7c3f58a8e925f1abc8524929950e3f545414927827e162a491d31b0e79246e81292032629245610a81fe9227497c0448b0a9223024c059480f851e0a04407490b8886470c07b8d8f0955241636e9394920335cc2c08d7091f7178c33548f78c5a3e12479c6ad0da123c6144834291db1ab495248eb903a3e2c82b484b872a212a236c02f043e11b41f548e7821e07340c548e5865e4462471d205062e1dc43a6847e802b00547fc48dd802a2fea46cc0152819235600a8a8a919b005496c47a1802a1e82465c015279922fe00a93b2917b005487448b9802a4cda271c01509c5138600a84e0915f005499448ad802a4b9a452c0152365228e00a92da913b005495b4899802a3fca44bc0152181224e00a90b091230054857488d802a3e3a443c0152335220e00a8f2291030054825487d802a3f0a43dc015209921e600a904690ef00546034809802a202243ac0151fd521c600a8b5490df0054777486d802a3e8a433c0151f19217600a8fa6903f005440f4855802a3d02018c0150061021600a8084826306a4098401b90aa)) (q (ReplayFast.packedGroup 6 0x1e1a5c5c04d171530be67e8d831b6244fc70242d183023f92163c2c705a21852615ce011b02071467c42bb99f6454c64342b79e160adc15d8cce87f7105c1fd46fd8dfa30ac0e681cf194930ae65981d11a711bf66708d6b0396369a0e0c1c1197a35140e58d908383070465681c51a6507060e081bf19390fe637e83f90eb114c6087853081d74f0c704400381d6000a614c0eb28e90c86868832096d705cc5b54bb5820246524b5c63f12d5169e02885a68a63057c29842d781320b5a0f7c1ef17690ad621182b4984f13647be497b851625ea612c63d2715027e21a809e90fb1a5443e44798c5e11e21ffc0e707fd22e635b88b89147184c4514c219b8a355c0e28cce802f334400b8c97038e32da5a6cb4d19a1307e9ed8e00964b2c9472c4b4d802e334a56ccad916993076025804519d1183e302860f096130660fe850d040530460f9838c95ff39646ae832d1ca10e361c68afe981f15bc2544c0b9aea36142d78d54817b023405e4c07865a0cac6a94c059d1e459473a4c038af215f45ffc44d24cd2fee3259355257d2fce029803110ba0f1c279445d97e63b54642845d1d790b5e16b8f4687670ecc7278e7b076e375a5fcc16b02be35825facc6d08be118473f4bf397e631ec22d8c7e97e7117c2308eb68a27144c0ff4bf181de03846784bef82d6057c6af4beb83262f960cf857886434624133830306412f8e1a783a682430a1c090467f8cfe499a5efc50304852e0e5c18e0097bb4154704482581f24212059c0c7104a02ca5edc0fb23e92f1e07280f119ad2ea65e38ba897b31b2c57c4adf95be381a5e7c0e901d639a25e6c1ef20f52c3e5878dce979305940af8d06978f35f4721832f1d112f0e44e8326977f10c45dbc137079212aa5a7c02b04c51c063808b4e976b0b6c83d4bb381c2039c6254b578abe15645274b1d9cb235747128b1d1a2d2cde5ab8b36961b2c346fc4a139fd2284a5d8c865049e21325d7c44721a52eb65d68e7686170d341854bad9c4a16bc7314bab816208540db4ba99cd2390c7448d7d175233ca004c0e300112ea6071816100112e96198832f1cf92e1e6b58d570656358a577cb87174a07045774ba5995e06fc64f4b9f998a36640e58d4c973b1cb40c64b99926215644b04b958ab2288a5c9c5210616089c1724a45948e156c5224b19859e3baa57ccaf916312e3e07e80a8967f32ec59f81c1037e326a58acb15171e32cc0e28d3897234fa473b4b8f838206fc65249ab968e26b42ad89aa971b49940d94b8b81ee02a25c3cd47197e072c6c94b858d3241725c1cdaf037e36025afcdbf16bd2dfe6a481d119812de60b08b788123024405948ed9e5e23b41924b7d857633025bdc5fb0c1611d2281c503064526de43389b7079d287e8e381a1143d140e281832896f30cbc0044b759b9a0ee46ea4b6d837206049304b6b83c63f9240ac28f10292da615b82bb19692d9e34c91a496cb135c9728efd27012d8e42e8b62933b10ac20743b3933a0ecc1df8de4933b395c1da8dce93331eb44cc837b13392d8e7be803096c3493492581a696bf4bfc12f4b5d86d6282a5adc64905c9298e532855b14c52d661b689d096af0d7c4e78b5586d627f21e7c03110ba0f3a15ac41f08363aca154c2a9056a05ba5a5c02716952d4e14188ec95b32b6467d4b5180524c4a5a7c34f0d2d2d366628d4d03a2379a50cc32d066238a20ebca1903ad2d2e01581a69693136c26b9352968f15642af89b2968b102c5a1c59718752cc60238b30967f32ac0e28d30967b12b459cc4a908961032509c64920fd075e0eb8a13194e07446964b37939e4502599c1bf038e3692090c23b005e08740904221844209042cc86968f370aac19b459d806e167420f879a895f12bc39d915c966301240228c94965f335c6d181cb1ab920364068ce11bd207146b54b2d8d0e1b32595c601053a4b2a594c03523e12c9e34486d0964b0afc0b74b0b81de2c2a3a8c41d0ea1205602688149647492c0594b2180a2021258fc6890d9d28665098a190392071c6484b1d866245ba11fc20d047d2c666e88b17877639424ebc57f1cd90ba64eb82e8962b366c66381cb1a9d2c469628e74961f356c0e28cd4961b33cc0e28d7c961703846794b09961239947354b098b0a16047334b07850e0a341924aeb827e2bac77a4ad5885e2b52582c5811ce1018e0318e08960739c4580c5811cd92bfe7288dd1076a396257ece7115f7160c7344ad581fe2b52219c433078e45aa323c647277a43d257cc3bd0772376257bd29d09dd2bce150905305c92bbe0e28d3495db23b4797832695d70a241934ae98382497a573c33f01092b9684d8409079b0f342794ae3855e51e2570c08901492b7e67f81c51b092b7644e8031043a0c9a56dc1c51a092b660e281c91ad12b569258f2a8fb7012c3ed4acd8a0e1b4a560c6870d9d2aae036823c954f0b6c8c44155a4ae0552546c68915171b4c29d853302ad0cf6197833c950b05cc07a946e950718949d048f58dfa445c947477b8ef62e1460f858318691dee3bd8c1f185615fc61a477b8a72311434186050d8a1b2461f8be5150a2a0c027805100a61dec5a78bb9182216bc19788f4950721dc5414a85988a2a2c5428bf695171b8c3738a8305ea0e92542c6c9075a2f92541c6050bfa1b1433747458dc61b942bc41718222) (ReplayFast.packedGroup 6 0x3aaa014c4a5005249e2599c3bd0776393a0e4c1c903864ff20e4cda5039232c20dfc1bf166634da60fc6010c1219ba60ec3bd076239625f5c10d252251925d5c3bd1ce906fe0e181bf1acd2e5606f8b7f817a46a491a4717865a1c5a0e3ceaf038e361a56dcadb19192df642e90c900612dd666f8d67038a3792549c3c915252d7621684a896ab31945bf9338969b365c0e68d4a969333246a881c51b71175e09b85d71b1d2c2690e8b9502492bae34186d295cf1a1c2764ad9871e3d0a549c13718c529f635c869694b7135c27745618d5e158243cc60125e11bde07f80908bdf207437c45df8c3a30ca14ec9c913da1bdc5164259853a09622c6c60105c9005e0568016846f08dc2c6400f89a2003a2aac1950aa916ee1bc8a7c802f4e4c00b44e3934e0d7c4cb44af8b765052115c5ef1dc9005e1158897002d11ae1a08ae6827b0d0419f81d6802f005c115813d0b1a138c772413d88d608ac2578195027a06da257c22b22fa1bec00b846b282a21e4a22446b802e08ac2578aeb0bbe0e9c0ca81b7036a11ac07f817b0aaa23645964879870e0e9c5a4458d96123802271c8ad004e1b9427186fb074e307c07c904501a60a745f044c991b21b32257c01704561b94334866309c61bec2be83a70902130426384950932048443c8c1d222a319456c8b4d16fa37ec6a48cc118ae09ec2128163095d005e1158897002e08dc11580170bde138c37d917d074e3134a2241d7899613240424017802e16ec11581d7032a06dc235926683af16ec2be86fb0982131c24a820d10f244546ff8d4f1be213e48908aa10abe2a4a00bc22b03ae005a2a4c08122c1138e3728195036e3c5c09041d7a77206540db86e5024204f20e9d1a9017904f685192671ebe17fc303807d01fa461c2f1866e8243194452d40178df615f41158017262a075c98a8549035a13ba00bc57d0456300c2a481850df6083431e844d0dca45f427790a3139e511488a81ad070e005c09e865f0cca4a7c2558137078e109c922812100ed04f637d820d027a15fc1d38dde827b37cc62a813d1b95005e37d84b30cd2125424c803b20621be441a871d0ed216340e983a7002e314c6ee82af09f2286a0ebc1b509c644541d4920303ad2d269858de307623a8c72a85850cd23a72584ced50b0a3b72575ce0507623aaa56ec4d712bf300c2a847f79d4e16046f445f38be60ebc1d68dc68be7374c1dc8dc88bbf2be433386d48b77504c6ff857f1bf108de11b85df1bf908de2c085831da108ae2dd823704561b9c1a285f30af215d45f581bd2646120431e81b7036a05c4063895f14b61fdc6ca8cc11a9237d4072808d226a248e087892294b7197452d47f7877a1fdc07e8b088be717cc7724a5b81fe244247bcf7f27b116ee11582370b7617cc2bc857517d64c8c5d581b502e2130424086250fee37ec6a48df5084223dc332933f2602380c7068a5b1b82375440c832f002237b247bcc350d8e2dd23fbc3bd07762c249808e850b0a3a2a2ddc5bb0aea3b923f0cf950ce917ce76e8e010b0a0ef476a85a18cd239ba1f0c4410fc24db211bc3e106de48741f0836d06de156c115823713a90f8611583e1158e1564558823714360dac53543e187c22b4c11585f312e606140c98a890b4226ca2f9ca6f06d6288a1f0c3e10ab208ac2f785750b762fac78985f28bdf38242c08ee087c3156411583e1157a08dc53b836b14610f862ac822b07c217bc2f9cb5d14c517be4b98185032629fc4d585a1841a3b1a1f0c22b046e40dc1f085750b420ec41d78dfd1b9e15fc3348df68b43462c26885a106d60cdc41c89ec8b431a8c37c88330fd61f9c31284d114e6276c534858f0c32110431985b11df61ea42a28a75146a0a540c2863907960d6a1f0c6250dce130454192ab26ca0f841518893006204d427742378602462c4b990cd027e452c0c9819b09b213d40dd91c710860f9411b446da0d21f9c3f5422b91ee08ac2368aad15422a945758a9520d21f9c7fe87ea88db2d5452f4237a19a04fc44e868d10ba11b4193422b91ee44841b08a231fee0dec3f587e7046e1a8c37c88330fee08aa11bc36106be276a115c36109a2433409f8f130d2a2d2427a8185064e06441e885f30a8a08ac42e867b0bde08dc2d0833691ef0d8c1b789f718d20d8c1b789ff06de27d44e790cd027e3c4c26d8b4909b206140c8872115ba23dc70689fa92bf381476f83b10b0a3aac76b8ee512be15e42ba8ecb03e607e40fd84811b0613e46174c698ab631661b1836f13ed2bae09f90cd09ea06ec34a83e501623bd4575834101092df66328b7d1bc52fbe66181d11a952f863288c68972f17fc30386708b3b02ac2ce800d172d2e0631e84c118b2408223dc47b0ca21852578c0ab08c2116c578427597362f8413a80ab17022bd45f780031835035607c80d498e7360498f8dae98db11ac634c65d0c292d5e7678ee90b5e392a522cb571489319e312936510f9319663281c7038a3372632cd6503923282631c63d0961317e21c84350ce5096612c82e498bb02ac20f84151825316e2b18fb898b34a7c2554c4f809a014c2544c4d841a0e1c6f24c47841a3802621cecb1dce392261fc2f505ee021261ec63d2612129a36dc6db0d42421c7e64c3ba0421b1461ac625268d30ce30b8336977b2ef44b442d3a07a0b4a618d28322ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x327a360c00d0d8119560068654969b00349774a7d801a29f259dc00d17012cd60068be0962700348e04121801a0482163c00d058d2bd60068c6c95e7003489e4155801a0552578c00d15e50b6600682d8922300344884365801a0d922dac00d0b692b6e00693d481ab003406a4067801a019a549c00d18dd29b600693a694c300348a348bd801a22f252bc00d26850276006809c949300349634a2b801a484a4cac00d25550e6600683989227003485e4093801a024a485c00d2459047e006811e91bb0034849487d801a3d2a08ec00d023920e6006915e80b3003402c482b801a20aa409c00d1025045600681148fc3003479d4505801a141230ac00d0c291a5e00686968fb31ac465047ab8c3a186c506479b849e3712384c62523550ff61e283fc8e031804304866a8d4f003437187008d273be47d48a3c8347471c0d146918c4219ba342ca57049e29b2323cadb1a1d0b4e775800d01ee0b4a306c37f1e0d073e14288ec839318340e48d97039e330a306c1c91bc901d603a902c88232d3425443cb853e0f2a207c411081d182e0c28b5c8bf730bc33945b1a04a2a4a2cec55b0fc10b161628cc48b33037c489412f810204ba056c1610159165e29a87088b271b7441c44c38d5a191a032c0e500c90cf635587aa84eb130c485426f860a21f2097c083145502b6137833c815710643ec40118836004202fc6a70b61015608284351131003605583d10c161a442c985fb0b32003446e806d015a04bc362805f0de2015423e86690d1608f4949841d0f35017e2fd86f100bd04be46e800d01560f4430585fb1fce015423e812f03523f2413a841d9732156c2af892484eb0154097813f0b2623746a1860d0d2600340d4835b20ca17ec7f38af51736407415888a0825f182c46e80ab07a204bc034806f015a003402a921516da32b2097c5fb1fce017e46e800d01560f445bd805500be06a47e4812f1732156c5788924825f2374029841d009a02ac6068b1318362bd41e28a4880ab00340d7805e801b1a4c5b8859714c22dc42cb80ad0b3a1b1446e80510d0a014c62e80ab0072010c027805516761c8c3a4812f0bf64534378800d0cd226540d68af104e92656306869306b61656832836306be235a097c05300a2013c34985930b2a508c19291f711862344469812f286e2f9c4a58b3491bb017c09f85fb0de2237459b46858d0a09f41388ba68d0b2f9c1378bba8b3b2fa42cbcb71015a1a1436481830d960a342cb91ef0b3a041460a809f0f4202ac1e885930b2a2e845de459d815a1b245c3459796e226545b880ad03061fe2006c055015616542cb8533001a4f2c60991e50b391e6e05583d10b262f2c61b8b9b28421e6a5b8c0ad16e21b249074b7196e22e2220ec0ab082a10746044b8798722e242c18c2296e30ef45e94b418aee0e7c2ba44a1894203346774b3b96822dc40b08b3a9683057c0b58b408f93120c3e44993972e4e0a196cb87065a264a66fc74519bd33ee3108f5099e3147c0b84cc58c02088c6624cef89460f3a533c6e51e7d09e613c8a6699cb15ec8b9857c99c718849784cdf8af23e942be4ba58dce2ccc32f8614967f38d45d28d6a95df408c59f845b15dd12962528ea680eb1d3c1eb8489085a01d20d1ca1f034600c23edc2710fb533561eb85db0d62135490b853326f1334e01a80391a3d264e1988e2e86ab264c1aa412d825a39a215bc2b71cb2389415f8cd699a31ac494e8528825b398c66b8e5f025a368a662ccc504bd29763008a5c999318f49608670998b16ac1334b458a3614545a24cc18a5204dc2764c078d62515250cc5b9289111ee50c8c071abd112631286e708920a9423d440b8a4a149c35b840a96f333046e08d491baa2de46e64cbf84ce0994013807b01ad32f629b853501092e8e1c086a517463ea2145c28b047528de1bd8a3699770a0c7b34cb983c614a25a2c42d168922961cf8e2c900701ec40146318d5218c44524c9d85fa0cec64e4a33870a0e045194cb3874a3aba246c48d20ad32be27c8d788f93105c3e448fb8c4223ea656c04d00a6318a655c52b0cd524162c88631120932a6017840c94770e141c08a3a914b093c1be82fd06761e32446c37d0c6243920d2c1a5111a229236dc5910db5329e7fe8ff489e31a1c2784ca188d61b4264fc175227928de1c28a36881f3d142074c998c52326264ec6ab049e0df47ec8f749937190c97d4c9987d24bc21e5c63f20760f2a1fac077066d0fc61f883f490f30f8c43c4c9783fa12641004b33853e0be223acc8d08e91fce3f981fe94e32ccc5384225844a174a64ac2a3060e08a2648ce7b1922359a642c6951909324e017925299230cbc7194b7981c62de2646c5ff0c0e19aa643cb1f06452d36a009382879b4f2c6c783cc837f2d340df8de484f309bc13c8e24802309c40084b95811a03945ca80bd096a48aa642c89306b9320e09d813f068531fe15280a098fb0a2411d49958d26508c19344e389c60d8c1b6899498f74c2c72a83b11b992d765ae8c4d039a328a3b7c76f1c1131a61458bde98cb0d848fe4c57843e4b72330c08b011a312a32ad0450cc2195494f4b5d839e313259ccb3916ba4b0a62ac5ff0c0e19ba59cc63d095a4b0c2ed8b38969b06fc5a64c4d99be36940e58d6698673a946bf81cd1b5930be260863d24b2475a252cea10afe) (ReplayFast.packedGroup 6 0x383445b405d8662335c15f84f702c613e40a48e630eb61d643ba8741242201745e382571cd216b496840399cea07a40f381f70072088c7f8403980a201cc46681f7056604b428f8d5d1cea07746d181e719ae07a40238073037a104c10c8e6d09f2398c214842d084e39a473b8e5f178e00e4908873f0f464b3472882771976384c59582e6843339d40f481e700e607dc509812d09ee07746d18cd7011a147c6ae810f037a10d42158e691cc62fec91c85750e7a14f45ce41f780a239d40f48e5903ce335c0ee8da300e607dc736821904c216b41318435086210ac12942199cea07740f493f71cea07a472c807304320992129ce631cd2397c1e283fa83ef39d40ee8da30a3e357408781e91cb201cc0de81f70eb21c5c728825f21a24fdc10c41f7825a13dc28f8d5d09f2398c0fb8e771cea07a472c81e700e6094c2148e69178e443c8c48e1284a707a40ee825304bd09a666b8481092a44d45e38e6884a700bc9fb840d04333fa440341f7885a28642dc8ca8825b39d40ee8da3037a147c6ae810f025a39b416e875503ee39a40f38cd70eb21d040468bc7017e12d412941f79cea07a472c81e719ae07dc10c80510849086610c826380e6233210cc1bd0a3e357473a81dd1b46043c0968e6d05ba1d643d881e719ae02340238073082610dc21784291cbe398c01c83c507fa004c2d68bad0432098a0fbc1bd0a3e357473a81dd1b46043c0968e6d05ba1d643d887410eaa1d240f38cd7011a011c03981f7082610dc21784291cbe398c01c83c507fa004c2d68bad043209841598787083e31aa0fbce750ade040c0de851f1aba07746d1810f025a39b416e8755099a115c129412d8a3e357473a81dd03d239640f38cd700e606f40c08471025a040c237412d837a39d40ee81e708e201cc0968053119904b673a81e71cd22f1c28f8d5d03ba335c0de8e63025a09a420b83f903ed11c621a8431085604b2237cb21010a389417082bf1801109671282e1057e22d2129c7310e92107c635928304a5107e0d782f31a2d0ffe04a8d1684a7094c66b407380e60ffc6d1841f1ba2147c6ae810f084a1d543968e7503ce07a466b8e59011a2eea212c51f1aba06f438b8950883f01cc104833915f10ffe1ff80730672304473a43ff83ba39d21ecc72d177509a64f4825383ce39d2039ce51128e374457e8e51052201cc0f889471ba20a24709803700f6020c03f88551c4a012413482311cbe2e4412991d108ae11c49c78e710b5618fc8f68cd701c20ffc78c840f07860f642c087611cda1c8c288815f1ab90ffe73b8e63175a0f142e7880507b1094e72880730462251c6e881bd09020a241488b9103e201ec73b82692042024460680c71b46335c89a873f0f5e1752118c96f0c7a11ba0f8ce770846107c20d8e691cbe398c4b783c70bf501ce72889471ba20a24709803700f6020c03f88551c4a01241488e7718d601cc0f88e7503f207cc0fd8d5d1b46335c1188423084a107c20d8e691cda397c731850917cd08c6073826900f6020c38a91ff07fe1cec734845715d2120426641f19ba2057c6ae816d83f239d2039c9471ba231ac1448e13006e01ec041807f10aa389410d829104d206f472c807319ae07c40b68d5c83e306f4134807b010601fc42a82910512384c712821b006e251c6e88c6b1cb201cc66b80e71cee057c1188e6d221e1d640a48da303e239d2118c15f028231ac07382911cee01ec041807f10aa38941448269163a384c01b804909d6397c20f87230eda09cc11841f789d6345a0b6c1f71ce901ce0738e25009239dc04482bf24761cfc3bc915704a60cc42d68bad1aba01cc736816d26ed251e03d808300fe21547128289037a251c0ec81ab03b6335c63582731649251e28f8d5d0512384c03d808300fe215471281bd128e345c18b91190662254672c81e91ce9251e6d18a510512384c01b807b010601fc42a8e250436012403681bd035e31ac139808b0dde04fc59b834512a24e743b283c30e6a287c4a381e519ad302624c80d494a3147c6ae810f021630246d1451f94a205cc5eb8153223a39d428f887c94a3078c73a4a3b94762942609c08b0ea1303607380e118d6031c66b4c098352345a5f4d17f25092f9e24a909a97c3057c0b28d5d2106345a237cbd701fe11bc2178bd39222188496a4b0198d6118472f84eb16011c4e3898ca29797408c5aa835116c10c969fc8324977b03f48ca467f92a622ec4be894112ea212c47c45bf833e19fa10ecf2f043a3d9c2df4bbb868e239a5d3cc6512a10526087833102912e960178408893b333c1978ca486172f04080944e805b1c348d5863b203638b47dc86e3093a10348288615005a00bc1854b81a1024c8211cc23900ed2ac667292d695271ac45494645a042110c16345d98d62176432285090d99046e0ad811b1701280e9c98a0315612e862ad872094070dbc5014a3f8d622372403c807147d2da61c38381130128fe51b8a3e807b2da401e4b9b82c6042c8b84b9994ba0b925c4c439191a4ffa59ec63d16792e1e16386709703420c8cf832296f70db41b789d48d3b163c34e833c948721b49ef8030947f28fc1ba8a4291031ac4440891285bf418c16f82d894cf03e483a407587ae40b41488074801b0034533464f801a193a5b8c00d19bd2db60068ba4889300342244b5d801a)) (q (ReplayFast.packedGroup 6 0x33dc35f8058815b0c340278ca5027e323c23f874d0ee200d40af805319da0144667806b00da1464135821b224a08cc1c98f631896166c67984152572339a053c3b90005025604a830d014e0c4466540a7804201b411d40a58476332a04ac051009e12744618ca5199e02b43c8874908fe04fc647407383d21a2a022c59b07b500e618b847e80270dac1b6898c8007011401c80131ba201cc28f8003165e03d43a140738026374428f8003008a2cbc6ae8da3039a39642e08e511cea00e468b807318d649dc9018e6305b6252c7128747065e1d4c0a692651cd901ce68b80131ba2147c00180451b4639d459780f500722f5c8fa8e71042e39b417980810e9a302439a926d1cd1011673a8e71008a004c6e8851f1aba00e494381a90356345c635815d02521d3439a807319ae022406f8be9250602949248e6908ae09cc72f9183141e15244bd8bdf07c617ea039c0131ba200e47389265258a39b42bf8e68808b004c5288dd08007004c6e8851f1aba000c736816314a2011468b8e7500e613e47318e71017a368c0d5811318d6029c04a40bd8026374428f8d5d000639b40b18a51008a345c09487470ebe1cec03984f91cc613dc73a8039017e15dc29e818d017a021c9a88cd6817f128c1344073808a345c0098dd1000639b428f8b9b1ab901160098dd1007205e40228072814f004c6e881030a3e357427b84f91cc610a424a8be71e924852022ce7113ae000e73880131ba2060401c91830006004c6e88039008a39a473a845f014e142405f8cd713d2454a05fc0131ba200e493240a79cd2004c6e8800300723cc422f8e750026374428f8d5d007201f407a80c319ae2e548a98da3090227a40d48ae4800739440098dd10302147c6ae80390006345c189894b223223943a68aff1c4a1cd40538e69017e2f6c63540bf814630a49428273154e335a053c0131ba200e48c14003802637445288e510006147c6ae816100722f5c0d781a918d6368c04580bf0ab239d406184f702961d54398898b014e335c6048bce81871bbc09640bf8072004c6e881af18d606a46d1808b14a206040c6876509d61cd472f927100e5000e0098dd10a3e35740b08435086210e42158e691cbe39dc731845b04fa0f5468b81af000631aa04ace6917d2335a039d1831cd1011663580fb1e61004e57e8b051cda10d40228c6b01ce00cc0398da300722f841068bd717aa2f447388e75220630246ae851919ae022404a8d1702164a3c47a916f014a1d1c3a6873b0e6a02fc3c392830c6e004c14b845908c60df43bf4095808a31ac0398da3160a39b401c820d012a30c41598c1d0dde13a409f84e30d4e0eaa04ace71160201160398da3008a2c4457e4045812a011473a4095812a12040398da3160a39b41068039033e2bf421a91d10c561bea04ace7500e6368c0d68cd7160a39b48818d5d008a067c68b80e100722f8410683d30e8e1cec06182b307463072022c0731b4606b468b8b051cda440c6ae8e710072083457d82311cbe01142bb84951cc60f543778b4680e701cc07780e11cd2025466b4073960a39b47388afb086a4e4c5828e6d00e606142758e5f09d239c406e8cd7011a083401c8afb1cea04ac88a8d5d025a2dfc05e84810eca15dc39a8f1524924744635412d8a7a15dc81089aa825739c473a8b051cda01cc2758e5f01ba335c046803917c2083427b850d0a123574731810f029645641e284150eaa156483c40dd95fa02565828e6d00722f5c21a8c091ce901ce68b810d012a1d1c39d875f00e639c2022cb051cda083427b850d008901ce5828e6d041a00e45eb8afb086a39d46048cd7011a1e9c0c582b306ee0d141d18e58808b23d46ae4039808a39b401c8b051ba1011601c8dd115fa00e40228cd700e600540c1838d008a335c0fd8e7480bb03e449484970c4a04aa022c0451b4601740f98e7480bb00e460e8dd0808b017409f804480bb00e46e8804504462c5a022c0dd011a06f468b810d008a35740be87470ebe39d40c581f90b8d011668b810d0072374404680e1037a07dc39f8763017e062c02294770ea9011606e829b0c6e061405a8039028207f41b9810d1ba2059401a808d01c201140de853100ba1aac17f835f28ca1d3400983bb0f19004e27b8481048e092c7b1801308260fbc1e184091cc5037601c8dd10f4e1cfc3a583ff01ba394401c83bb1ba103760de80391ba21e9c39f8757025a357429884f7021e057c0c280b503fe037439d873d0e5a1cc4070804504460c7c7098037174e05b43658c6b1cee07c413b871482db00e46e881bd1cda488c73185851cd24724968412d82da04b406e8039030a02d4101838d19e204445eb84ff0a5a145c34b421982ea498a096c0391ba21e9c68b873f0e96025206ec12d1c4a0864728832b065e037210cc0391ba21e9c10c813f044705ec039834284331cfc0fbc74b02fb00e41ff8dd0829305ec478412d807237443d381bd0e7e1d5c02e8d5d0e96061405a812d06e6080c1ff80391ba205f4581412d837a00e46e887a70e7e1d5c02e80dd9aba05b472c405d82be44da01cc51f1aba39d40ee81e703d2368c66b8e59011a00e41ec873c807306f428f8d5d1cea079c0ee8da303d2396409680391c4a0174736818119ae0afc170808d00e648443c380c501ba2f1c63587a11cd2398c21a83f722da) (ReplayFast.packedGroup 6 0x76379820300a600ec379837300be01ac034804d00da01bc00e84112706178c21d8613089a1bbc02d820b041e20cc41787c11f261c640e9841d1efe42d44ac420f9f9a1be4351894e841724c449689251256280c7e686990c2e134441786db1ab23e4c17d834923624424481401d80a600ec379837300be028c419882f0f823e4c00e86ef03a708c4498408f80a642d4765894d201225a200ec6f304d2016c2be81e90039017e029805f04461c3401d808f06e6074c039801d04160bac0f9820f04d2014c0269383181e10ec309821b12ba249412b89a9264e233a10dc21b0fa614fa10dc67d09a21be47bf8a02841f014c01d804d12f2016c2ba82612706184c1b68246841701cc00e8fc104d1028e7e686df1279007605193b90039028e0e9837300a600ec02d84d7003a489c0f992670876014c10580a312f225144ab83f7096a3b02051d0fd009e1c743dd8fe1014624f44a78633096a3bfc65791988147186c4d481b5036e04fc05184671191082e0298043126a24b44908a0310763e8447583f7107a46346f68271096e12e410741d386e6014c01d86e9041600742b48565032a06f49dc92670876157c49a892d1242280c7cf86a111d60fdc41e918d106220dc2e482710afe160c3e8879d18aa13f428082ed09a6086c1e0408f84461ba4386805f00d601a41258217011e082c0e9855f277224d2105c41d0407016c10541d380d601a410b81dd00a600ec2b48565277201a4036855f125a2484501926711d617fc30381090b920be4337408f80be088c386824b00d601a410b81dd04a6017c111870d049601ac03482170ad21594047820300a600ec02683dd06f6074c4108ef71f9a415c4a741d3a16a0dbc131887e811f017c035806904461c3412582170aca15a429e81dd00a600ec028804d009e25e44ab894507ee0f7471c8d7319d23b046d482bf01ca074c047425380a600ec129826980b615d2131c02100da4cb411d83f484a7014c0268fc12706184c1ac825304c30dc412bcfcd06c6243c7bf890284970074029803b26b206540c9824b04a70d8c4fd424b830a0dc41b18fcd1742243a123d32711b508ce2d7889a8463016c4a9805120d2258426b801d244e06544a09267102e15844ba422380be014c026870f0e1a00ec4be89751f9a20cc41787c11f26016c4a9820b1262205c83489410c062582105cfc1003a4ee42ba40dd9f82215a02fcfb90e1e037402f820b00a601342ad940a80bf082c02f805b12a5017e4be844100a6415c268882f1f2600742a28185236e0dcc02f81f1807625d206ec70f01ba07dc4b040dd80b61c3c06e41c187221b7a06ec20b00a6013400e940b037a082c0268053009e07dc4b28949083a1c4c82b86a3106620c47eb87d103820134029804f0e2625240288cf50d761b1436485c501ba3f144ae895b03e23dd42e684fd1d06134c10dc32f06da1e4a105c04d00a612a44a0820386de22220fbd251032a00720f8c051009a16bc66684831c810376029804d1d9a33fc2418ed880470084011806f253604fc06e8c172295070627c857f1d8506362bd8f9d0af105f6029804d009e0702052d19f210202941d3416d83f216d20b2c5631dfa1ad4372853310261d3c244887d170210cc851414d873230ea0a5d0690dba10fc14b8782827715cc7dc412d913a1a5a095c36f1381044e22681950ad2207a085c17f068503be00b81a914b5039e4ce850f0d9900b6312870d1f721ab43718577175e13040168b3a81c318943868e2d0dc6191426140df830e274c3cc880081bb3c3c94d83ea817b1a2405e40938126082a056c533219604ec09a86b102a602b2061c1b5037202fe07d8216817b432c4aa80ad89aa3302052c6b510f9011601883e319c500e60de868a806f02941b180a506de011401b8cc7007206bc64781ab00a633b40278ca500d601a4036806f164621fc22b932707aa2ccc6738ad514b9029601b8cc7007206bc647804f194a011437781ab00a633b4035806900da01bc591845707aa339c56a80a512324c9c5998a5c814b0d8404ac6ef1141011601b8cc7007206bc647809519b60144667804f194a01ac02288e311e2332a022c037198e00e40d78c8f012a336c0358069004201b40378c7d1646332c315831706de235a01cc0bd1896025466d8051199e013c652806b191e00e4665804511e2013c6528051199e323c01c8ccb004201b411e8c8f009e3294186847f0e9a1f540288ccf0072332c0298ced0b36168c68182710b5e106c2e74045809e32940288ccf189600e4665802100da1efc11e40398562238a01bc02100da0114052804f194a057c0298ced00a2333c035806d006e09ac0568ce7018602fc64780390e9a2b541c98cf2818702b46738051199e013c6528c4b0562238c64780bf89d633f42c08cf6815b0144667826b009e32940af805319da146420a80ad18962ecc15888ef08c233f2056c0ad191e02f604a8cdb00da320a056c04f194a014c676806b00d201b40378b2308ae0f52022c05319da013c652806b00d201b4037813f191e01145d98b0b15aa2c8c22b83d519cd0116186804f194a04fc647847f0e9a1e943a4803502be025466d805319da014466780210a321f6c68180ad19960c6c05e872304da000c05f8ce7008a008455540bf8b464b7205ec05319da2c6c20a841919ce))) (q (q (ReplayFast.packedGroup 6 0x4f64470400f86f60d8c3f5800f0fce254c2b780a2807300e40048185003e1bcc028805f10c206344328fcd105e1c847c9886b0a8610fc313405f833e08c4429403980d601a40de8217037a007c379804d009e00e40cf83a716a900e60de800900d601a4036806f16c201b403481bd009e01ac026806f17961b9c00f86f3003a15ec2488b350bb90026026804f001230ac01c800980d601a4004805f1d52076c10b405f803e02dc0c9838106f62382004c01f0012017c05bc3811099017e004801f0de6017c430819f074e3aa202fc009030a007c007805b10b500260c99065032a061497a837300be0022051d3f50145017e7ed8837003e007402f8f9f12ba023c772405f9fb620dc3cb87e70be1002697a8373003e0074028804d009e02dc02f80b90dde391c6c08cf91c02057c00485a08173007c35282ff069617d485b405f86e6003c02d805e816f0d8444740a386c6250202fc36312a5007e00f805f0e1e04244be408f80a6014433185c280bf1c3400f4043a7721c9a00fc01f00a60134021879f20be017c00e84b3098204ec377804d006e013c498895312c2107443590691b063ebc0e28fd08087017c320804d006e01ac034805300a2010c027870b128220fc4ba808f10d602dc05c821711f208346108d4f1be209341248143028a0fc2047c64112ea014c028804f0bee23e44a983f71c7a35dc04a833107423a6a02fc05b00be0074034806f011e13345018f370ae6157c051885a811f017c00e808f0ab625248bb890906d2222a047d18b129a185c320894f098224dc31785910db2013401b805300a239247658c43011e121433388270f520a5415e8b5b1169017e320801d096601a4029804d009e01bc27b805f1b063b2c27c85870fde1c640f8879f011e13320f8c04f1b06014c76584b309f2161c3f78719216a3b9427b806b0c82013401b806900a201b4037808f099a15cc0f8895d12b2178c62141f18b0e1fbc7c9938723ba072c42b408f8982462c047405f8dd213dc00e806900de156c02f84cd1f7238b40f88b4106c6243a0f8d1772031017e79b85671f82107200fc05f003a007c4b286ef12fa156c0298ecb009e360c25984f709f23b949c385751f8224d2084c36f114d017e02d8956803f082c00e801f098224d402f806b00da01a40378569249e157c051c04d003a01ac02791830bb9017e835801f803a01a403784cd27722ac40cf806b00da01a4037924f009a013c10b83a71019007602f801d014607c47168053009a07dc31e9383003e0424034806d05f107de4a283851166042437f8a5706f6241a0f8c01d00be07dc0f8813f1a3907c60fb830d003a017c75080531d36105c026803701ca013c6b581f1014611fc3a687cb040612fa0fbc01d00be3a840298e9b009a00dc07280511c6a013c6b581f10086008403681f71a3a00d40ae82030f9209ac11d8e188407157c75541f7803a017c75080531d36105c0268037009e35ac051820303ee3a5427584a48407039425f87c50f8e1cec39892352506369c0d68c7883ef116c75541f18146007402f86ef009a014c4a09383021207dc4a0804d00a64e0c08488bb11f2014471a8053049e07c20fbc8bb06fa23e2051c203003a017c029804d006e074c05181090dfe295c716820f1fce3122051c05300be0074026803703a607dc15f8203014622ea101c01d00be014c026804f006e074c10181d1278a35da101c21b03ee013401b805303a60afc1018e2d0445080e71681f7009a00dc02981d3057e50242408575040606540849266843707dc026803700a6074c15f92a70436088e035806900da01bc927884902121bfc52b837b10a5086e95381f7009a00dc02981d3057e50242b2820302121bfc52b837104360dec487421b9e22187480b420391820e0445541d39d42120c74d40dd852e241200ec05f01ba080c00e86ef128102564ba88bb049e23e200ec05300be0134a04801d0406083c31d806b00d201b404a862b0c4a19c417c893f0742074c435409580be0074101820f0c7623ec04a939312610256035806900de01b45918021047a017c00e8203041e12d404a8053009a5024035806900da387417c893f0742074c377886a841f017c105c6ef12f9080e06e801d00be01ac034806d00de080c10589450436493a105c20301ba017c105820f044608c61b08844844701ac034821a841f083c1ce836f10fd083e0fb80530076013401b806b00d2083c424821b842e074a107c0bb1761082e42c8053007624f402f806b00d20144026804f06c6241c80288b311d2093c10b8c208407014c01d80dd00be080c1cf83a10eee07dc1b189fb11c2093c458420381ba00744a282030736229c1b0891e8407017c0fb8053007623fa0fbc04d006e014c0288e3d0906390a0e9c04d00a6425401b804f161a07142418d7681bb017c00e81d3009a014c9c1844d08223f042f180dd126a25944b8805b0d32416c4ab40dd9f820134029805f0822178c00e81d30dd24e0c226863d003e313c2b693bd083a07dc06e885b10c22f1443141f780d624fc02f804d009e17720e9c04d00a64e0c226863d003e3f04627806b009e1bbc4be93bd083a24fc2ee886a8147017c377401d86e6017c0298051009a00ec00e84a92812028c49e882f16ae1c642f1893b0dde2504026805309521bcc9db81f71271) (ReplayFast.packedGroup 6 0x1aac31b84d1152a4eb401f89fb03120fdc3ff8fe10f9a103c24384fd0b0a37c2070c6ad0e1a20b41d18fb901c22a74220853d0aee1ab4386882d0c761b8c0618a95275a29ec1c689fb0d520e4c9c786710b9217a42f584b3099603540eb847904d20fb413b814f172628fa1c9c38d05ea0bdc16389fd04d211141c985e906d609dc52f43938cd61b545968f1906ca14a21c6c5db260e38347ae8e0a81c30c8406180e115290da62f1869081871c34061431d89de463c27a40c38c921ab483992a50186417c2b3818b063a26844d189a520d215643f38829216a1bbc4d3431d8186417c18e913906d10c76061905f0c921ab483992a5063a0e3429d85390496032c33986cf283612649318b5a871b1ab43718b4d04a21b3447985e9239a1acc0bf85e4863b030c82f86ad0c920e3436688f30bd20d0418e438d8186417c1a4c6ad0c9214ec29c831d8496032c33986cf02db131c12640cb83ee131c065896b1eaa2e62073c2770102094a061c0c301ce27ec32486ad0e0a4a9483986e308ae15dc2ec8533017b02f451f40e78c9241cc3568705254a1b8c2d680e70aee135481683d70a6628fc0b68529168a3d8418e921681cf039c3248fb706920da63858aa0869319247db913881cf13dc32490730d5a4a94371857707260e345a680e7153a0da42af8d8281cf12d41b880e70d9e1b34507805506910e361c98b3681cf13dc2d68b4d01ce0e321c9c4f70c9241cc35692a50dda15da1c6cd7d1d8a0fdc1b4c99f028e29e20b2d11521aa206c27740c38e161ab4409845702ca3ee42b1854f277e2a745508e2d0e1a0dc480f86cf06d20d0418e824b018604c41a443718b92176ca0789fa86d31b3c36681830ff2200c9c68672869304fc26b89630d9e19cc95a824c82cb153c26b93bf0dc6157c0b2834906d2267c356820d139e2d340f88a7924ce051c71681311a910da62af861b0dd22cdc25a84d7027e45f4279852f07a21eda1a4d3bf0a9e059489c432b80da1412095c32b0e1e04aa199c3ed138d0cae4e086ef06de2902095c12b14810c861d18e2c8637190c84843118d2a1a240c68535264210b465c8f5885db19f429f4115822a047c0d842eb891e18520b9c17323050b76180806b27d90b0652e826b28350556304860101f220aa096c17702a90026004812c8227002408940ef801203ba022c00900890afe00485be857b002452142b9801222020d1c009034501560048054853700243ec427780123282137c009094109ae004855684d3002465e41a580120692131c0091909098600488d4827b002409e425780122df2129c00909910936004846a802f002400b41d78012075a125c009187d09260048c66848f00245c7423380122f0a118c009079d08b60048b62844700244db421b801225ca107c0090809082e00488108083002402040078012001a054c0090151027e004809e840700243ae41f7801223620f8c0090a81063600488cc83170024465417d801222fa0afc0091179051600488ae8287002445641098012228a05cc009113102de004922e8147002444b40958012202a047c00911250216004889080e70024443406f8012220a036c00904dd01ae004887a80d3002443b405f8012202202dc00910e9014e004887080a30024437404f801221b2026c00910cd00e6004885c80630024018402380120212010cea50b0a3a7a00fc70d06021b8c00f86b511b9007e004830120fa1894716839f0d5a3ee401f8913175e0c8444386e30d5a3ee43868e0d0aee406c8288b3a803b074469b4009801200e400e400f9e4e1bd2004c04f0042007c47c83810046235c004801d00d625d47cf88310f162aa404a800f12324c948c1804d10d50086027802300da007c004802106da234c461805b07023e84468823b00ed013e029803a809b002400e8051009a013c58a817d041a198c5cf85af1a7a32d40e58d8880b7156c2af88cf1e2e231a01bc63505820ee419940238046404c80c802380124c9c309926700124c9c14f806d00d22ccc00f801d004600dc45088bb05de4f5c001883311f2023c7b5888d12e900de0049327053e02e401b836f111d00de00f93d71efe0dbc7e088848047007c034801d00de133422b800921be4c9c14f806d16660d1418686f300a242ec0de802300e600dc047866300b619fc05b80a300be367415c80b986de21ca051c05300a2398471180a31ce502de0298051009a33346758cff01470dbc119405f80a60144027805f1aaa302c15c88b680bf0234087818b0ec61d943a587410e6a11fc91b92831a2206bc630403780a2013402780371b66000c7258d87011a248c91b40238de60134027826903fd002600f86f3003a01ac010800900be02dc01180a3098202e4832819f03260c048c1857b0212452c3318fc482132eac70440b9803a002402f80b70046028c05c806900da199c17c810915b64192084c01d004201b423492cb027e305c19340b98012017c05b80230c4a028a05bc05f001202dc462819f119e156c2ac88d71e1a231a05bd3930012017c0518fc1003e1bcc00e806b00420134027806d047616540cf8193230615ec64c836d114225b4435822d1691028e20e819f1232157c481405f803a003c01cc6ef0cba1bc2007c3632021002601c8193032a00240c2801f2726003c487836312c1003e00789190e42)) (q (ReplayFast.packedGroup 6 0x429c4f186990d361ed431e8337139a1efc8c582390bc60f441f389e1045e119431a862d096626fc4f5836905ee092c7068191049a04e417341c5a72627bc4f681bd038a279c2ad87850d320cdc8c589e116d23f7a0e2c9ef07e64e4c37286a309ee27b40e2863d089a499c0cf819d0332277c1c883670df22734417813f0e3242d419b8621184e08b430a821f04650fce9c989ed0abe27848bb836313bd0be61f989e705f2153c4f143f393ca0fdc4f083f305f2278a1fbd39313da416c34c818b066d0fce3718625088613043868e2d0e12118c09442f9a72618ec4f289ed0d5a1c347dc818b0bbe0be434c91a513ce4efc4c083f3041a278401f89eb07ee00fc3128819061637c20e2c9e3038a27bc9df898107e62784006c00d1e2d0fce9c989ed0316083437582f8838b27944f186f3011218cc82b89810afa20cc77e87c113c20594246848b038a3602044c1950112154c4f14089a72627b43199057106620d43dc87c10e3a135c9dc89e10abe186c21e91990916119c1f9808888d318fc0fb824b0cd90b7e9c98b3684b318fc1258258858f280c50089c3141227844258a0c8253189431e812883134e4c52a8a9103122b5a094d02104ea0b1a044c08908d1037683487e50c3e27ec06e8432821b04344bb812885b30b6416f442d9d5e38241db800284df080413781fc883710b420d44758f5a26641c385ba88e31a24361832282ef05dc57943d7a05a0f5c1488c82801f12d4319800e88df141452d446b8a5e15fc11b81e51d3d1156106845488b7116c110446987a21d4498844638c7e2e1a230cbf518e23a0222dd1ad23222b0222cd3ed0755115617f837f09a2061c87787670c19071e0e38e08888b07fc78e8a2a887306442774437886e040c0114433818604aa216c339077617ca00ec60b189a0074658441b8be60ec46e9441788424b321a1c63f0cde33ec20b42c9a4060b241a1915086ab08641d94343932a031a072cbf11bee0394661403580460d0c209830d006904ce09981b0868318149b140938c96024a006c00d1df90be61b78336817b1ad43718fb91c5a1c342999039017906960ae8034830700540c1867317b200540c181a50ce218949e7813f0639069600a8183060229741ad8f5b0326210a0c1c13f03060c0483e8327177a06ea0c1c301064e060c1ad829f177a06c20c1c301064e00540c18f5b0c1223ec62b4183834a432c1808183064508f63618696834b0c0419181a50307060c1938015033606ec5de9303081e092a0ebcd010b32322a0d2c351060200543b7835517c9057e0718ae2824f1b9c82280f914ae036207fc6e702be0a9401840738e1a23ca00ac015005f0d0409c90c6802b005419f9398802b0c043738a3f002a00bc08286690046094c217813f09e100be0398fb9002a00bc8c18016805f0c049cd80732732075c18f80ff004607dc21784c50f7e00bca0d93ec81ff040c07f8193036100be37381a5047a00bc013821f08aa2cd2039c3010dce106c011842f098a1efc21380730d2e1ab42be92f906aa0be415181270e55106e00a83010dce040c263842700e6106c34b44278aea2d04716412786021b9c34b86c116261ab4a0d83550af9005618086e7086a049c09f8323064e060c02a82890046005426386c30d961b2434b941b0b4e3d6c1ad884305ca0eac83992e10a0a2d02212c613054a0a8c1184127886a0c040c9813f024e03fc10a81b0850f0a344994127849a0c8a023c287224500d60238035024d107e68e83171c3110760fb867282930c7c0a4441b8d5a005a0d1c56f091100b63718fb90d5a1b442da8251005a417c0d1402d9f7215dc312863b0e1a1ab40168251204209d4073400d833a1ab4409863b0c4a01b400642e78da61abc47642a185422bc452482e6882f17e42c644159cde0ee4746441182fe23c2197cd811c8e0cbc746440f8c4a10c421c8474881b2ad4a198abc804300846f2400d8332067c9da800c880f163c2c88ab6880b3cb45138c9300750ffe1ff8a0283a7074c67043ff955e2af453f8a4710962aea1fec80719650fee0819185041d0e2e2cb824c81b3036431e882a81bf0e2c06f43f9868a329a18dc65115e90926182824881270274049427f805e0c6a10ec27f04390f2e31283ca82ab18440aa414f8dce053a097c07d025d0a168798f9d050a101c299864309620b6c12f86b71ed201e490f43f58dce29b21f8c5030bc6321a0c8c5390a76008a0c7c18f032200c2196c32d167d0fbe5938689000e1b3a1eec47b07b90fa61668eea85b3126c16c815512150f8e341868d0a4d0f76718847b1aca0cbc73c43db81ee4c0208fc11f034d0f6694491d687ab05a401a842128d90f4e31483e9238a3f14221847d1f2203fc21b80230a764f221e7c11903d64202034c28700d10f1601c869685030a0403443c19a3634240e68d0487270b3495e438d92260e9a007c55f001e19dc82e41a3a12e3d847c041a18342068a163c4c10c7a1894655902084d32d3486a90830a0d053e26d83090d2d04f6152819b06b103860a786ad0e1a20b431d86e304d2030c54a93ad01c22a942238b87058e27f4265938f03ee0dac52f813d200d09a6190814f9f7218ec38686ad0ae24a942b58a071dda2a840958a7b154a2a7426886ab029e41a41b885cb0fc627ec3e8892e829f2a742208aa114f6) (ReplayFast.packedGroup 6 0x6e00380690d9213ac08080fb0206006c1dc8460820f1c3410a81a9180502860d4925080d3001c0818215014204fc0d480fb09d613a4080807b172e19cc9e792671072176c388806881431d1462240719b66361c0e58d0080d311dc50882731406101c4c2800f13a228142ca833c800f028438680a10d8a1b2435d81910a7205e409f81af035247d400384eb020e250c0f3817d00d20a04125880f0cd211dc3df81bd05be0984213848103ae0f740388241075a1182120ca39070a2a02038cc7500e20aec70b878f1d21075e2ce840d27ae20742d0882f0e360dbc1b58f930916166c834868482fb13ac3df8135027e13a40be829305be075c13091c706b206842138267080610920ebd3250682148434b4107827e06a48fa8107264a0b7a083c00723ea06a40d784e9027e14e40c880a1020e13ac3df86c50d921aec0be829305be471c1ac81a104ce184c60f827f242905f63708220820f154427586c902f2092c334847705be06841e181071d263a7c6d28c1318ed041e08383ad1d19041e20683850b3902860bc8007035204fc29c80a10d120d5c16f40a1815207dca0d835905bd013605182de800f04fc050804d000e05e40d791f503b607940f484eb2666041c3df8e0d0322020c14682f524a204d41d28dbf02fa409459e804f0cd2318c04f83ed0d3e075c19b85a11dc5075e1b5836f0a86122424d84830916225477c417d933a10941ad83ef0cd211dc22e83ff06de0b1a083c00709d63c6c80540a1a3ea07a47dc404da3ea07a47dc91f5035e076c0f281e9037a13ac026848102fa17ac3df813f026a0b7c1cd8dbf009e09046318c7f0062100c13382930d9209cc0eb404da3ea05e40d781db03ca13ac274813f026a013430286090c0e041c31c80a1271a267420e82310d761b246df87bf0a72064411085c6809b05e427591f503d2076c0d78135027e13a40f284c3086a48549238191009a09646df83a48987107423b845d0d761efc0fb866f0bfa088412d8b5907ed062626d81890985171e5a1869707d6148427686c50525171614f90b28083189409f8ef500821a3c12480af0ca202740dc45c38dce064c0bb81fe8b7f07d40a945bb883a07dc3fc86d48b5f1b4413586cc88b311647ad45ad811e3d6a2d5c3a715b60eaa0b6c4c502d9014602886c922f9151e2a381f08ad315a429343ffa7260ffa070d39301c1004e9c980128b4f4e4c34945a3a7264bda1fcd39307f10a769c9829c8b434e4c5844125a72604922ced393148910369c9840c8b374e4c5314599a7261bea2cbd3931fed16569c9945c8b234e4c525458fa7264da22c6d393261915a69c991208acf4e4c81a4565a72640da2b1d3931ff915869c988688aaf4e4c5474553a72629ea2a6d3931511152e9c98a868a934e4c5274545a726294a2a1d393146915069c989b08a7f4e4c526453da7262a7229ad393135d14c69c98a688a5b4e4c4c84529a726266a293d3931541147e9c98a5e8a2f4e4c48b4511a72626ca286d393154914269c98ac68a0b4e4c5684503a72626ea280d393147913fe9c98a9089e34e4c4dc44e3a726295226ed3931591136e9c98aca89a74e4c55644c9a7262b5a261d393158912e69c98abc896f4e4c51844a9a726227a252d393157d12869c98ad2893b4e4c52c449ba72629da246d393132d122e9c98a6a89134e4c5374485a726276a241d39314e911fe9c98aae88f74e4c5234479a72626b2233d393156511969c98a7e889b4e4c532443da7262a52205d39315750fde9c98a0a87e74e4c4e443e7a726288a1e8d39314350e469c98a1487074e4c4c64367a72627f2195d39314590be69c98ace85cf4e4c55c42bfa72629ca153c803185a133211cc0e9200508ce4789263045108be409814f060e0afa108c3090061045e12582a680a31c3436482df022e30b440187f90ca60a345b6805f02ea0144228844d0a9615342058016822f0b7c0cf86c7022e307c16f835b061236fc15f41c583d23cc20e0c17f002d045e08b819509ae30b44018117229e4eec26641178d92045c3868a0f002d045e401865d0dca194408b8615185a2a4c9c98b37038213341a98f0283834e4c26e90bf166d045e616844d088e200c26640bba7264c3a030c7f120f606fa007c00f00c202ea007d393001e0be44f6855f0ab6278494a89e68177045c05d89bf2726003c17c86b513da0d8c10889de8177278c00782f9017607042b182b3037a08341c193eb223633745f68cfc8383278c05d82b3037a33e488d8c46822f003c17c93b11301018600782f90e1a417a007d39313da08bc4f7806113be045c4c0808913ca07144f38ef113c607044178719216a0cdc1b389cd09ba433409f852f22ea003c4f0422fa72601844ef89ed022e0d9c4e6808913ca07144f384dd0dca157c77889e1156241b4866819d0655045e04489e5038a045c4f34061811227940e289e700c24d3c4c04061811227940e289e709ba01844178719045e42fc4f0422fa72602244f281c513ce13744f690670d361ac448989cc80c302244f281c513ce27bc7e689eb00c243144f141c5a72627bc4f6855b011227940e289e31faa27ac7e6882f1efe1c644f090b5045b462c19b41c5a72627b47888f970bbe462c4f0408993de022411689e6811307144c0808913dd08b69c986a313da156c2ce878509a2)))) (q (q (q (ReplayFast.packedGroup 6 0x6040e294690a6601a420892631a56361c7258e210556238a000c1bb003601bc000841b02f6052400583af022a31446da92630562003c1c0837506fe12dc1b39331007904561d78c511a7e36d46dd82b10662003a04ac00b001e0d842a9403d803e140a00dc01b023201bc00083af18a2000c005841b02ea1af408a815302ae06f40f581ed012a32dc2b1803d034a05bc1be83770aa5069615885971b6a3d949d5403d996e0b8401e812b06c205ba08ac41b00360b7c0ba819307e9006e0378001075e2dbc62880030016106c6c583470d7a04546da82b106ce437c1ac8b5d08e6006c242829507e60cac318800e822b05240d8406f8762000202bc13f0361000600083bd0002000c20d86c91ca6160463d400188362ddc02b8c531b9200cc15780e9001637a435e86c70d92379c6f0827b0952045403780011a822d7427b87dd02d204fc6864001861a03a4157803300ae058c0d282390e4a36dc3b98000834b015c186831f034a3432037cde90d8e379c13d86c91bc2014435e80e9055e015c5b98b77001612a416f848507ce471c63e8db7062e0c3c18c8d0d02f6095c6a08b5d147e2e040c9806e84af00cc0b188ef0fba13ec3404249820203d4664421f8c264d6a077c0ef12bd04ce0d48016825f12341b58382803f007c2c640a38982028a00fc383003e0dac246401f8266150409783830a22007c09f933b1e3e11e42969189029638342784133805a04be2c686ad18b61c342a790050a820494294852d09ae204c4898225091a383464e84f0824b14d41b7898682370df41c089ca81471b8c7dc870d1c5a18945d78462805b02f43868533005902860cf90ba811718cc8cc408981162faa01bc55f0b3500361eb858a80170dbc006811b0016028401b830101121b9c051911125f242ec0988183147e4e6436480168147003c312801506021164304861305460a9415c93fb1c1a028c2d58351024a060c3389419273104963128015060204941b4866f0d8e16f2092c625005e0c04373828716da085405882750266109c0ab844481470a9415182b906021b9c99690d90af2324475785ad162500de005811b001a0dbc01b80a1801e0dcc1be83812222272a01bc00d001600dc97c800d023642ec0c2830101121b9c1b7800f014602842068a0d131e3f1c3f48a3f0ed643dc50e40a3801a0c0404486e706de1a940518125131208347638a3f142d04962ae90dc8147281409285ec806f00340058301023602241b78459052a0a8c152800f27f60ae470680a30bde20cc4188f6b0f1604bc502812513862824501824f006e1e12097c82f0e3220c43c588331ed602241b78f7f14422714833824f006f19ec01b40a3814228bc50689cb0f5628744828622801700340059323023602241b6836f13ba27544de8a3327ae3f7c417812f13a1002e08d808906da0dbc4ee897f13aa0e1c2ad800b014620bc097d18b0e324edc19b411b811200341b6836f0d5a18ec3868e2d03163e6c1cf811b025e087c10482e3035206ac39b89d5066e4f442ad88231b0634a46448cfd178e2b8210fc00d0d5a18ec3868e2d073e046c044836d06de25fc4ea820d0ab63812097c00d0d5a18ec3868e2d073e046c7cd836d06de04bc10f82c5044a0d6a10fce0d001e25fc4de89d9041a1e6a097c00d0d5a18ec3868e2d073e046c1b98f9b03160db41b7928716be3834097835b05f640a418585c90cb6003c4de89d900060ee4870412f841202241b6836f0c02275419b93d10ab64dbc411411b830604c41858601264d030e36888031781028e044836d06de27544e889dd12fe10fc1c391051efe1be43f382ec8113028c006406d8d5e178409786cc801b00341b1836f05be04fc044855b13ee1b9426b855f0396189477e806d277245d423783272296087c5b84089801a0d8c1b789ff0186316408d89f50cea4f0434c89f3066e0f4c04488f713e1046e49382de81870d8c1b782df027e00344ff858b22fa14bc26b813f13ea1a8c78485990aaa11c40f8400d86de0d8c12b800d018627c2006c36306de095c4c1820d0dc60b7c09f800d18b2156c007837f27d6046c35a88dd21964614124411b930627d4007811b028e1c346c140c381860c8212bc36f06c6095c0e5813b267a31644f9870d031617dc2ef833716ce27d212bc27306c609fc12b86ad0e1a4efc36685f706e22a7a13fc70d277e4ef454c4273a7620d8c12b9139086619e482d87bd0d3209cc09d8a9b0d5a1c3481c4273887e12d431b85cb0666121a12bc36304ae14bca03870d277a062c2fb8a9b178a2a5a12bd3bf0a5e1c349de818b15322e1455140538dce28fc299858b07ae014c057844880df437c1ab830902a60d6423991c7054a182445c82670d121804139827f0ff24734336866f0d9201bc1538357238e0c241ac82a504ad09fe0a9868904fe2a342f48665102a1b441f78c1884ff106c10a831103ee0a4a139c35706121a2486f91c718fa0a2c54540ed855a03b2130c08100f214dc14d406d9e2e0674036424194ba14ac380414b8c3e052a11ac39b0dce0d920ebc19522fa494493386bb0a8d072e21e836f13e1041e2f382350b510286250836f1449006e9fb847306b20d5c30482a5061222e2003c00700d2041c050801b09d603ec08184770d92040409f84150b360db40bec36b07ed041e0348107000d) (ReplayFast.packedGroup 6 0x60c10a824080af0fcc088932d073e138c1b98111060204640c993ed002a36fc9fd86090c2638342a281530c26182400a83012256172460f8701050e2db408080fd00ad054e1f680c10b21046608886b105b90456183821082230dac2a140019e62000207bc08f0d2d03b65bd848881d312741b5800e81c70dfc87b40db8c7a2e2201bc0370361020e041825881a710d420740b98d120892053c19f15b9029619c852f11e5024618084d51dea04fc11e84ee80c3446c030405d95b20d2c14c83f280971a8c2a5404999b20c4c3234035a6ae4344367403380361b3a012c02500162ff401a80491bd20eec73e805d012206b4019804b26a60464052858c809706b468e8eab01fa37a41868bfd033242046b580a500960932052c2c91019024602481bb027e00d202ec035027e347401280491bd20eec73e8eab037603f402e80b90fed01767558035037a00940248de9077639f4146830d0102012c6b581ed0229012e56185831d4210d42148ea709f23a6a024c04903ba3aba024c025006a06a40808f3105a23ec41914035809206a401a4049804a37a41dd8e7d051a423401ac2df0067347401291c7006600d473e83bb062637a40d5802500164b4c9758484806b009401991c700160a3411d841f090a4bac07e8091260218940848a568067431c8889419030500960248003006a31e40748033004a30746f4801b1d4e05fc5fe8f31141e03d4750851919c2057c399872f0e721cc439d87b31d5e012c24081d300ba0f5420b8d1d1ad60444946405d97fa09ec1368eb11c6a16e42878b530fc1012e210800301d200cc8ae82f1097e105c2da845f1b050126001803518f20abc0128c1d1bd2085475781bd18f200cc00d8ea702fe000c0ee81e703c6369c28c8ce10cc235ac0b7816305e20adc11c841310a900d60128c1d1bd2006c753817f000603ec05f81bd035e06ac68e8da702d20bcc3a3873b1d5e079c0f18ce11ad6038c90882f1056e0a0c01a4025814e39f2010c8a924521ad426f40058042012400280f3009642048cf821906ca26d4015802505721b8c16d847517ed012e0248005004226d4024800500420fa407982db01a60eca010c04901e607d401082cd00960ef48d1404b8092008416680f303ea077c6f283af1b9d008600280f303ea077c0f58049197e22a401081c527ee405412f40218092001407981f503be012c74c8bf724fa01740104049800a03cc052804903be446a024c0a5009203cc6e180db03ea09cc71940db8092370c00280a51dd6036c7118025009203cc84080f6814b012407980a503ea38cc0ef83b11b85029600280f3014a034e1249350814b01240528e33177200146e183b71c96388c32f82d2814b012407982cf1c4603b46e18235009203b46e182cf014a388a002c04920d60014069815301a2070c71982cf1c460734052c049177203cc1df80a51c55073602480d301da370a0e1c1cd0a2e070c48641cd86f2158442f81c38092156c72341538092034c079815304ae370a0a9c04901a6054c71981cd1b3a00140e1820b038a0ddc09d88468417070c428813b0389054e07981f5000a0e8a069c0f302a60b6c069415382a604ec0a980d101e6077c002804b038a3a646f284971d3e160c7544153800a012c0a98e99041648a423a420b809603cc8cf911d04163a0a0a9c0f302a6467c88e815b0056097e51483b282a7127c24b90a902a600ac51491cb01da0eca0a9c49f092e42a407990c32102054c03f8265059a0eca002c1cd01e6001406880cf053e097c16d93f706ba0c249ae803108021fea12fc005053e192c06780d1039a03cc024804b1c76125c12f93f706ba0c2415e935c84bf001402482cf1c4603b46e180f3009208d611a80f7877e38aa076ca8501e50016079827101a62a1400240d383ea03b40698027004a113c133828502b503b603d807904be00ac2df400581e609c40fa92030dce0734024804b1c76318424b827f00f601e407b8e2306ca01246ce80f3000a38ac0a9802b0222344414580ed1c1d0a2e863823a84ff01247208dc301e607d40258e3b01a600946ed85851c8909c6079804904ae09c47198dc304e70edc1da8e2307b638aa138c1cd04e203cc86f835484e303dc99f425781ea077c0698249804a430a105c3b51bdd07360e680f303d60464171820b1bb608da105c0f303d60b8c024804b1c760f3c1c985d0839b03cc0f582e30092012c24b88251c760b3416d83cf076507163be81c511be0e3c47e41c58efa0e541c4891c818303049c141b1889a156424441a5834a4c8c29f41a589b6069424583010a961a9431a82b30b4e20cc7b581931b7e0f449fd888d1c1a13720d2c36b07a105d66b5916f1a39055e31e84c517121dba08ac22b0416018a036cdb3039a361a02aceaf1a0207446c3401b803601b4081843500aa0454364824d0582055a08dc11b001d055e97982de822b4614036406f9fca19ca036c6c90d9619cc0808539017101a6177859c80cb040c124401b8d92006c2e0818100de0714a348217022a055c0ba80690d9609340418435086210ac1d2806d15da0acc6698e4b1a02361c6958ee916ae3b6c767827102ba01920bac01b00de0714a34838a82af01bc0e28fb8817702ec2864115a5f24fb4a0c82c080df040408186cb0ce5006e364801b03021fe4001401b9006)) (q (ReplayFast.packedGroup 6 0x88a014c19326461b9c01484cd12ce016c1a68b34808f109c8198215008e04460fb8b1e81c3109c0c993230d921b0c365801b01fa19cc9b585c3054e47b431280e108f902a60548b8b15e62452087d3230a724c140c980ed0d120c245c58966808f064c109821503ee506c1ad402ba5a6011c5da802b0a2503b60c9835681c306cc275822a817b0d7c28640b981da28da044cdab1bf232040448d24803f467400f40618016038425c8061017a280a030c00b01c212e400e84670172004c030845503963ee40c58e2d0e1a0b9c34e844d030600bc00a893f021d02e600580e1097202e445281ca8173002c07084b90276002c07084b90e1a002c23f80e1097213dc37184650d5a4a9423d871f081600ec70685db01721a5c36684d924a5043e0988a5d264d03f600a80fc81e30e1c00940ed870a015a074c19327ee4cb40d0887906b1038600583f701c20d840e540e188ca4f6441a876910663dac07483010dce119437980e108f64be400990bb041a06141cb8a3f1405038623286a5111a038438d40e982fa1132070c2451c1a102a06fc00b006300c407640dd8016126c1b584b681b3002c07440cb806e0dac2d040ab8c761c343568a06814b1b1c2f18324801311c400440a380264af4035409b870e0dfc27f406180c200747dc802d0aed026631291930251018600e8fb90e1a38b4007800b0a9a02640308e0d0102038416593d106d6060c24e40999f7215b401f8e2d0e1a00742a584650a9a155c03080dd02960e7428040818bb600ec24a8672807f3ee42b9856d0e1a00fc051812880c3018409d905f1c5a0d141d180a30026280c1b1854b01be0f42030c06106c2003a036c0cb0bd2092a030c4d10276004c0c38e2d06e60bfc87787890f9e43e405290d680630dac1f34029813648fc04c8b34803b1ab40c5801c80434c0c0d9401d809a04fc3ef84d703e2499c26b86e30d2e0c0c00e870d033a135c31d882d0e0615ac3718697060a0c0c489803107be04fc1d18131163e093417b8111037500769fc813f22fa1b2c19440118022004a002c74f024200740098d671b4a043c10380050042006c0038e7b1a3600a474f8eaf0d8a3ab4211827d003639ec6b3853922de1ca464880f10502395a014c0071a36006c73d8d67086a45bc64882810772395a010c01d0026081c6b38da5021e3aa4752846b1d4a008474c8fed24f100860b19223083213e43eb401d804206f4008c01d00220482010c1bd0242007407a91f5042e020401081791d5230cc6b383c101563a64014857f1d3d004600880f500da47d410b808102f2018433286b90bc6176c326865702c21a3406c82a126a2059c09784f482cf149424f84e082c303d4726877b01b20a849a884ed025f363c2538c250791018607a821702f2020479891f500264c841e0816700c20584097847482cf03d479891f522f213b20b0cd67002630cc03080ab1d31004607a806d23ea411410b8f310102198c32e865122f22bac09386151c9a035416b802908ea12046488e331d320044756406d802601b4757415f8cba049a0aacbdd0025054e8228b96825f0d7430486130b8a0a7c0aa84a6824b004c2bc806b80d62dd204dc09b092648fa089c48905f2167c1f340b78ce6176c2f593cf0d962e5c62f91f5000e02dc8df83cd27060fc463481131f7215dc0cf82de822715f45b2809784b6168420a40598afa025c0f7811303060d3c1218059045208c2089c0971fc6069a077d0770d9229c2067c12517f2375a035c70717dd0006067801500d6004c067839b098e000426293010c7a496c077801b0b82083c2d884ec81df13040358013019e064c0ff80c7000213040358013019e131c0c981ff019a18f41cd930124b646b424b803b21a2325408994170b423b92067c16d05bd01ae0b681bd0002283c07581bd00023cdc507806b0d621b0c00b406b837a000479b83a7226618f436b865524b60eac24991ad192a033c26080c701de125c507806b029e1b3411884eb036501ae36b80c701de283c5f186cd00cf019c0dd40018d92000437386110dc60f8c1d3913b074a183c214866902da4dc41418f3d031a1fcc201825d031d000636486c70e1a130432886690cba1314263800100d60e9489d8615043e112c2478855043a05ec1ec84f480d70004262816d0cba194438686bd0d921b1c309806b074e0e9416a8f2909c2326c359406b825e01ac090c1bf0402004a035c12f00021974328870d0d7a1b240288a61040a125c29280168003131c33484c10d7a01ac09080f7069a0d4c0978201000101ae36486bd0ca21974035816d0e1a1854227844b022a1a5c0e0844b089e0454119803880d744a4292806b05d504be26384c502fe21545078669269205b420884c10e1a0144090825b02361684754412582d605840b38d4b2106343a08ccea919f207446c04111a71e1bdc33940ef8cb20b62050c17703f9024626b917d24a2499c56e850b03e100f600a813103523d6c86386c7183d004e0058012803f135c07740138b32004c09786e70121004e2948599014200f41c086a5003e15040888efd0a221344009848d0602046409293e107c1046637389950732133c0478a7d186904468bb8578814311e42cc8529003e00f4009848d014242ec288818504a901861e392450da50066030801880af002c02b40fda7da) (ReplayFast.packedGroup 6 0x132c234807e805b14ec2998063042a0164003818d00ce1072001c5a50006018c1098215083a01d40fb8081005a01640c88011000e019e58382de805b43342dd4003800617a429c842f165a13b2001c01d0b4a159403081bd23a2133410a810501f208ac29980111dca10342ac855f00ce00b425293911882000c6458d010c6620cc1548f7681032b0400d8b2c805b0074030840d06f600b203fc01d07f90086229844700424daa03dc01d074d01e600e9315008501ce00e80a680d302e407840498022064c10d403580ee178c63e937c805b157c2ac850c803b007401a80490059019e2af85590a1101267dc85710069011e2838a5b023d00d6716863b0e1a1ab47dc804900d2011c05581f903f607cc039813f0a7614e401a8061036602c412381f7271d00d6386813b0d5a14e401a8e0d133a14ec09f80ab037a007422b807b097612f40338079048e06ca03cc4b316620c3433980790d962f2413c8b2905d101ee38686ad08ae14e401a853b027e14bc186801d00ce161c3f78f9300f606cc8e886730d962ea203dc09f048e02246928d7d20d22b0a033c0670366091c0014035806a174c5d2803a80f319cc2ed93570d962de2039c70d00921ab407380470156062c09f831d00d7132c257404780d2012402383a280d301247dc86ad0e1a18ec00e83a10aee01a407386cd00f201b2034c01d0e1a3ee41a4857680931c34024900505bd0126024870d02761ab400e83a30052004406140499f72007421382de808f1c3400e839d0052004418093d1026223cc160835a808b00a4180813127e100de0818036807f12dc17784e2806f0044014821702f23cc4566802900223cc410b81790cc62bda014c0110052109c7dc80168053004401480370af208da01bc6ad0e1a062c01f80730d9a060c4018c2d04060c72014c0110dce131426380291f721ab43868e2d03164014039849104ee1b3412891ad21a2193c64a82a5069a0f12014c013002215e401480370cd2199c36a919f000201aa01bc0290af200dc022800114e1011631e86e707562d340ac815b053e0b94357807f169d00de2bc8013024a3eac0e440298af20044373815f024e195432c86d5233e00042164011805200dc71680450a7614e486a8579002201240928069008e057c21640698496028a023c6e7029a031c030863d06d2011c22e4045806e00a43738193008a03b434481770d1214ec29c8059192e07f40648b8b0839016610a801b0221011601b819327ee00a437386bb029e05dc022800709d609ba022c029006e064c9fb86bb029e01a402c804480d3013c31284c1236a03fa02cc5390dce1aec0c9803704c61a5c0148215032618f43738c1717a606e2022c6bb03261b9c0d980c7014100de01480590d76011401b8060808b1b9c4ca834d01ed00de02c86c9273200dc45283730089016601b88a526460dcc01480fd01320184022c0df01ba002c23681a4806f00a437380370e1a1b14364812d0af205340228181009346147f29265167101162bc8013008a0124615939901950126030815f0a46031c61e85d708b901160308579002608fc0af80c7171a13ac22e4037802600a437380370306011426284c1009215e495784950d5a062c802803b21aa00d422d8c9500b22c52033c0690b4101660cd80390d4d012601480451f72131401b853b21aa016c0009032808b00a431e80451f72036c29d83ab00da0122023c63d026e00ec0974045806e00a42bc803f008e18f447d80c7177e018486a801315de066c0d693030089011e2bc86ad006e1b9c0db834f00cd00de0148181230a001c01b8fe524ca011604083cd132500de014802b80ca47d2014c029002600ac29d90d5084e011402380591fca02fc10b801b230a49940038673279e2e5c9cc9191237e00dc6394059805200ac2138045008e43540aa40479f721b9c0cb8351008e2c6494b8bcd20ea299c16d81530ce64f3c03d8e0d0d7e143c02c404786a23ee486a85390a76004c023818300b62c3c1d5863f05ca498c1dc8cd880b7092c1d54049849619ca022c4271f7200a486a853b0056004c008804500d6011e7f29185016d011601490d5084e3ee4008802b00264a5c0e3402b884e1b9c014812d0d921b14009853b273200ac0228fe523ea46149328c55237e032c08c40458e1a0484077812480571b249cc85390a761c3421386e7005204b435d80130056033c02283ab0d2e092c1e58be301962e0a022c5390dce04b407986c90d8a004c04784d909d2139c0428409037603bc18d8cd915be191c072804904fa0ad4594402b8a761b24362870d1fca47d48c28c55237e49948c2853b017e3f941d58343012d00a629786e7264622940c98057084e00a429c840500561aec364865f0cd2194c0bb814f273211141048215176a001c64a805b122201142c4803780c20c5401b40458fda3bdc9eb80dc805700a499184051c1a267429c9305084e064c37380fd021e02a434486870d7e00ac64a835b0c02182415292b1044604d4091946b036900a629c80e1084e29c437380e10a76011c35d81930052021434b4029800e063410a86bb029e1b9c0bb86c5084e0c1c014805b060e1a540a79399084e4c8c02b8193037a1b9c1a28ae500763db41498221008a021c09482ef1b4234546ad815d021904a600785a1065d016e312936515ca))) (q (q (ReplayFast.packedGroup 6 0x406c2f5818d095d0096006801b00e20094010852f045616dc0039287098a460c1fd81790871008600d8021004a004c106802b00e200fc6ff8055042e05e42c540558c7a01f4263810101ea03ec769836920422edc4fc8060807f14cc038402b9dc200ac7044021804200fc2998ee0804300840008044807f0004010803f0ade011605f82de807f006c01ec00d00e900ce04093230125008600080150042006c27b80750066018422184c1002a1a8c00086f910621f4401e84d109fa0fb404b93dc807b3ef4810828f0982189431e84890dae1c244ca8275166602f2019c01b002a00cc236800101bd00ce00a8001004301a499182de800300040c18033007a008435880450da20ce400a803f0dae025409f8a3f0d4a4f6466a82fb066a20c2022c533007900fe2b7853302ae0a6c263876e807b006c03a80330042000401f85e3007900fe00d8033000201d40c18fbd0106018201ec63d037a060c2f4803d0d9605b412690ad019201ac5db403d8bb604fc0e7803d0d0e1afc866403d8c7a1b5c803806d15e602141968174806700040c18080804300040c1801500260e1c106807b1bd100060108001006605fc0c086d48067460c037402580ce000a000c02100360854109800100ea1ac401982528003006c010801509023ef4030802500024cb405d400183b60002012c1bd0ab23b940f381dd03c607a467e8db11b063aac046837b070a239c8d480c48043006c0108015007a004c1c3803f008a3abc038802516d614745428992804b009400986fd094603d49328f3119a101160108045042e3f9403280f5132601c428d85150161011609c884e807f005401e8013070e4a1c00d8021086e09ac0b98139218e01ec0128eaf09321bf201ec215042607da010c00300ea019c130821503ed006e00a800d003646745ff801300e60e1c03d80248037003426b86e50006010c04388410bfe181c2298451003600842f485e307d6428c2798839027e045416f40218daa14e4958401b801a000c04388410c0e17fc0ca8043007a45f400d8020807b30b4153803f2561008609f917d0d96008201bc3ed0722022c030401d803a00b60058014803b0074362802d027e3ec4052402d803a0c0c00e86c71de9007635c85db0bd2178c36286650cc6193432b85c9003a46440058567005a18b43508fcd106620d47b58fd70ed21ff42d983ed048a00dc16f8c9506d60914005829d0dce295c5788109079200e42764037890a0afc30c803d006e0d8428f403d80d2150c77d82c30876110405a84ab0a6100de991829f26e6004c04d849d016a08340ea8141028e3e04245402d8016120c005802c804f009c034402d86d60caa00ec00b003a1412013d3230025007608991970fe90056016803d008a1efc03b802d00c60154991819300be00748c482971c1a00dc44686310f02009c7bc814527da005486f80b91b1e182430980c080ab1b9c02285e300ee188402a8c07147e486c180909e80ab0164009804500c6462c0398029014201c488e91ae807b0d8402a402f802a00bc014808f1fca01c401e805a808b0264065802d06c201541809399067e4e6c8a592e3238e064c0cf80448133249c065407580ea000a00fc01f0085012e352804a8003084c10a81f703ca07840f480030c7a000464684ac8107002c04c856908da02ea027c1d903ce077c0f2800501064c8c05480930ab6013a049c069014d013e0ef81e703b207940028083264602a40f381e526460854049809f009e018204fca83184a0f1c0d0404f83ce077c0ec81e5042a082422b86790fde1624297804e812704f406b408383be079c0ec81e5000a002c040c5630146015201fc6c70d960a442f48003095e0634043400780060194115400180021d3c00392510022131c10984c5031a13040f2803f09e6131c0fb868d01021974041803901260212041c083010900fe31e85b10c423e6497e80b303710006262818d0426131c260874f03ee013c00081e50daa45e436984ef0cba13b435781351b1e00fa027c21303ee081c00280d1013e4cb406380ab06ae03a499092410ff2096a01fc63d0b6212c4083804e803b007401f4043803a010a00fc01d003d032e00e80dc8137007404d4091803a0242061c01d15b902fe00e81a4817300740c440b7803a04ca058c01d071902ae00e811a8153007451d40a7803a168a051c01d07f1005e00e801681430074206409f803a201a04cc01d0b2d025e00e8900811f007485d4089803a42e2043c01d0af9021600e83a480ff00741d44075803a15d2038c01d0af1019e00e857a80c7007427f405f803a138a02cc01d09b5015600e84d2806f0074264402d803a12da013c01d0935000e00180130dae009c031822b086a035401690d501d500b602c80278006009c0168a0f230a40ba016c0270a6616da013c02d00061b5c0138173234e19cc08e85b6804f0074001802d004e016c507803700a9016e2db801d0022006c02ac3a71809009e0018143004e4d4402a40598a6608aa02ac01d002601548678070805b003400e800300261b5c134802d0456018c0e3853b086a016a016cfe522860b440bc8af6800700740018625005a08ac109821504a601d40fb86890a0e2b9c36a81af02e204cc0a483e500be096c23482c102360d6c1d28004805b000c27286250a6614ec0698011005a) (ReplayFast.packedGroup 4 0x7c2a4801909490086009812b003214f200fc007005a002c008801500260e1c00b806100e2246c2c78fad105e1e548c5807f030e36945a582df22960bec02e4017805a001c008801500260e1c041401580220b7c0058033003604fc008802d0016000400a806100821b2419f8017278e063200dc011000e002c05d40158fd611b43f383d120d20d842934011805a005400880570c6a002c05f8007001a012c37c88331ed6012400d87c306d6036400ec245049e3834241401b87ce003c242846d09a2164c1168060802b4c8c008c007000200a49438011003a00bc08586d32642022405b8506801b0e1c0134007801a0184372800109ae010c00f807922ee30ec4ca853b0a72001c0578227022d003602684d7000200342af86e5005a075c09f917d0122004c2978007033a06641818bf300762074784400d801a01340008051273215a2006c00100a201349cc804d005a00040409107106a1da40eb80c3002606140718094800f1aec34b40038ade1d3c0a881a308021b9c51f8115060e0a94066844f01fe2cd496040018016006c01080250002000c297822b0b6e001c10984c50b5e07dc0118ae70daa0a2402780770b61000600d803d001a01840128001003615bc00a8033008a11b4018400d804a0084297801b0c4a003403a8fbd0982)) (q (ReplayFast.packedGroup 2 0xbf47f08ba30282000c2998053006e3e02006c009001a00b2008c00500121ac4117400985be001e49380058022005403d8007002a01c4016801100260e1c5fb801b002e18fc754855900c2189416f813f02ca00145a58b51013a011c01c8008802f001c00a807100260044005802d00fe005c030891b0042) (q (ReplayFast.packedGroup 1 0xd40564001800a0024358802d05ba4c8c02b8001093a1214352801d0e350006000802d000a0024008800d2646015c31a86b106d60f9c00787eb0676) (ReplayFast.packedGroup 0 0xb000e000400280090dce14cc0298a3f060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28620 : (runProg 6 (evenMask 217) (s28620,get4 s28620 0) p28620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28620 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,(R Z5127 u86 86),Z754,Z754⟩,⟨Z1802,(R Z6614 u110 110),Z1802,Z1802⟩,⟨(R u117 Z2741 117),(R (R Z7483 u47 47) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4142 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R Z5453 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,(R Z6873 u64 64),Z1977,Z1977⟩,⟨(R u57 Z2929 57),(R Z7708 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4374,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),Z6042,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2214 u47 47),(R (R Z7035 u47 47) u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3256⟩,⟨⟨(R u68 Z590 68),(R (R Z4906 u86 86) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1560 32),(R Z6334 u110 110),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u48 Z2467 48),(R (R Z7287 u47 47) u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5167 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),Z6666,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7565 u47 47) u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z225,(R Z4184 u86 86),Z225,Z225⟩,⟨(R u117 Z1065 117),Z5557,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2018,(R Z6913 u110 110),Z2018,Z2018⟩,⟨(R u57 Z3010 57),(R Z7786 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4472,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6110,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2235,(R Z7157 u64 64),Z2235,Z2235⟩,Z3341⟩,⟨⟨Z637,Z4970,Z637,Z637⟩,⟨Z1599,(R Z6398 u64 64),Z1599,Z1599⟩,⟨Z2585,(R Z7340 u47 47),Z2585,Z2585⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3971,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z915 u86 86),Z5233,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1885 53),(R (R Z6705 u47 47) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),(R Z7620 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z304,Z4252,Z304,Z304⟩,⟨Z1151,Z5741,Z1151,Z1151⟩,⟨(R u120 Z2059 120),(R Z6942 u110 110),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u124 Z3087 124),(R Z7819 u110 110),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z493,Z4548,Z493,Z493⟩,⟨(R u124 Z1436 124),Z6190,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2318 u47 47),Z7193,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3386⟩,⟨⟨Z707,(R Z5059 u86 86),Z707,Z707⟩,⟨(R (R u32 Z1631 32) u64 64),Z6450,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2661,(R Z7419 u110 110),Z2661,Z2661⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4092,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z966,Z5339,Z966,Z966⟩,⟨Z1942,(R Z6815 u47 47),Z1942,Z1942⟩,⟨(R u120 Z2901 120),(R Z7670 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4316 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1176,Z5970,Z1176,Z1176⟩,⟨(R u121 Z2125 121),(R Z7008 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7847 u47 47) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4644,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z6278 u110 110),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2438,(R Z7245 u47 47),Z2438,Z2438⟩,Z3443⟩,⟨⟨Z737,(R (R Z5090 u86 86) u91 91),Z737,Z737⟩,⟨(R u106 Z1743 106),(R Z6518 u110 110),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2700 124),Z7456,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z5133 u86 86),Z758,Z758⟩,⟨Z1813,Z6630,Z1813,Z1813⟩,⟨(R u117 Z2745 117),(R (R Z7487 u47 47) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4148 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R Z5486 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1999 u47 47),(R (R Z6880 u64 64) u110 110),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7722 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,Z4388,Z387,Z387⟩,⟨(R u121 Z1280 121),Z6058,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z7065 u47 47),Z2220,Z2220⟩,(R u124 Z3291 124)⟩,⟨⟨Z619,(R Z4913 u86 86),Z619,Z619⟩,⟨Z1564,(R Z6346 u64 64),Z1564,Z1564⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z7294,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z5181 u86 86),Z859,Z859⟩,⟨(R u68 Z1851 68),(R Z6678 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2785 117),(R Z7584 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,(R Z4195 u91 91),Z251,Z251⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨Z2025,Z6923,Z2025,Z2025⟩,⟨(R u57 Z3014 57),(R (R Z7791 u47 47) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4491,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6126,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2239,(R (R Z7169 u64 64) u110 110),Z2239,Z2239⟩,Z3355⟩,⟨⟨(R u78 Z679 78),Z4978,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1603 u96 96),Z6414,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2608 u122 122),(R Z7379 u110 110),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4056,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z926,Z5263,Z926,Z926⟩,⟨(R u117 Z1907 117),(R Z6712 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),(R (R Z7629 u64 64) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z316,Z4272,Z316,Z316⟩,⟨Z1158,Z5809,Z1158,Z1158⟩,⟨(R u120 Z2068 120),(R Z6956 u47 47),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3097 124),(R (R Z7827 u47 47) u110 110),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z514,Z4592,Z514,Z514⟩,⟨(R u30 Z1452 30),Z6214,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2334,(R Z7198 u110 110),Z2334,Z2334⟩,Z3413⟩,⟨⟨Z713,(R Z5071 u86 86),Z713,Z713⟩,⟨(R u65 Z1692 65),Z6474,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z7425,Z2666,Z2666⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4115,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z970,Z5371,Z970,Z970⟩,⟨Z1951,(R Z6826 u47 47),Z1951,Z1951⟩,⟨(R u120 Z2905 120),(R Z7677 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4328 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1180,Z5986,Z1180,Z1180⟩,⟨(R u106 Z2166 106),(R Z7018 u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3158,(R (R Z7852 u47 47) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z561 4),Z4676,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1509 30),Z6294,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2442,Z7263,Z2442,Z2442⟩,Z3465⟩,⟨⟨Z741,(R (R Z5096 u86 86) u91 91),Z741,Z741⟩,⟨(R u106 Z1755 106),(R Z6530 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7460 u64 64),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5142 u86 86),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1817,(R Z6644 u47 47),Z1817,Z1817⟩,⟨(R u117 Z2750 117),(R Z7509 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4166 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),(R Z5508 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2005,Z6901,Z2005,Z2005⟩,⟨(R u121 Z2942 121),(R Z7772 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1299 30),Z6082,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2224,(R Z7104 u47 47),Z2224,Z2224⟩,Z3317⟩,⟨⟨(R u78 Z627 78),Z4935,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1569,Z6358,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7300,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,(R Z5192 u86 86),Z887,Z887⟩,⟨(R u68 Z1859 68),(R Z6688 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z7601 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4200,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u30 Z1093 30),Z5678,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2029,(R Z6929 u47 47),Z2029,Z2029⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7796 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u106 Z470 106),Z4508,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1358,(R Z6154 u110 110),Z1358,Z1358⟩,⟨(R (R Z2266 u42 42) u60 60),Z7180,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3373⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5027,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6426,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2634,(R (R Z7394 u64 64) u110 110),Z2634,Z2634⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4067,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z938,Z5291,Z938,Z938⟩,⟨(R u117 Z1914 117),Z6781,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2893 120),(R Z7642 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z327,Z4292,Z327,Z327⟩,⟨Z1164,Z5830,Z1164,Z1164⟩,⟨(R u57 Z2095 57),Z6973,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7834 u47 47),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z532,Z4614,Z532,Z532⟩,⟨Z1487,Z6226,Z1487,Z1487⟩,⟨(R Z2344 u110 110),(R Z7212 u47 47),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3420⟩,⟨⟨Z722,(R Z5076 u86 86),Z722,Z722⟩,⟨Z1712,(R Z6489 u64 64),Z1712,Z1712⟩,⟨(R Z2690 u60 60),(R Z7433 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4122 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),Z5403,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,(R Z6835 u110 110),Z1966,Z1966⟩,⟨(R u120 Z2909 120),(R (R Z7684 u64 64) u110 110),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4346 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1187 32),Z6006,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7024 u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨⟨(R u68 Z574 68),Z4692,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1518 30),Z6306,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2446,Z7273,Z2446,Z2446⟩,Z3493⟩,⟨⟨Z746,(R Z5103 u86 86),Z746,Z746⟩,⟨Z1771,Z6578,Z1771,Z1771⟩,⟨(R u53 Z2728 53),(R Z7473 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z5159 u86 86),Z811,Z811⟩,⟨(R u4 Z1827 4),Z6654,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R Z7538 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4171 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1032 53),Z5534,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2012,Z6908,Z2012,Z2012⟩,⟨(R u57 Z2951 57),(R Z7779 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1306 30),(R Z6098 u64 64),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2230,(R Z7127 u64 64),Z2230,Z2230⟩,Z3331⟩,⟨⟨(R u78 Z632 78),(R Z4952 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1573,Z6378,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7305,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3915 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z905,(R Z5210 u91 91),Z905,Z905⟩,⟨(R u68 Z1864 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7614 u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z296,Z4246,Z296,Z296⟩,⟨Z1135,Z5696,Z1135,Z1135⟩,⟨(R u48 Z2039 48),Z6937,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u124 Z3083 124),(R Z7807 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4524,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1394,Z6170,Z1394,Z1394⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7187 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3380⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5049,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z6440 u47 47),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2649,(R Z7408 u47 47),Z2649,Z2649⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4080,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z944,(R Z5325 u91 91),Z944,Z944⟩,⟨Z1933,Z6800,Z1933,Z1933⟩,⟨(R u120 Z2897 120),(R Z7659 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z332,Z4310,Z332,Z332⟩,⟨Z1169,Z5954,Z1169,Z1169⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6989 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7840 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4626,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1497 u94 94),Z6238,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2350 48),Z7229,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3427⟩,⟨⟨Z733,(R Z5083 u86 86),Z733,Z733⟩,⟨Z1735,Z6498,Z1735,Z1735⟩,⟨(R u124 Z2694 124),(R Z7443 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4130 u86 86) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R Z5420 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,(R Z6855 u64 64),Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z7701 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4364 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6022,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2198,(R (R Z7031 u47 47) u110 110),Z2198,Z2198⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z583 68),Z4708,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1556 32),Z6318,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2450 u112 112),(R Z7279 u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3501⟩,⟨⟨Z750,(R Z5109 u86 86),Z750,Z750⟩,⟨Z1787,Z6594,Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R Z7478 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z755,(R Z5129 u86 86),Z755,Z755⟩,⟨Z1803,(R Z6618 u47 47),Z1803,Z1803⟩,⟨(R u117 Z2742 117),(R Z7484 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4143 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),(R Z5462 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,(R Z6877 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2935 121),(R Z7715 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4376,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),Z6046,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),(R Z7036 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3258⟩,⟨⟨(R u68 Z592 68),(R Z4907 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1561 32),(R Z6338 u47 47),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 Z2469 48),(R (R Z7289 u64 64) u110 110),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5170 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),(R Z6670 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7575 u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z228,(R Z4186 u86 86),Z228,Z228⟩,⟨(R u117 Z1067 117),Z5560,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,(R Z6914 u47 47),Z2021,Z2021⟩,⟨(R u57 Z3011 57),(R Z7787 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,Z4478,Z436,Z436⟩,⟨(R (R Z1337 u94 94) u122 122),Z6114,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2236,(R Z7160 u47 47),Z2236,Z2236⟩,Z3351⟩,⟨⟨Z639,Z4971,Z639,Z639⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6400 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2602,(R Z7342 u64 64),Z2602,Z2602⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z4050 u86 86),Z88,Z88⟩,⟨(R Z916 u86 86),Z5234,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1900 117),(R (R Z6706 u47 47) u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2844 117),(R Z7622 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z306,(R Z4256 u91 91),Z306,Z306⟩,⟨Z1153,Z5745,Z1153,Z1153⟩,⟨Z2060,(R Z6943 u47 47),Z2060,Z2060⟩,⟨(R u124 Z3088 124),(R Z7820 u47 47),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z499,Z4550,Z499,Z499⟩,⟨(R (R Z1441 u91 91) u96 96),Z6202,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2319 u47 47),Z7194,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3388⟩,⟨⟨Z708,(R Z5061 u86 86),Z708,Z708⟩,⟨Z1659,Z6462,Z1659,Z1659⟩,⟨Z2662,(R Z7420 u47 47),Z2662,Z2662⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4100,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z967 u91 91),Z5355,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1944,Z6821,Z1944,Z1944⟩,⟨(R u120 Z2902 120),(R Z7672 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4322 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1177,Z5974,Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z7012 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7849 u47 47) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4646,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z6282 u47 47),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2439,(R Z7247 u64 64),Z2439,Z2439⟩,Z3445⟩,⟨⟨Z738,(R (R Z5091 u86 86) u91 91),Z738,Z738⟩,⟨(R u106 Z1746 106),(R Z6522 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7457 u110 110),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u48 Z765 48),(R Z5136 u86 86),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1814,Z6634,Z1814,Z1814⟩,⟨(R u117 Z2747 117),Z7490,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4156 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),(R Z5487 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2001 u47 47),(R (R Z6882 u47 47) u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2939 121),(R Z7723 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z6070,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,(R Z7067 u64 64),Z2221,Z2221⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z620 u14 14),(R Z4915 u86 86),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1565,(R Z6348 u64 64),Z1565,Z1565⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z7295,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5182 u86 86),Z864,Z864⟩,⟨(R u68 Z1853 68),(R Z6680 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),(R Z7585 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4196 u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u30 Z1087 30),Z5579,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2026,Z6924,Z2026,Z2026⟩,⟨(R u57 Z3015 57),(R (R Z7793 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4492,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1346,Z6138,Z1346,Z1346⟩,⟨Z2240,(R (R Z7171 u47 47) u64 64),Z2240,Z2240⟩,Z3357⟩,⟨⟨(R u78 Z680 78),Z4994,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6416,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2611 u122 122),(R Z7387 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4060,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z928,Z5266,Z928,Z928⟩,⟨(R u117 Z1909 117),(R Z6730 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),(R (R Z7631 u47 47) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z317,Z4280,Z317,Z317⟩,⟨Z1160,Z5816,Z1160,Z1160⟩,⟨(R u120 Z2072 120),(R Z6958 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3098 124),(R (R Z7829 u64 64) u110 110),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z515,Z4598,Z515,Z515⟩,⟨Z1473,(R Z6218 u110 110),Z1473,Z1473⟩,⟨Z2336,(R Z7199 u47 47),Z2336,Z2336⟩,Z3415⟩,⟨⟨Z716,(R Z5072 u86 86),Z716,Z716⟩,⟨(R u65 Z1698 65),(R Z6478 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z7429,Z2669,Z2669⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4116,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),Z5388,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R Z6828 u64 64),Z1954,Z1954⟩,⟨(R u120 Z2906 120),(R Z7678 u110 110),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4334 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1181,Z5994,Z1181,Z1181⟩,⟨(R u106 Z2177 106),(R Z7019 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z563 4),Z4686,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6298,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2443,(R Z7264 u64 64),Z2443,Z2443⟩,Z3467⟩,⟨⟨Z742,(R (R Z5097 u86 86) u91 91),Z742,Z742⟩,⟨Z1761,(R Z6532 u64 64),Z1761,Z1761⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7464 u110 110),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z785 78),(R Z5143 u86 86),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1818,Z6646,Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z7511 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4167 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1018,Z5523,Z1018,Z1018⟩,⟨Z2007,Z6902,Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z7773 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4404,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1300 30),(R Z6086 u110 110),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2225,(R Z7106 u64 64),Z2225,Z2225⟩,Z3319⟩,⟨⟨(R u78 Z628 78),Z4936,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1570,Z6366,Z1570,Z1570⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7301,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,(R Z5193 u91 91),Z888,Z888⟩,⟨(R u68 Z1860 68),(R (R Z6690 u47 47) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z7602 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4212,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1129,Z5685,Z1129,Z1129⟩,⟨Z2030,(R Z6931 u64 64),Z2030,Z2030⟩,⟨(R u121 Z3036 121),Z7797,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4510,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,(R Z6158 u47 47),Z1363,Z1363⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7181,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3375⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5034,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1611 32),Z6430,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,(R (R Z7396 u47 47) u64 64),Z2635,Z2635⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4068,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z940,Z5305,Z940,Z940⟩,⟨(R u117 Z1917 117),Z6784,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2894 120),Z7655,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z328,Z4296,Z328,Z328⟩,⟨Z1165,Z5837,Z1165,Z1165⟩,⟨(R u57 Z2099 57),(R Z6978 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7836 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4616,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1490,(R Z6230 u64 64),Z1490,Z1490⟩,⟨(R Z2345 u110 110),(R Z7223 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3422⟩,⟨⟨(R Z728 u47 47),(R Z5077 u86 86),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1715,(R Z6490 u64 64),Z1715,Z1715⟩,⟨(R (R Z2691 u56 56) u60 60),Z7435,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4124 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),Z5406,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1969,(R Z6836 u47 47),Z1969,Z1969⟩,⟨(R u120 Z2910 120),(R Z7685 u47 47),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4350 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),Z6010,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7026 u64 64),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3211⟩,⟨⟨(R u68 Z577 68),Z4702,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,Z6313,Z1553,Z1553⟩,⟨Z2447,(R Z7274 u110 110),Z2447,Z2447⟩,Z3495⟩,⟨⟨Z747,(R Z5104 u86 86),Z747,Z747⟩,⟨Z1776,Z6582,Z1776,Z1776⟩,⟨(R u53 Z2729 53),Z7474,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z5163 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z6658 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R Z7554 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4172 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),Z5536,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2013,Z6909,Z2013,Z2013⟩,⟨(R u57 Z2953 57),(R Z7781 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4418,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z6100 u64 64),Z1316,Z1316⟩,⟨Z2232,(R Z7142 u47 47),Z2232,Z2232⟩,Z3335⟩,⟨⟨(R u78 Z633 78),(R Z4964 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1593,(R Z6386 u110 110),Z1593,Z1593⟩,⟨Z2560,(R Z7306 u64 64),Z2560,Z2560⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3926,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z911 u86 86),(R Z5214 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1871,(R (R Z6700 u64 64) u110 110),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7615 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z301,Z4248,Z301,Z301⟩,⟨Z1137,Z5700,Z1137,Z1137⟩,⟨(R u48 Z2041 48),Z6938,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u124 Z3084 124),(R Z7811 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4532,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 Z1395 32),Z6174,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z7188,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3382⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z5056,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6442,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2658,Z7411,Z2658,Z2658⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4088,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z950,Z5329,Z950,Z950⟩,⟨Z1935,(R Z6802 u110 110),Z1935,Z1935⟩,⟨(R u120 Z2898 120),Z7661,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z333,Z4312,Z333,Z333⟩,⟨Z1172,Z5958,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6991 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7841 u47 47) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4628,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1498 u94 94),Z6262,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u48 Z2351 48),(R Z7235 u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3428⟩,⟨⟨Z734,(R Z5086 u86 86),Z734,Z734⟩,⟨(R Z1736 u42 42),Z6502,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7453,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4134 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z5429 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1974 u110 110),(R Z6860 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2918 57),(R Z7702 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4366 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R Z6026 u64 64),Z1235,Z1235⟩,⟨Z2199,(R Z7032 u110 110),Z2199,Z2199⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z586 68),Z4730,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),Z6322,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2451 u112 112),(R Z7280 u47 47),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3503⟩,⟨⟨Z751,(R Z5110 u86 86),Z751,Z751⟩,⟨Z1788,(R Z6598 u64 64),Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z7479 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z756,(R Z5130 u86 86),Z756,Z756⟩,⟨Z1805,(R Z6626 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2743 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4144 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R Z5476 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,(R (R Z6878 u47 47) u110 110),Z1990,Z1990⟩,⟨(R u121 Z2936 121),(R Z7719 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4379,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z6050,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z7050 u47 47),Z2216,Z2216⟩,Z3259⟩,⟨⟨Z599,(R Z4909 u86 86),Z599,Z599⟩,⟨(R u32 Z1562 32),(R Z6340 u47 47),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 Z2472 48),(R Z7290 u47 47),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5171 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),(R Z6672 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7577 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4187 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1069 117),Z5564,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,(R Z6916 u64 64),Z2022,Z2022⟩,⟨(R u57 Z3012 57),(R Z7788 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨(R Z1338 u122 122),Z6118,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2237,(R Z7162 u64 64),Z2237,Z2237⟩,Z3352⟩,⟨⟨Z641,Z4973,Z641,Z641⟩,⟨(R (R Z1601 u91 91) u96 96),Z6402,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2605,(R Z7367 u47 47),Z2605,Z2605⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4052 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,Z5250,Z917,Z917⟩,⟨(R u117 Z1903 117),(R (R Z6708 u47 47) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),(R Z7624 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z307,Z4260,Z307,Z307⟩,⟨Z1156,Z5752,Z1156,Z1156⟩,⟨(R u120 Z2062 120),Z6944,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u124 Z3095 124),(R Z7822 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z505,Z4552,Z505,Z505⟩,⟨Z1447,Z6206,Z1447,Z1447⟩,⟨(R Z2321 u47 47),Z7195,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3390⟩,⟨⟨Z710,(R Z5065 u86 86),Z710,Z710⟩,⟨(R u1 Z1663 1),Z6466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z7422 u64 64),Z2663,Z2663⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4104,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z968 u91 91),Z5361,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1945,Z6823,Z1945,Z1945⟩,⟨(R u120 Z2903 120),Z7673,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4326 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,Z5978,Z1178,Z1178⟩,⟨(R u121 Z2128 121),(R Z7013 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4648,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1505 30),Z6286,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2440,(R Z7261 u110 110),Z2440,Z2440⟩,Z3446⟩,⟨⟨Z739,(R (R Z5093 u86 86) u91 91),Z739,Z739⟩,⟨(R u106 Z1749 106),(R Z6524 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2706 124),(R Z7458 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z5137 u86 86),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1815,(R Z6638 u110 110),Z1815,Z1815⟩,⟨(R u117 Z2748 117),Z7494,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4158 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R Z5494 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2003 u47 47),(R Z6898 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z7727 u47 47) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4391,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z6074,Z1288,Z1288⟩,⟨Z2222,Z7073,Z2222,Z2222⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z621 u14 14),(R Z4919 u86 86),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1566,Z6350,Z1566,Z1566⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z7298,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z5185 u86 86),Z882,Z882⟩,⟨(R u68 Z1854 68),Z6682,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z7586,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4198,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1088,Z5586,Z1088,Z1088⟩,⟨Z2027,Z6925,Z2027,Z2027⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7794 u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4496,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1347,Z6142,Z1347,Z1347⟩,⟨Z2241,Z7173,Z2241,Z2241⟩,Z3359⟩,⟨⟨(R u78 Z683 78),Z5000,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6418,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2613,(R Z7389 u47 47),Z2613,Z2613⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4064 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z932,Z5283,Z932,Z932⟩,⟨(R u117 Z1911 117),(R Z6745 u47 47),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2890 120),Z7634,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z322,Z4282,Z322,Z322⟩,⟨Z1161,Z5823,Z1161,Z1161⟩,⟨(R Z2078 u112 112),(R Z6968 u47 47),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7830 u47 47),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z517,Z4600,Z517,Z517⟩,⟨Z1484,(R Z6222 u47 47),Z1484,Z1484⟩,⟨Z2339,Z7200,Z2339,Z2339⟩,Z3417⟩,⟨⟨Z717,(R (R Z5073 u86 86) u91 91),Z717,Z717⟩,⟨(R u65 Z1700 65),(R Z6482 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,(R Z7430 u110 110),Z2670,Z2670⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4118,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),Z5392,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1957,Z6831,Z1957,Z1957⟩,⟨(R u120 Z2907 120),(R Z7681 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4338 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,Z5998,Z1182,Z1182⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7021 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u4 Z564 4),Z4688,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6302,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2444,(R Z7268 u110 110),Z2444,Z2444⟩,Z3489⟩,⟨⟨Z744,(R (R Z5100 u86 86) u91 91),Z744,Z744⟩,⟨Z1765,Z6570,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7470 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z786 78),(R Z5146 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1822 4),(R Z6650 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),(R Z7518 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4168 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1023,Z5530,Z1023,Z1023⟩,⟨Z2008,Z6904,Z2008,Z2008⟩,⟨(R u121 Z2944 121),(R Z7775 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4414,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R Z6090 u47 47),Z1302,Z1302⟩,⟨Z2226,(R Z7115 u47 47),Z2226,Z2226⟩,Z3323⟩,⟨⟨(R u78 Z629 78),Z4938,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1571,Z6370,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7303 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z894,Z5206,Z894,Z894⟩,⟨(R u68 Z1862 68),(R (R Z6692 u47 47) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),(R Z7604 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,Z4220,Z281,Z281⟩,⟨Z1132,Z5686,Z1132,Z1132⟩,⟨(R u48 Z2032 48),Z6933,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z3037 121),(R Z7800 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4512,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1364,Z6162,Z1364,Z1364⟩,⟨(R u124 Z2276 124),Z7182,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3376⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5042,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u32 Z1612 32),(R Z6434 u110 110),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,Z7399,Z2639,Z2639⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4074,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z941,Z5312,Z941,Z941⟩,⟨Z1919,Z6788,Z1919,Z1919⟩,⟨(R u120 Z2895 120),(R Z7656 u110 110),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z329,Z4306,Z329,Z329⟩,⟨Z1166,Z5855,Z1166,Z1166⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6979 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R (R Z7837 u47 47) u110 110),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z541,Z4618,Z541,Z541⟩,⟨(R Z1495 u94 94),(R Z6232 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2346 u110 110),(R Z7224 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3424⟩,⟨⟨(R Z730 u47 47),(R Z5080 u86 86),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1724,(R Z6491 u64 64),Z1724,Z1724⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7440 u110 110),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4126 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),Z5410,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1971 u110 110),(R Z6852 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2911 120),(R (R Z7686 u47 47) u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4352 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1215 120),(R Z6014 u110 110),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7028 u47 47),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z580 68),Z4704,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1554 32),Z6314,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2448 u112 112),(R Z7275 u47 47),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3498⟩,⟨⟨Z748,(R Z5106 u86 86),Z748,Z748⟩,⟨Z1777,(R Z6590 u47 47),Z1777,Z1777⟩,⟨(R u53 Z2735 53),(R Z7475 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z5164 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z6662 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),(R Z7556 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4182 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),Z5540,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2014,Z6910,Z2014,Z2014⟩,⟨(R u57 Z2955 57),(R Z7783 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4419,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z6102,Z1317,Z1317⟩,⟨Z2233,(R Z7144 u64 64),Z2233,Z2233⟩,Z3337⟩,⟨⟨(R u78 Z634 78),(R Z4965 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1594,(R Z6390 u47 47),Z1594,Z1594⟩,⟨Z2576,(R Z7329 u47 47),Z2576,Z2576⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3931,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z913 u86 86),(R Z5220 u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1874 53),(R Z6702 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7617 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z302,Z4250,Z302,Z302⟩,⟨Z1141,Z5707,Z1141,Z1141⟩,⟨(R u48 Z2045 48),Z6939,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u124 Z3085 124),(R (R Z7812 u47 47) u110 110),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u106 Z482 106),Z4536,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1418 u60 60),Z6178,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2295,Z7189,Z2295,Z2295⟩,Z3384⟩,⟨⟨Z705,(R Z5057 u86 86),Z705,Z705⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6446 u64 64),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2659,Z7412,Z2659,Z2659⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4090,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z956,Z5334,Z956,Z956⟩,⟨Z1937,(R Z6803 u47 47),Z1937,Z1937⟩,⟨(R u120 Z2899 120),(R Z7663 u110 110),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z334,(R Z4314 u91 91),Z334,Z334⟩,⟨Z1174,Z5962,Z1174,Z1174⟩,⟨(R u121 Z2121 121),(R Z7005 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7843 u47 47) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4632,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,Z6266,Z1499,Z1499⟩,⟨Z2356,(R Z7237 u64 64),Z2356,Z2356⟩,Z3430⟩,⟨⟨Z735,(R Z5087 u86 86),Z735,Z735⟩,⟨(R Z1738 u42 42),Z6510,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2698 120),Z7454,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4135 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),(R Z5430 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1975 u110 110),(R Z6862 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2921 57),(R Z7704 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4367 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),Z6030,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u47 47),(R (R Z7033 u64 64) u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z587 68),Z4732,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1558 32),Z6326,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2452 u112 112),(R Z7282 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3505⟩,⟨⟨Z752,(R Z5113 u86 86),Z752,Z752⟩,⟨Z1789,(R Z6600 u64 64),Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R Z7480 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z757,(R Z5132 u86 86),Z757,Z757⟩,⟨Z1808,(R Z6628 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2744 117),(R Z7486 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,(R Z4146 u86 86),Z175,Z175⟩,⟨(R u68 Z1008 68),(R Z5479 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1998 u47 47),(R Z6879 u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2937 121),(R Z7720 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z384,Z4380,Z384,Z384⟩,⟨(R u121 Z1279 121),Z6054,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R Z7052 u64 64),Z2217,Z2217⟩,Z3263⟩,⟨⟨Z615,(R Z4910 u86 86),Z615,Z615⟩,⟨(R u32 Z1563 32),Z6342,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R Z7291 u47 47) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5178 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),(R Z6674 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),Z7580,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4188 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1070 u86 86),Z5572,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2024,Z6917,Z2024,Z2024⟩,⟨(R u57 Z3013 57),(R Z7790 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4490,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6122,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2238,(R (R Z7167 u47 47) u110 110),Z2238,Z2238⟩,Z3353⟩,⟨⟨Z651,Z4977,Z651,Z651⟩,⟨(R (R Z1602 u91 91) u96 96),Z6406,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2607 u122 122),(R Z7369 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4055,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z922,Z5256,Z922,Z922⟩,⟨(R u117 Z1905 117),(R Z6710 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2846 117),(R (R Z7627 u47 47) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z310,Z4268,Z310,Z310⟩,⟨Z1157,Z5794,Z1157,Z1157⟩,⟨(R u120 Z2066 120),(R Z6945 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u124 Z3096 124),(R Z7824 u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z512,Z4590,Z512,Z512⟩,⟨(R u30 Z1450 30),Z6210,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2332,Z7196,Z2332,Z2332⟩,Z3412⟩,⟨⟨Z711,(R Z5067 u86 86),Z711,Z711⟩,⟨(R u65 Z1689 65),Z6470,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7423,Z2665,Z2665⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4114,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z969 u91 91),Z5368,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1948,(R Z6825 u110 110),Z1948,Z1948⟩,⟨(R u120 Z2904 120),(R Z7674 u110 110),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4327 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1179,Z5982,Z1179,Z1179⟩,⟨(R u106 Z2164 106),(R Z7015 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7851 u64 64) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4674,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1507 30),(R Z6290 u64 64),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2441,(R Z7262 u47 47),Z2441,Z2441⟩,Z3462⟩,⟨⟨Z740,(R (R Z5094 u86 86) u91 91),Z740,Z740⟩,⟨(R u106 Z1752 106),Z6526,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2707 124),Z7459,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z5140 u86 86),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1816,(R Z6642 u47 47),Z1816,Z1816⟩,⟨(R u117 Z2749 117),(R Z7498 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4160 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),(R Z5501 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2004,(R Z6900 u64 64),Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4392,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1293 30),Z6078,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2223,(R Z7079 u47 47),Z2223,Z2223⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u78 Z626 78),(R Z4920 u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1568,Z6354,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7299,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z885,(R Z5186 u86 86),Z885,Z885⟩,⟨(R u68 Z1857 68),(R Z6686 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z7587 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4199,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u30 Z1090 30),Z5661,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2028,Z6926,Z2028,Z2028⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7795 u47 47) u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4506,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1349,Z6146,Z1349,Z1349⟩,⟨Z2242,Z7179,Z2242,Z2242⟩,Z3372⟩,⟨⟨(R u78 Z689 78),Z5010,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6422,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2623,(R (R Z7392 u47 47) u110 110),Z2623,Z2623⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4066,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z935,Z5290,Z935,Z935⟩,⟨(R u117 Z1913 117),(R Z6761 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2891 120),(R Z7640 u47 47),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z323,Z4284,Z323,Z323⟩,⟨Z1163,Z5826,Z1163,Z1163⟩,⟨Z2083,(R Z6970 u64 64),Z2083,Z2083⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z7831 u47 47) u64 64),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z523,Z4604,Z523,Z523⟩,⟨Z1485,(R Z6224 u47 47),Z1485,Z1485⟩,⟨(R Z2342 u110 110),(R Z7201 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3418⟩,⟨⟨Z719,(R Z5074 u86 86),Z719,Z719⟩,⟨Z1706,Z6486,Z1706,Z1706⟩,⟨(R Z2689 u56 56),(R Z7431 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4120,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),Z5395,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,Z6833,Z1963,Z1963⟩,⟨(R u120 Z2908 120),(R (R Z7682 u47 47) u110 110),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4340 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1184 32),Z6002,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7023 u110 110),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨⟨(R u4 Z566 4),Z4690,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6304,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2445,(R Z7269 u47 47),Z2445,Z2445⟩,Z3491⟩,⟨⟨Z745,(R (R Z5101 u86 86) u91 91),Z745,Z745⟩,⟨Z1770,Z6574,Z1770,Z1770⟩,⟨(R u53 Z2724 53),(R Z7471 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5157 u86 86),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1825 4),(R Z6652 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R Z7535 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4170 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1027 53),Z5533,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,Z6905,Z2010,Z2010⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7778 u110 110),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4415,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),Z6094,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2228,(R Z7117 u64 64),Z2228,Z2228⟩,Z3325⟩,⟨⟨(R u78 Z631 78),Z4950,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1572,Z6374,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7304 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z899,(R Z5208 u91 91),Z899,Z899⟩,⟨(R u68 Z1863 68),(R Z6694 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),Z7605,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z290,Z4236,Z290,Z290⟩,⟨Z1134,Z5693,Z1134,Z1134⟩,⟨(R u48 Z2035 48),Z6934,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3039 121),(R Z7805 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4520,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1367,(R Z6166 u64 64),Z1367,Z1367⟩,⟨(R u124 Z2278 124),(R Z7185 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3378⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5045,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u32 Z1614 32),(R Z6438 u47 47),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2647,Z7402,Z2647,Z2647⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4076,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z942,(R Z5319 u91 91),Z942,Z942⟩,⟨Z1924,(R Z6789 u110 110),Z1924,Z1924⟩,⟨(R u120 Z2896 120),(R Z7657 u47 47),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z330,Z4308,Z330,Z330⟩,⟨Z1167,Z5868,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6981 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3105,(R (R Z7839 u64 64) u110 110),Z3105,Z3105⟩⟩,⟨⟨(R Z543 u91 91),Z4620,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1496 u94 94),Z6234,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2347,(R Z7226 u64 64),Z2347,Z2347⟩,Z3425⟩,⟨⟨Z732,(R Z5082 u86 86),Z732,Z732⟩,⟨(R Z1734 u42 42),(R Z6492 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2693 120),(R Z7441 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4128 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),Z5417,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1972 u110 110),(R Z6853 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2914 57),(R Z7687 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4362 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1218 120),(R Z6018 u47 47),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2189,(R Z7030 u64 64),Z2189,Z2189⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z581 68),Z4706,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),Z6316,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2449 u112 112),(R Z7277 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3500⟩,⟨⟨Z749,(R Z5107 u86 86),Z749,Z749⟩,⟨Z1782,(R Z6592 u47 47),Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z7476 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z5166 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R Z6664 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),(R (R Z7561 u47 47) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4183 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),Z5551,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,Z6911,Z2016,Z2016⟩,⟨Z2999,(R Z7784 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),Z4420,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z6106,Z1328,Z1328⟩,⟨Z2234,(R Z7151 u64 64),Z2234,Z2234⟩,Z3339⟩,⟨⟨(R u78 Z635 78),Z4968,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1595,Z6394,Z1595,Z1595⟩,⟨Z2582,(R Z7331 u64 64),Z2582,Z2582⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3966,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z5221 u91 91),Z914,Z914⟩,⟨(R u53 Z1879 53),(R Z6704 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7619 u110 110),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z303,Z4251,Z303,Z303⟩,⟨Z1146,Z5730,Z1146,Z1146⟩,⟨(R Z2053 u56 56),Z6940,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 Z3086 124),(R (R Z7814 u64 64) u110 110),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4546,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u124 Z1435 124),Z6182,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2316 u47 47),Z7190,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3385⟩,⟨⟨Z706,(R (R Z5058 u86 86) u91 91),Z706,Z706⟩,⟨(R u32 Z1623 32),(R Z6448 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,Z7414,Z2660,Z2660⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4091,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z964 u91 91),Z5338,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1939,(R Z6805 u64 64),Z1939,Z1939⟩,⟨(R u120 Z2900 120),(R Z7666 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4315 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1175,Z5966,Z1175,Z1175⟩,⟨(R u121 Z2123 121),(R Z7006 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7845 u64 64) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4642,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6270,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u48 Z2362 48),(R Z7244 u110 110),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3441⟩,⟨⟨Z736,(R (R Z5088 u86 86) u91 91),Z736,Z736⟩,⟨(R u106 Z1740 106),Z6514,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u120 Z2699 120),Z7455,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4136 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R Z5452 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1976 u110 110),(R Z6871 u47 47),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2928 57),Z7706,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4368 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),Z6034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u47 47),(R Z7034 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3247⟩,⟨⟨(R u68 Z589 68),(R Z4905 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1559 32),Z6330,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u48 Z2465 48),(R Z7284 u47 47),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3538⟩,⟨⟨Z753,(R Z5114 u86 86),Z753,Z753⟩,⟨Z1790,Z6610,Z1790,Z1790⟩,⟨(R u117 Z2740 117),(R Z7482 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28620 ok28620)
