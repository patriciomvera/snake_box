import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s29398 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440961) (lf 1153030366995988512) (lf 155653)) (node (lf 56628540203047) (lf 927843783054671902) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 8265096210403906191418) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1022413883174158368) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646761) (lf 3473779) (lf 1153040265150922822) (lf 1646761)) (node (lf 103915460010125) (lf 1144040757645852702) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758551622) (lf 1008918474234003532) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484269) (lf 140752723837016) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 116557158711350) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 1008900882584829996) (lf 12416491669) (lf 12416491669)) (node (lf 1098997070630109332) (lf 1144030862041284692) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023543) (lf 1153012773601722382) (lf 2023543) (lf 2023543))) (node (node (lf 221205) (lf 7516930055) (lf 221205) (lf 221205)) (node (lf 4228309039) (lf 1144016568389681206) (lf 4228309039) (lf 4228309039)) (node (lf 8389402701) (lf 1022399588180606988) (lf 8389402701) (lf 8389402701)) (node (lf 3178761) (lf 1153024868766679062) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3457359) (lf 7969822198936891752496) (lf 1204363)) (node (lf 3288670245) (lf 112157702848542) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1144016568389943354) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 1022413883576811558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167751181) (lf 3473789) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510351) (lf 918828887084285996) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 9372081008709192351820) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 6789095450437302304780) (lf 17114718415) (lf 17114718415))) (node (node (lf 30238650343447) (lf 1026922978548154426) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 95665565122606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384919) (lf 117655798153302) (lf 14564384919) (lf 14564384919)) (node (lf 13872496543863466164312) (lf 6493947549655459119124) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18144022454287) (lf 126452763590758) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551866543) (lf 1035944469373550646) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 1022401787338113038) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 8560009910810986151962) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1153030368069730352) (lf 1105927)) (node (lf 1400875) (lf 1035944469373550622) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1144016568390189114) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 140749300326448) (lf 811083) (lf 811083))) (node (node (lf 81605370723245044590043142) (lf 94567060045854) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3288719405) (lf 9297996777246626889772) (lf 3288719405) (lf 3288719405)) (node (lf 123709085556881) (lf 1135020364117442638) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 7674638245168773726220) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 112159246712908) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 7896125293534955274286) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882121) (lf 138546787516506) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513900345131196) (lf 8560081965106489327636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528793625) (lf 918828887084204062) (lf 53328528793625) (lf 53328528793625)) (node (lf 1441185969646010416) (lf 1026943867054456886) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 827491) (lf 1022420479438716948) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 8560181047596826542106) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3457383) (lf 7674701321951836094524) (lf 598041)) (node (lf 90671650296583557193433100) (lf 138546787336222) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448781) (lf 9371900864724097204300) (lf 5436448781) (lf 5436448781)) (node (lf 1663147) (lf 1022424880303865918) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 1026915281966759980) (lf 3288604689) (lf 3288604689)) (node (lf 97318323159184) (lf 954857687056285740) (lf 97318323159184) (lf 97318323159184)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 5682272792713718054926) (lf 1859763) (lf 1859763))) (node (node (lf 3959676955) (lf 1135023663256404052) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860077) (lf 1135002771931217966) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905540248) (lf 9298194966416557129828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783935) (lf 7969687076654419230742) (lf 17114783935) (lf 17114783935))) (node (node (lf 12013854883) (lf 1135002771930857502) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 138546787582006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 1044959918186889238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 7010591498306157215776) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 6936768495413189017636) (lf 286731)) (node (lf 88859811120685952419553286) (lf 1008908577555300382) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023060679) (lf 9298113878533520130106) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1022424878290599968) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 138546787581982) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 8486529206778466173004) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 5903624713299868942348) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 125353251864630) (lf 10403111059) (lf 10403111059)) (node (lf 16443023509) (lf 9298185928430976794668) (lf 16443023509) (lf 16443023509)) (node (lf 1761367) (lf 1008923970718351446) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 7010591488410552565774) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214764557) (lf 1035951068658057312) (lf 2214764557) (lf 2214764557)) (node (lf 8523341871) (lf 1026932871938015286) (lf 8523341871) (lf 8523341871)) (node (lf 696397) (lf 1022408384273760268) (lf 696397) (lf 696397)) (node (lf 3293449) (lf 1153030366324899862) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3244369) (lf 7231970450385677025328) (lf 1597587)) (node (lf 7046832169) (lf 954876376337989662) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 9298167921729048674362) (lf 7047094345) (lf 7047094345)) (node (lf 128108541542568) (lf 1022431475763118118) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155279) (lf 1026915279751790636) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 8486466157483194499150) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 1153006176397639692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546404981246148614) (lf 1144016568860000314) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7600896323561772761134) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 1026943867054456922) (lf 14430134423) (lf 14430134423)) (node (lf 1024123) (lf 8559982885914686996500) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121423) (lf 1135033558995271782) (lf 34636831121423) (lf 34636831121423)) (node (lf 17047216302) (lf 1144030862041055286) (lf 17047216302) (lf 17047216302)) (node (lf 53332287299617) (lf 1022424877082640398) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 6936768489915630878746) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3490139) (lf 1153049059767681072) (lf 581639)) (node (lf 3959775267) (lf 1144030862041055262) (lf 3959775267) (lf 3959775267)) (node (lf 6107521035) (lf 927853679464792140) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 1022421581366280248) (lf 1958125) (lf 1958125))) (node (node (lf 927820697673220230) (lf 117653515780101) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288702993) (lf 7896125292435443646508) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322158224) (lf 8486466160781729382484) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 7010591487311040937996) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 113258624122958) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 9298086850338686091310) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048106303450790821912) (lf 1144052852273938522) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089087) (lf 8560136008302017871892) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 94565516541982) (lf 270353) (lf 270353)) (node (lf 1597507) (lf 1144037459110920246) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1022435872601735188) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 1153040262198132762) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3391851) (lf 1153035866433257532) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 123152819290142) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 963882477960216652) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 1022431477776384068) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715087) (lf 95666437537838) (lf 10805715087) (lf 10805715087)) (node (lf 3691405331) (lf 8486466138791496826924) (lf 3691405331) (lf 3691405331)) (node (lf 5973385237) (lf 9371954912317672259668) (lf 5973385237) (lf 5973385237)) (node (lf 8389599349) (lf 7010438366023221690382) (lf 8389599349) (lf 8389599349))) (node (node (lf 102264984453258) (lf 1144030862645379156) (lf 102264984453258) (lf 102264984453258)) (node (lf 1024061) (lf 95665565597742) (lf 1024061) (lf 1024061)) (node (lf 6510305357) (lf 1135032458745413732) (lf 6510305357) (lf 6510305357)) (node (lf 17249059068) (lf 7010483406417541988374) (lf 17249059068) (lf 17249059068))) (node (node (lf 10773096719422698307588) (lf 113254932594718) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125907840311491) (lf 7896125300132025040954) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1022407285701640218) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178809) (lf 8560118000500578123808) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548899) (lf 3293509) (lf 6936768496512700645414) (lf 548899)) (node (lf 8486285992611741450374) (lf 102262634922014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 963872582892437562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 1044959918857977888) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403045515) (lf 3506553) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 9371972922318135263308) (lf 16040730831) (lf 16040730831)) (node (lf 7449927759) (lf 7010429357724455305228) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 138547391594550) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476094877844) (lf 1135001672419770412) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 65426915254295) (lf 1144031961552732246) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 1153029266276384782) (lf 7986798679) (lf 7986798679))) (node (node (lf 270349) (lf 125353386180708) (lf 270349) (lf 270349)) (node (lf 69823216705591) (lf 1144026463994478646) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603735) (lf 1022421578413490188) (lf 17114603735) (lf 17114603735)) (node (lf 3326221) (lf 1153049058022850582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3424599) (lf 8560136023695180660784) (lf 106501)) (node (lf 12416524455) (lf 1026933971449659422) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1035930176393625658) (lf 14564270279) (lf 14564270279)) (node (lf 128108407095464) (lf 1022420481317765168) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 7527109346167288709164) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298487368) (lf 1026933971449757774) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13577312605488510795824) (lf 7010483400919983849484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117657878806662) (lf 963882479503720524) (lf 117657878806662) (lf 117657878806662)) (node (lf 11511308765289750265880) (lf 8264979110216524578862) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16577650839) (lf 1144037459110920282) (lf 16577650839) (lf 16577650839)) (node (lf 2072827) (lf 6936696429023057936404) (lf 2072827) (lf 2072827))) (node (node (lf 34636696838159) (lf 139646433361925) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228358177) (lf 1135024762163740726) (lf 4228358177) (lf 4228358177)) (node (lf 17248821457) (lf 140752723230734) (lf 17248821457) (lf 17248821457)) (node (lf 3490077) (lf 1153022670011826202) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3375461) (lf 1153024871048380472) (lf 1630343)) (node (lf 12550774955) (lf 117655261069342) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 9371873843126332932172) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 140752723574840) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 9060614174) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 8486421102795223040044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 1008922871206723668) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7231979437793722482700) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 1008922873689800788) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 9371900848231422787630) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441764553) (lf 1035951067114553440) (lf 119311441764553) (lf 119311441764553)) (node (lf 1720444884832075838) (lf 1153030366190682132) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15033704600) (lf 95661135872030) (lf 15033704600) (lf 15033704600)) (node (lf 14161584323) (lf 1144039658134208566) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1022405086409916438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 6789194540624220913696) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3375473) (lf 1153030369009254462) (lf 1253509)) (node (lf 95119232770189) (lf 1035953265466703902) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 1008918473160212556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693613) (lf 1022431477910601798) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 95666437832750) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1008900880974168108) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 9298185950421209350228) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566549) (lf 7010456380421731205134) (lf 8389566549) (lf 8389566549))) (node (node (lf 102264984453258) (lf 117655261069317) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 1144009971320422446) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389353557) (lf 1144040757645934694) (lf 8389353557) (lf 8389353557)) (node (lf 17249042656) (lf 1153009475603660822) (lf 17249042656) (lf 17249042656))) (node (node (lf 125905692565667) (lf 123151745204254) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 918836586618650682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 1022424877887946778) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 8560136014899087638560) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1153025969352065062) (lf 1335429)) (node (lf 2751782949) (lf 954875276826345502) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1035930175722438714) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 1022420480512458788) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 8412499018511429255212) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197967) (lf 1135019264605814860) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 7969669056758351577100) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295408787) (lf 954865384510095418) (lf 14295408787) (lf 14295408787)) (node (lf 34638441930775) (lf 9372080991117006307372) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419007622332438) (lf 1026938370838528086) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783959) (lf 1153049057485979662) (lf 17114783959) (lf 17114783959))) (node (node (lf 499733) (lf 125353386246244) (lf 499733) (lf 499733)) (node (lf 34638307647519) (lf 1135020364117164086) (lf 34638307647519) (lf 34638307647519)) (node (lf 17047486678) (lf 1022435872064864268) (lf 17047486678) (lf 17047486678)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3211609) (lf 7969849220534656024624) (lf 1155205)) (node (lf 15637749925) (lf 1144027563506122782) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 102262635364410) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 1022425978875985968) (lf 893003) (lf 893003))) (node (node (lf 43433863667727) (lf 125353386082309) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 8412553061706957799468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 1135020364117262414) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 8560009903114404757516) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1035940073541779532) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 837765196256067630) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 1144039658134208602) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 8560009907512451268628) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551816850382935736334) (lf 1144052852877934716) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094107697) (lf 7516930102) (lf 4094107697) (lf 4094107697)) (node (lf 123709622460577) (lf 1022405086275698708) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522847) (lf 7674701303260138422298) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3539301) (lf 1153025970560024632) (lf 204817)) (node (lf 12550758563) (lf 125351037190174) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 8486457149184428113996) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958059) (lf 1022431477239513148) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 94566925910060) (lf 5435957263) (lf 5435957263)) (node (lf 97318457409704) (lf 9371864818334892130348) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916691) (lf 116556286345300) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 1153035863212032012) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 116555749425157) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 9298122879135705120814) (lf 4094124077) (lf 4094124077)) (node (lf 123709622493337) (lf 1135030259722158176) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249067247) (lf 1153049057888632852) (lf 17249067247) (lf 17249067247))) (node (node (lf 2617548835) (lf 95663551791134) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1144040757645852726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 1022424877619511318) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457327) (lf 7969786161343779700768) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1153040264614051902) (lf 1384593)) (node (lf 130304007577765) (lf 1144039658134208542) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027648652) (lf 1135019264605634636) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484325) (lf 1022435876628267088) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202705) (lf 1135002772535476270) (lf 14027202705) (lf 14027202705)) (node (lf 12013838485) (lf 1135001672419590188) (lf 12013838485) (lf 12013838485)) (node (lf 134704738771093) (lf 9298194957620464107604) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072821) (lf 7010483402019495477262) (lf 2072821) (lf 2072821))) (node (node (lf 4093911067) (lf 123154362794074) (lf 4093911067) (lf 4093911067)) (node (lf 4228341815) (lf 1026922976333217846) (lf 4228341815) (lf 4228341815)) (node (lf 1024091) (lf 139646433427568) (lf 1024091) (lf 1024091)) (node (lf 3416479) (lf 1153018271696814102) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 8053506078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167501956) (lf 927843783860142138) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805324288199) (lf 1044959918455324698) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522875) (lf 8560145022098342395936) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 1153035864554209312) (lf 548869)) (node (lf 88858040197222780681601030) (lf 954865381221548062) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 8486457139288823463994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1022418281220735008) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 3506547) (lf 1153049061244076102) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 8053981214) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920480632667160590) (lf 1008918474770874444) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906480301) (lf 140753059471464) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 117656670355510) (lf 10403094675) (lf 10403094675)) (node (lf 16443187365) (lf 9371954890327439704108) (lf 16443187365) (lf 16443187365)) (node (lf 9002984002601856041108) (lf 1135023662652391508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 6936768483318561112078) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093861901) (lf 8926462042) (lf 4093861901) (lf 4093861901)) (node (lf 4228309023) (lf 954875276826345526) (lf 4228309023) (lf 4228309023)) (node (lf 794701) (lf 1022401787203895308) (lf 794701) (lf 794701)) (node (lf 3211529) (lf 7674701301061115166742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3490127) (lf 8560118009296671146032) (lf 1335435)) (node (lf 3825541157) (lf 112158239719454) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 8486511182484352008250) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 1022420480646676518) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 954857684640120876) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 954876376740692046) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 6936669403027247153164) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 102263507779642) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 1135002771930923054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1135024762163953750) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 6789095454835348815892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636831121435) (lf 126452897808486) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819316910) (lf 116555749425206) (lf 12819316910) (lf 12819316910)) (node (lf 6510288977) (lf 1022405085873045518) (lf 6510288977) (lf 6510288977)) (node (lf 3326229) (lf 1153009475872096282) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3391835) (lf 7969930285327948841008) (lf 122887)) (node (lf 3154485291) (lf 116555749425182) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 9372080998813587701818) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 140752723509296) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 95660598870021) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688749) (lf 9371783753541599313964) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322191048) (lf 1144027563506466894) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 1135019265209892940) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 918829989012013102) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 139646433362010) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609606975676) (lf 1153018271562596372) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214846481) (lf 963864884028997662) (lf 2214846481) (lf 2214846481)) (node (lf 1441185969646010400) (lf 123152819290166) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 843875) (lf 1022424877485293588) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 1153030366593335322) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3506535) (lf 8560145037491505184828) (lf 598057)) (node (lf 90673421238059478307651620) (lf 139646433181726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167947789) (lf 963882476483821644) (lf 5167947789) (lf 5167947789)) (node (lf 9224444023323630321834) (lf 1044959920871243838) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 94566926385196) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 9298113870836938735660) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1008922872280514644) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691))) (node (node (lf 6107160603) (lf 1144030862041055237) (lf 6107160603) (lf 6107160603)) (node (lf 8389107771) (lf 1008901981559586862) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627771322520) (lf 9371981942711529554020) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17114718399) (lf 8559982887014198624278) (lf 17114718399) (lf 17114718399))) (node (node (lf 8338730055520019054755) (lf 1144009971319816222) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 139646433427510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229092) (lf 140752723296278) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473719) (lf 7305739403486046912544) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 1153018272636338212) (lf 548875)) (node (lf 127005338443943) (lf 1026922976333217822) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 9371900854828492554298) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 1022425977802244128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 139646433427486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 1026932872743518284) (lf 14027448519) (lf 14027448519)) (node (lf 7584211023) (lf 6493920523659648335884) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 126452763508790) (lf 12013723795) (lf 12013723795)) (node (lf 846777896962130068) (lf 9371972904725949218860) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 48934106587207) (lf 117655261102166) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 1153022669206519822) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093911061) (lf 123154228772960) (lf 4093911061) (lf 4093911061)) (node (lf 8523341855) (lf 112157702848566) (lf 8523341855) (lf 8523341855)) (node (lf 1024085) (lf 1022413881831981068) (lf 1024085) (lf 1024085)) (node (lf 3326217) (lf 8560226081394077073430) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3260753) (lf 7305757426680649449520) (lf 1597603)) (node (lf 7046897705) (lf 963883575726948382) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1026922977138868282) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 1022435873809694758) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 94566053494828) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 963883578008715342) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 6493974566855176880140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83573018345606) (lf 927853682484691020) (lf 83573018345606) (lf 83573018345606)) (node (lf 8120639543) (lf 7822257252446690033710) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 123152819290202) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1153006176934510612) (lf 1040507) (lf 1040507))) (node (node (lf 17044242358287) (lf 8053981189) (lf 17044242358287) (lf 17044242358287)) (node (lf 139650796044462) (lf 117653784674358) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272273) (lf 1022431474152505358) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 8560081968405024210970) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3539291) (lf 7010609525898806263864) (lf 1171591)) (node (lf 3959775243) (lf 117653784674334) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 8412643151291691417676) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 1022424879901212728) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 117653515780103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703085) (lf 918828888023990316) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229187940496) (lf 963886876006727764) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 1153022669072302092) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 963886877416013908) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 954858784554647598) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584074776) (lf 8486529217773582450784) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832141422) (lf 1153024868632461332) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 794657) (lf 94566053412894) (lf 794657) (lf 794657)) (node (lf 4765294659) (lf 125351842578486) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1044959918052671508) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 1153049058291286042) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3457387) (lf 1153040264479834172) (lf 1384583)) (node (lf 97318390292645) (lf 123153356161054) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 963882478497087564) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 1022435875822960708) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456911) (lf 837765197128482862) (lf 11879456911) (lf 11879456911)) (node (lf 1532083) (lf 963864885774172204) (lf 1532083) (lf 1532083)) (node (lf 48933972254741) (lf 8486529211176512684116) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 7969669057857863204878) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403070090) (lf 117656804606038) (lf 10403070090) (lf 10403070090)) (node (lf 8389107757) (lf 1135002771931398190) (lf 8389107757) (lf 8389107757)) (node (lf 8389402715) (lf 1144039658134372452) (lf 8389402715) (lf 8389402715)) (node (lf 141304291885280) (lf 7674566193072293806102) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88255274378863047984037892) (lf 116553870131230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 918836584605384762) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1022413882771505178) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 1153022670414479392) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 1153018272770555942) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1135009369000722462) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 9298122885732774887482) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243881) (lf 140752723378208) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3539321) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 7895990184446622285868) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448463) (lf 1035940071998275660) (lf 14027448463) (lf 14027448463)) (node (lf 7449927727) (lf 7674512144379207122956) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 139646903238710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675118133396) (lf 1144008871808729132) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 47834326425623) (lf 1008923971792142422) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1153030365788028942) (lf 7986798647) (lf 7986798647))) (node (node (lf 499745) (lf 125352379449349) (lf 499745) (lf 499745)) (node (lf 34638576082975) (lf 954876376337989686) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114603727) (lf 1022424876948422668) (lf 17114603727) (lf 17114603727)) (node (lf 3162383) (lf 6493974574551758274586) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3473751) (lf 1153024870511509552) (lf 172037)) (node (lf 15637749927) (lf 113257214492702) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1035930176930496570) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 1130506872374657072) (lf 909421) (lf 909421))) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 7822257251347178405932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 1035941170838716494) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312604388730732592) (lf 7231844329804901122060) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 112159112249420) (lf 1253401) (lf 1253401)) (node (lf 12416516248) (lf 8412553062806469427246) (lf 12416516248) (lf 12416516248)) (node (lf 135804116066455) (lf 125351842578522) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 7010483405318030360596) (lf 2089211) (lf 2089211))) (node (node (lf 10551816850933027127318) (lf 139646903238768) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228325425) (lf 123151745499190) (lf 4228325425) (lf 4228325425)) (node (lf 15101206689) (lf 140754333843470) (lf 15101206689) (lf 15101206689)) (node (lf 3359007) (lf 7010609509406131847194) (lf 3359007) (lf 3359007)))) (node (node (node (lf 139271) (lf 3391845) (lf 7674701319752812838968) (lf 139271)) (node (lf 11745452195) (lf 117655797940254) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 7896161338824648720460) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 140754334187576) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 8926461982) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 918828889500385324) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 1026937269984641108) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1153025967607234572) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 1008922873824018516) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 963865983809404974) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441764505) (lf 123153356292192) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093884496544902529086) (lf 1153035863748902932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15033704592) (lf 837765192095219742) (lf 15033704592) (lf 15033704592)) (node (lf 13624729795) (lf 126451354222646) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1022413882503069718) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 6936768493214165762080) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384581) (lf 3408241) (lf 7969930293024530235454) (lf 1384581)) (node (lf 103915460059277) (lf 125351842578462) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1026932871938129996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 1026916381478387758) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 1026915279752085548) (lf 12416606373) (lf 12416606373)) (node (lf 117112149942421) (lf 9371972926716181774420) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 1153006176531857422) (lf 7852564565) (lf 7852564565))) (node (node (lf 102264984453258) (lf 117656804786262) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 745557) (lf 1135033558257041510) (lf 745557) (lf 745557)) (node (lf 3162371) (lf 1153012774138593302) (lf 3162371) (lf 3162371))) (node (node (lf 15369281699) (lf 125351036895262) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 9298077849736501100602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 1022425977399590938) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 1153024869437767712) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 6936804530807277813808) (lf 1597573)) (node (lf 3288670247) (lf 963882476215304222) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 102262098313274) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 1022424878559035428) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9297942734051098345516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714439) (lf 1144026463994773580) (lf 16040714439) (lf 16040714439)) (node (lf 17114718439) (lf 1153003977374351372) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295441557) (lf 963872583764852794) (lf 14295441557) (lf 14295441557)) (node (lf 31339772698647) (lf 837765192095285294) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384979) (lf 9298185951520720978006) (lf 14564384979) (lf 14564384979)) (node (lf 16577781975) (lf 7969669061156398088212) (lf 16577781975) (lf 16577781975))) (node (node (lf 499725) (lf 1135032459349426276) (lf 499725) (lf 499725)) (node (lf 69823216672815) (lf 963886874261880886) (lf 69823216672815) (lf 69823216672815)) (node (lf 17047486670) (lf 1044959917515800588) (lf 17047486670) (lf 17047486670)) (node (lf 3195157) (lf 7305631313796454940698) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3227993) (lf 8560145030894435418160) (lf 1220741)) (node (lf 12416589993) (lf 963886874261880862) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1135009369001164858) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 1022431476434206768) (lf 892971) (lf 892971))) (node (node (lf 81604190059559036492267526) (lf 126452897726469) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 8486340038001930223660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573325) (lf 8412724217184495861838) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 1153009474932572172) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 112159112429644) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 9297996778346138517550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 126451354222682) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719037) (lf 1153009475469443092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 783720896249823262) (lf 1318945) (lf 1318945)) (node (lf 4094107681) (lf 8053801014) (lf 4094107681) (lf 4094107681)) (node (lf 141302345441441) (lf 1022407285298987028) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178789) (lf 8560145018799807512602) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3359079) (lf 1153029269094957112) (lf 335889)) (node (lf 12550758539) (lf 126450683035678) (lf 12550758539) (lf 12550758539)) (node (lf 5167996941) (lf 954875278705459276) (lf 5167996941) (lf 5167996941)) (node (lf 1859787) (lf 1044959920737026108) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 837764097616855084) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 954857685043019820) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 1135023662652145748) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1153040261258608652) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 116557158940756) (lf 14564139161) (lf 14564139161)) (node (lf 499771) (lf 1008901980485795886) (lf 499771) (lf 499771)) (node (lf 1008925627905638600) (lf 1144037459111116896) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358887615) (lf 5903651740395191353366) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11208532131) (lf 1008901980485435422) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8053981238) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 1022425977131155478) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522863) (lf 8560081971703559094304) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646737) (lf 3359091) (lf 1153049060707205182) (lf 1646737)) (node (lf 103915728511117) (lf 126451354222622) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1144026463994593356) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1044959922079203408) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1144009971790233646) (lf 1204243) (lf 1204243)) (node (lf 12685090981) (lf 1144008871808548908) (lf 12685090981) (lf 12685090981)) (node (lf 134704470204565) (lf 9371981933915436531796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 7969714093854136991758) (lf 16443547861) (lf 16443547861))) (node (node (lf 270363) (lf 125353251864666) (lf 270363) (lf 270363)) (node (lf 4228341807) (lf 102262098051126) (lf 4228341807) (lf 4228341807)) (node (lf 6510256205) (lf 1144052852273938544) (lf 6510256205) (lf 6510256205)) (node (lf 3514795) (lf 7010591492808599076886) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 138546787041310) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 140754333941786) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 1153025968949411872) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 1153040262600785952) (lf 155655)) (node (lf 88859811084653856798556166) (lf 963872580610506782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 954865383100809274) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1022420480244023328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3252619) (lf 1153040265822011472) (lf 1006739467)) (node (lf 130304812884109) (lf 138546787516446) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 9298167931624653324364) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135037413527748780) (lf 1152999579327774732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013707411) (lf 117656804573238) (lf 12013707411) (lf 12013707411)) (node (lf 16443187349) (lf 1026915280557473836) (lf 16443187349) (lf 16443187349)) (node (lf 1098995421161226388) (lf 1144030862041350228) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 7010555459613533536270) (lf 8121147495) (lf 8121147495))) (node (node (lf 221197) (lf 138547525812314) (lf 221197) (lf 221197)) (node (lf 8523341879) (lf 963882476215304246) (lf 8523341879) (lf 8523341879)) (node (lf 1024097) (lf 1022405085738827788) (lf 1024097) (lf 1024097)) (node (lf 3227913) (lf 8560145016600784257046) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1153022671488221232) (lf 1597579)) (node (lf 7046766629) (lf 1135019264605519902) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1008908578629353530) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 1022421580158320678) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 963864884029079596) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 9298113889528636407886) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 7969687071156861091852) (lf 16040714415) (lf 16040714415))) (node (node (lf 84022336846697872777953286) (lf 102263507845178) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 1144009971319881774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 1144031961552912470) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 6936669407425293664276) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18144022421519) (lf 126451891093509) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796044462) (lf 116556286296118) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510288929) (lf 1022413881966198798) (lf 6510288929) (lf 6510288929)) (node (lf 3162391) (lf 1153011674895384602) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3440987) (lf 1153035865627951152) (lf 188423)) (node (lf 3959791659) (lf 116556286296094) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 7822347340931912024140) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 140754334122032) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 102263507337246) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719377) (lf 7600977387255553949740) (lf 3288719377) (lf 3288719377)) (node (lf 941365585509941392) (lf 963886874530332756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 1153018271025725452) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 963883579015348302) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648923) (lf 9298077843139431333934) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 138546787582042) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060609606910140) (lf 7010591491709087449108) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6509830175) (lf 94564040146974) (lf 6509830175) (lf 6509830175)) (node (lf 1441185969645944864) (lf 123153356161078) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876195) (lf 1022425976996937748) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 1153035864151556122) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3342697) (lf 1153029269363392572) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1026943867054456862) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 8265105227498765598796) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 140754334236734) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 94566926450732) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 9371900847131911159852) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 1008922872817385556) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056518695862450) (lf 6493929531958414721038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6107389979) (lf 1144030862511161428) (lf 6107389979) (lf 6107389979)) (node (lf 499757) (lf 1008901982096457774) (lf 499757) (lf 499757)) (node (lf 12765696388194831515674) (lf 1135032458745348196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106302) (lf 1153006177068728342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 102258474139678) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 1144052852273938486) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8707908163813707907236) (lf 140754333909014) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506487) (lf 7674674284960909033504) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 1153024869706203172) (lf 286739)) (node (lf 127005338427555) (lf 1035930175722176542) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 963872580879171642) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1144052852273938462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 1026932873280389196) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 6789068428839538032652) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 8926396470) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520901284) (lf 1035922479812231212) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 48934106587159) (lf 117655797973078) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 1153024868229808142) (lf 8523800663) (lf 8523800663))) (node (node (lf 270357) (lf 1035953267681312868) (lf 270357) (lf 270357)) (node (lf 34638576148527) (lf 112158239719478) (lf 34638576148527) (lf 34638576148527)) (node (lf 1024077) (lf 1022418279878557708) (lf 1024077) (lf 1024077)) (node (lf 3195149) (lf 1153035863883120662) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7674692308155511570480) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 113255738097694) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1026922977675739194) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 1044959919260631078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 1135001672419295276) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992432) (lf 6789122472035066576908) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 954875280114745420) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136281) (lf 7896044228741662457902) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577650887) (lf 123153356161114) (lf 16577650887) (lf 16577650887)) (node (lf 1007707) (lf 6493974571253223391252) (lf 1007707) (lf 1007707))) (node (node (lf 34636696870935) (lf 8053981191) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228358201) (lf 1008923970718318646) (lf 4228358201) (lf 4228358201)) (node (lf 17248821465) (lf 1022435872199081998) (lf 17248821465) (lf 17248821465)) (node (lf 3293463) (lf 1153018271965249562) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3318163) (lf 7674692312553558081592) (lf 1237127)) (node (lf 11745468587) (lf 1008923970718318622) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 927853681478058060) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 1022435875017654328) (lf 2056429) (lf 2056429))) (node (node (lf 927837190414786694) (lf 9060433950) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703081) (lf 8265060173910305767468) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 963886876543598676) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7010609501709550452748) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 963886877550231636) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 8265096203806836424750) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297449857048) (lf 1026943867859796064) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14093884496544902529086) (lf 7674701299961603538964) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805772432) (lf 1135001672419213342) (lf 10805772432) (lf 10805772432)) (node (lf 13356277955) (lf 125352379449398) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 140752723279892) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1153011675298037792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3539307) (lf 1153049060572987452) (lf 1646727)) (node (lf 103915728511147) (lf 1135030259721961502) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 9298122895628379537484) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 1044959921273897028) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940559) (lf 918829990421299246) (lf 14026940559) (lf 14026940559)) (node (lf 1466531) (lf 963864886311043116) (lf 1466531) (lf 1466531)) (node (lf 5704818709) (lf 1026937270790029396) (lf 5704818709) (lf 5704818709)) (node (lf 8121131093) (lf 1153003977508569102) (lf 8121131093) (lf 8121131093))) (node (node (lf 12483518610) (lf 1026938369496236039) (lf 12483518610) (lf 12483518610)) (node (lf 12685107373) (lf 1144009971320356910) (lf 12685107373) (lf 12685107373)) (node (lf 794715) (lf 9372081021903331885156) (lf 794715) (lf 794715)) (node (lf 141304291885280) (lf 7969714098252183502870) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10773348921001831055364) (lf 117653515976734) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747322053) (lf 8486421110491804434490) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 1022418280818081818) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 7010609512704666730528) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1153022670817132582) (lf 1138821)) (node (lf 1035923583015338118) (lf 1144016568389681182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 1008908577555562554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 140754333990944) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 783720899202629676) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 1035940072535146572) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 8559955859918876213260) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 139647037456438) (lf 1220629) (lf 1220629)) (node (lf 1098981675520786580) (lf 1135001672419835948) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 12618104419557713788998) (lf 9298167937122211463254) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 1153035863346249742) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093812749) (lf 125353252028516) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705583) (lf 963883575726948406) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114521807) (lf 1022425976460066828) (lf 17114521807) (lf 17114521807)) (node (lf 3244303) (lf 6789122479731647971354) (lf 3244303) (lf 3244303)))) (node (node (node (lf 303109) (lf 3490135) (lf 7231979457584931782704) (lf 303109)) (node (lf 11879653541) (lf 113257751363614) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 9298194943326812946490) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 1022421580829409328) (lf 893027) (lf 893027))) (node (node (lf 43432789811215) (lf 102263507337223) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 837764094731173932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 113257214591054) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 7674566187574735667212) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 1026932874152804428) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 8486340039101441851438) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 125352379449434) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 7674566191972782178324) (lf 2056379) (lf 2056379))) (node (node (lf 10551816850933027127310) (lf 138547391594616) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228325409) (lf 125351037190198) (lf 4228325409) (lf 4228325409)) (node (lf 17248821409) (lf 1022399588717477908) (lf 17248821409) (lf 17248821409)) (node (lf 3408159) (lf 8560136011600552755226) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204807) (lf 3424613) (lf 7969849224932702535736) (lf 204807)) (node (lf 12550791339) (lf 1135024762163740702) (lf 12550791339) (lf 12550791339)) (node (lf 927853687049044106) (lf 954875277229064268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056431) (lf 1022424880169648188) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 138547525812254) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526737) (lf 918828890037256236) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 1035944469373599828) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 1153029266142167052) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 1026937272199315540) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 8265105211006091182126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509721) (lf 1135030259722092640) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249067255) (lf 8560262109091584475156) (lf 17249067255) (lf 17249067255))) (node (node (lf 123156108083344) (lf 927837185984806942) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 126451891093558) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1022420479572934678) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 7010555469509138186272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3441009) (lf 8560226103384309628990) (lf 1646725)) (node (lf 103915728511141) (lf 125352379449374) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697804) (lf 112157702963276) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389500973) (lf 1044959921408114758) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 95666438012974) (lf 11879587985) (lf 11879587985)) (node (lf 12416606357) (lf 94565516918828) (lf 12416606357) (lf 12416606357)) (node (lf 134704738771141) (lf 1035944470044786772) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549861) (lf 6493974567954688507918) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214813717) (lf 117656670634070) (lf 2214813717) (lf 2214813717)) (node (lf 138551150198956) (lf 954865381221548086) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389353549) (lf 1144040757646000230) (lf 8389353549) (lf 8389353549)) (node (lf 3195139) (lf 6936768487716607623190) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 126450682740766) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 9371864826031473524794) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777095) (lf 1022431474957811738) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 7674701306558673305632) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 7010591507102250238000) (lf 1138823)) (node (lf 3825541159) (lf 112156226453534) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 102262635184186) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 1044959919126413348) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9371729710346070769708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893165199) (lf 1135019264605880396) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 5903651734897633214476) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 102263507599418) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680279) (lf 954858784151748654) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384967) (lf 1035945570093285462) (lf 14564384967) (lf 14564384967)) (node (lf 139654554501334) (lf 1153003977911222292) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10478020867438598586380) (lf 1144039658604183652) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 69823216672799) (lf 116554273030198) (lf 69823216672799) (lf 69823216672799)) (node (lf 139653010866382) (lf 140754333827084) (lf 139653010866382) (lf 139653010866382)) (node (lf 3227925) (lf 7674566195271317061658) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3277145) (lf 1153025970023153712) (lf 1351813)) (node (lf 15637815465) (lf 116554273030174) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1144016568390123578) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 1022435874480783408) (lf 909387) (lf 909387))) (node (node (lf 81605370651179753903570950) (lf 9060614149) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959233624260750) (lf 837764096207568940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858316945) (lf 9371954909019137376334) (lf 114912858316945) (lf 114912858316945)) (node (lf 974947) (lf 6789194529629104635916) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 112159112495180) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 9371783754641110941742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 126451891093594) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224653501) (lf 6936768486617095995412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270367) (lf 94561624227870) (lf 270367) (lf 270367)) (node (lf 4094042145) (lf 138546787336246) (lf 4094042145) (lf 4094042145)) (node (lf 141302345375905) (lf 1022413882368851988) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195173) (lf 1153025968546758682) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3408231) (lf 1153040264211398712) (lf 598033)) (node (lf 1417261) (lf 7516930078) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 954875279242330188) (lf 5436448837) (lf 5436448837)) (node (lf 1859755) (lf 140752723607612) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 918828890909671468) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 8265096202707324796972) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 1144030862041104468) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 1153049057351761932) (lf 2056371) (lf 2056371))) (node (node (lf 7969822190145161576596) (lf 116557159006292) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107771) (lf 95665028546606) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905638552) (lf 9372081019704308629600) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249067199) (lf 7010456384819777716246) (lf 17249067199) (lf 17249067199))) (node (node (lf 11476967587) (lf 1035923578652311582) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 138546787516470) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1022431474689376278) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 1153018272367902752) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384601) (lf 3391859) (lf 1153035866970128452) (lf 1384601)) (node (lf 130304812916909) (lf 126451891093534) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523139655) (lf 8412724216084984234060) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906676909) (lf 140752723771472) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 102263507337270) (lf 1543675923) (lf 1543675923)) (node (lf 12685090965) (lf 8412724198492798189612) (lf 12685090965) (lf 12685090965)) (node (lf 1098997070630109380) (lf 116556286525524) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007269) (lf 1153009475066789902) (lf 2007269) (lf 2007269))) (node (node (lf 1812111373) (lf 7516930053) (lf 1812111373) (lf 1812111373)) (node (lf 4228341791) (lf 102262634922038) (lf 4228341791) (lf 4228341791)) (node (lf 8389402709) (lf 1022395190134030348) (lf 8389402709) (lf 8389402709)) (node (lf 3547567) (lf 1153022669743390742) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 139646432886814) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630151028807) (lf 7896161328929044070458) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1022407286104293408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 7674728328156437577760) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 1153049058693939232) (lf 155659)) (node (lf 88859811120682653817520134) (lf 102260621656094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 954865383637680186) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1022421579755667488) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 3375481) (lf 1153049061915164752) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 139646433361950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 9371954907919625748556) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 5682263784414951669772) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 8926216246) (lf 14161191059) (lf 14161191059)) (node (lf 12684927125) (lf 1026915281094344748) (lf 12684927125) (lf 12684927125)) (node (lf 1098997070629994644) (lf 9372081013107238862932) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121147479) (lf 1153018271159943182) (lf 8121147479) (lf 8121147479))) (node (node (lf 499739) (lf 1026943869403299936) (lf 499739) (lf 499739)) (node (lf 4228243487) (lf 112156226453558) (lf 4228243487) (lf 4228243487)) (node (lf 8389304397) (lf 1022407284762116108) (lf 8389304397) (lf 8389304397)) (node (lf 3260681) (lf 1153025968278323222) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3211601) (lf 7010609521500759752752) (lf 1335443)) (node (lf 3825606697) (lf 1144026463994478622) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1008908579166224442) (lf 5973352521) (lf 5973352521)) (node (lf 128108541542600) (lf 1022424878693253158) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 94564040228908) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 8412679181188222074958) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 8559982881516640485388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517438318590189256710) (lf 1135009369605242938) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 7527109347266800336942) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134471) (lf 1135024762164019286) (lf 14430134471) (lf 14430134471)) (node (lf 13872496543862660726840) (lf 7674539170375017906196) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 34636831121431) (lf 126452897874022) (lf 34636831121431) (lf 34636831121431)) (node (lf 17047216314) (lf 1135023662652096566) (lf 17047216314) (lf 17047216314)) (node (lf 6510223393) (lf 1022421578547707918) (lf 6510223393) (lf 6510223393)) (node (lf 3211543) (lf 1153012774407028762) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3473755) (lf 1153040263674527792) (lf 319495)) (node (lf 3959808043) (lf 1135023662652096542) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 7896134317226884448332) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 1022420481854636088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 116557158711326) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703087) (lf 7822338316140471222316) (lf 7583703087) (lf 7583703087)) (node (lf 1008921229322190992) (lf 8412679184486756958292) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 6936804511016068513804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 1026933973664432206) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 927837186790375470) (lf 103916399583387) (lf 103916399583387)) (node (lf 103971162662587912732344344) (lf 139646433427546) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1139548161054703804) (lf 7231952420594004721684) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6509830169) (lf 1008900880973791262) (lf 6509830169) (lf 6509830169)) (node (lf 1441184869865881632) (lf 1135030259721961526) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1892579) (lf 1022431474555158548) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 8560262112390119358490) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3359083) (lf 1153030368875036732) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1035951066443415582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 8486466156383682871372) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 1022425980218163268) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 1144008871808172037) (lf 9731956877) (lf 9731956877)) (node (lf 3691405347) (lf 8265105209906579554348) (lf 3691405347) (lf 3691405347)) (node (lf 5973385285) (lf 9298167936022699835476) (lf 5973385285) (lf 5973385285)) (node (lf 2007157) (lf 6789077437138304417806) (lf 2007157) (lf 2007157))) (node (node (lf 50031738740763) (lf 1144030862041055239) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 6510305365) (lf 1144039658134306916) (lf 6510305365) (lf 6510305365)) (node (lf 141304359002337) (lf 6493974572352735019030) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528357437477) (lf 112155286749214) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 7822338323837052616762) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 1022405086678351898) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 7969822190140798730272) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 1153025969217847332) (lf 548883)) (node (lf 783718705347707014) (lf 102262098051102) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486430125394151096454) (lf 963872582355566650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 1022435873407041568) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 6862972516317008347180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 9298185946023162839116) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 6936642381429482881036) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 8926462006) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520901268) (lf 94566053969964) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 48934106488855) (lf 1135024762163773526) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1153025967741452302) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093911053) (lf 125353251962980) (lf 4093911053) (lf 4093911053)) (node (lf 34638576148511) (lf 1135019264605519926) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101255887) (lf 1022420478901846028) (lf 15101255887) (lf 15101255887)) (node (lf 3244301) (lf 1153040261929697302) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3359063) (lf 7969840213335401267248) (lf 1089541)) (node (lf 11879653543) (lf 1008919572671741982) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 9371972912422530613306) (lf 14027399367) (lf 14027399367)) (node (lf 128108541313192) (lf 140752723427366) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 1144008871808253996) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1008919572671840334) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225344864161882050265136) (lf 6936696424625011425292) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117657945956486) (lf 963882479369502796) (lf 117657945956486) (lf 117657945956486)) (node (lf 8120639513) (lf 837765194242801710) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 1135030259721961562) (lf 14430036119) (lf 14430036119)) (node (lf 1007675) (lf 6789122476433113088020) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870927) (lf 138547391594608) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228358193) (lf 117655261069366) (lf 4228358193) (lf 4228358193)) (node (lf 15101272225) (lf 1044959917650018318) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 7010591495007622332442) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3514795) (lf 8560136028093227171896) (lf 1368199)) (node (lf 11611234467) (lf 1035945568885194782) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 9298086866831360507980) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1044959920468590648) (lf 1941707) (lf 1941707))) (node (node (lf 927837190347636870) (lf 123154362794014) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583703057) (lf 8412634126500250615852) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 9298122900026426048596) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 1153024868095590412) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 116557158760532) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 9298113871936450363438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509781) (lf 9298185957018279116896) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884832141374) (lf 1153025968144105492) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 123156108083344) (lf 1144008871808172062) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 1135032458745249846) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1022401787874983958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 1153012774809681952) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187973) (lf 3285391) (lf 7674728344649111994430) (lf 1187973)) (node (lf 97318390292621) (lf 1144037459110920222) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 9371909871923351961676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501029) (lf 140752723673156) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 954858787440328750) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 9371909854331165917228) (lf 1466515) (lf 1466515)) (node (lf 119311307530437) (lf 1026937271326900308) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566565) (lf 5903651735997144842254) (lf 8389566565) (lf 8389566565))) (node (node (lf 12483518602) (lf 1026938371845161046) (lf 12483518602) (lf 12483518602)) (node (lf 16980091067) (lf 1135002771931463726) (lf 16980091067) (lf 16980091067)) (node (lf 6107603021) (lf 1135033558256975974) (lf 6107603021) (lf 6107603021)) (node (lf 17249059040) (lf 8560009908611962896406) (lf 17249059040) (lf 17249059040))) (node (node (lf 11611185315) (lf 6040240158) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 918836586081779770) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 1022420479841370138) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 7674692299359418548256) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1153024869840420902) (lf 1204357)) (node (lf 1384489) (lf 927853678659469342) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1026922976333479994) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 1022408385884373028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 8264925065921484406828) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198023) (lf 112158240014412) (lf 13893198023) (lf 13893198023)) (node (lf 8523735087) (lf 1153002877862707212) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981044251920580612) (lf 918836587491065914) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 1144008871808794668) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 8486529212276024311894) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 1153040261392826382) (lf 17114783975) (lf 17114783975))) (node (node (lf 172045) (lf 125352379449351) (lf 172045) (lf 172045)) (node (lf 69823216705567) (lf 113255738097718) (lf 69823216705567) (lf 69823216705567)) (node (lf 15034138830) (lf 1022431474018287628) (lf 15034138830) (lf 15034138830)) (node (lf 3260687) (lf 6936696432321592819738) (lf 3260687) (lf 3260687)))) (node (node (node (lf 565253) (lf 3178841) (lf 7674701315354766327856) (lf 565253)) (node (lf 12416524453) (lf 1135020364117164062) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 9371981919621785370682) (lf 14564270277) (lf 14564270277)) (node (lf 1007725) (lf 1022424879364341808) (lf 1007725) (lf 1007725))) (node (node (lf 43433863553039) (lf 113258757996549) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 8264979109117012951084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461298487312) (lf 113257751461966) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958563) (lf 7969714092754625363980) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 1026932874287022156) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 837765195719196718) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 1135032458745249882) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 7969714097152671875092) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850933027094542) (lf 139646903238776) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228259873) (lf 126450683035702) (lf 4228259873) (lf 4228259873)) (node (lf 141302345441489) (lf 1022401787740766228) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490079) (lf 1153024869035114522) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598023) (lf 3457381) (lf 8560145035292481929272) (lf 598023)) (node (lf 11745452171) (lf 123151745499166) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 1022425979681292348) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 783720902088310828) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 9298077842039919706156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916739) (lf 116555749474388) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 1153030365653811212) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 1026937269984591879) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 963865985285799982) (lf 1548349) (lf 1548349)) (node (lf 123709622493385) (lf 1144037459111051360) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358953151) (lf 1153040261795479572) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 123156108083344) (lf 963865983540641822) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161633475) (lf 1135033558256894006) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 1022421579084578838) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522861) (lf 7674638256163890004000) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3457393) (lf 1153035866567475262) (lf 1253521)) (node (lf 97318390243469) (lf 1135032458745249822) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 112158239834188) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315497005) (lf 140752723689542) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 95666438078510) (lf 14027071633) (lf 14027071633)) (node (lf 12685041813) (lf 94566053789740) (lf 12685041813) (lf 12685041813)) (node (lf 119311307415701) (lf 1035944470581657684) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549845) (lf 6789122473134578204686) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214813709) (lf 1135024762163740677) (lf 2214813709) (lf 2214813709)) (node (lf 1564735) (lf 102260621656118) (lf 1564735) (lf 1564735)) (node (lf 745549) (lf 138546787582064) (lf 745549) (lf 745549)) (node (lf 3326211) (lf 7010555464011580047382) (lf 3326211) (lf 3326211))) (node (node (lf 15369347237) (lf 7516635166) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 7822347331036307374138) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777063) (lf 1022435873004388378) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 7969849211738563002400) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 7674674293757002055728) (lf 1204359)) (node (lf 7046766631) (lf 1008918473160097822) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1135009369000984634) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 140752723410980) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5167521805) (lf 3441021) (lf 5167521805) (lf 5167521805)) (node (lf 91277957943849737030778894) (lf 837764092583657516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040714383) (lf 1144026463994839116) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 6493947545257412608012) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1008908580038639674) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 95663551856686) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667287) (lf 9298194958719975735382) (lf 16577667287) (lf 16577667287)) (node (lf 66527500640313) (lf 5903651739295679725588) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18144022454295) (lf 1144039658738401380) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216607263) (lf 1008922871206674486) (lf 69823216607263) (lf 69823216607263)) (node (lf 17047404750) (lf 1022399588314824718) (lf 17047404750) (lf 17047404750)) (node (lf 3277077) (lf 7969714100451206758426) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3342681) (lf 1153029268558086192) (lf 1613957)) (node (lf 15637881001) (lf 1008922871206674462) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 1135009369001230394) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 1044959919931719728) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 8926461959) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 837764096744439852) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 113257751642190) (lf 123709085556937) (lf 123709085556937)) (node (lf 974931) (lf 6936768482219049484300) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 112158239719431) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 7822338317239982850094) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 8053981274) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975724) (lf 7010555462912068419604) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214846489) (lf 837764092583575582) (lf 2214846489) (lf 2214846489)) (node (lf 3825606689) (lf 139646433181750) (lf 3825606689) (lf 3825606689)) (node (lf 1153045214162190496) (lf 1022418280415428628) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227941) (lf 1153029267081691162) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3424615) (lf 1153049060304551992) (lf 335897)) (node (lf 26941055082509) (lf 8053800990) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9298113888429124780108) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 140754334220348) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 954857687928700972) (lf 5435957261) (lf 5435957261)) (node (lf 97318457376912) (lf 8412670155297269645356) (lf 97318457376912) (lf 97318457376912)) (node (lf 963886882651390098) (lf 8412724220483030745172) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859795) (lf 1153002877996924942) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 116556286296071) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 95665565417518) (lf 4094124077) (lf 4094124077)) (node (lf 977398781112287384) (lf 1035953266137808996) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114783983) (lf 7674539171474529533974) (lf 17114783983) (lf 17114783983))) (node (node (lf 11476983971) (lf 95665028186142) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 139646433361974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497435301) (lf 1022435872735952918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 6936804522011184791584) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646745) (lf 3424627) (lf 8560262135479863541828) (lf 1646745)) (node (lf 130304007577741) (lf 1135033558256893982) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 8486511192379956658252) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 1044959922616074328) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 112159112134710) (lf 1812127763) (lf 1812127763)) (node (lf 16443220153) (lf 1008900882047959084) (lf 16443220153) (lf 16443220153)) (node (lf 972894631594852500) (lf 1135023662652325972) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007253) (lf 1153011674090078222) (lf 2007253) (lf 2007253))) (node (node (lf 4093861909) (lf 8926396506) (lf 4093861909) (lf 4093861909)) (node (lf 8523341883) (lf 1135009369000722486) (lf 8523341883) (lf 8523341883)) (node (lf 794709) (lf 1022398488668962828) (lf 794709) (lf 794709)) (node (lf 3383707) (lf 8560136009401529499670) (lf 3383707) (lf 3383707))) (node (node (lf 56628540153895) (lf 918836583665713182) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 954865381624414266) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 1022408385615937568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 1153029267484344352) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p29398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc439f51b58e5246d2433c04f10cd438e01f90e28ee71dcc00951c7818e024c588c0950cc52a6e58882c705962a6a588cb6b05822c428e2cb6f058e35da8e1c4110b920f5437251c18cba096c12c86e509b7136c26e802ca37f3fcc83485a920d5026e32e865b013644628ded01120360c6c7ba51bb9fe641441df9032a37312141e9840ea36f025406451b58e5a1cbc60f51b39e1e0a5480c51b182b2075a8d6d1ad18be15cc63c4f339d62065c79951af803a007c0b551ad8b1215dc66d51ab837a072c53651a9807600fc2c5850512c921468468850a34b170c34987132349469e12388a7872a229a8d2c2010be1229e34b87ef8e52229a3bfc77f0fdd468e377866f0e731ca439c47d590f21f528d0c17d1bcd467e038806f233b16bc0ea519b9f263cb40be8eaaa11f423c1e1426d84da198a880cf3b1d7605f47d148a78e724404453482190f220828ccc8a5100a0f02896c729225a1ce28cbc24506b2458a854d0a90d8d465610c8e2ca3134624032485f898e1ff240fc85f111a207a42bc87910ad1e4e02188950f2602f2347c68f0bdd1e16442878500c9464e1fd84a0a2ff01948bf81e8a3231bbc33785c106220c3c0f283570ba61ce442a888d113d39961da8e64a31f0a8c108518d906e1e9644a87a490fb227443e86c6a31711fc28789448f37225c3cd51898f1a1e0a8c3c0fd024d46160a7812a8fc322343f0487f911a21fc363483b910a20ea8c1c8950f251e3644b878ca30303dc041517f8f7a1e0a8bec54d0f0f01943c3883ca2f720ec4428828a2f31cd41ba47bf910a1efa4cfc99d133e020a8bbd08f078105be0ad808282db05bc010816ca2eb04e40a385168a0f0cf48b7856489ff13fc3678506a2e70f541e684fca2e301fc26451278e661a8c893516f8ff2201c425516d8e661c5c34d8764a2d71cbc1c89130a2b31c548ac51038e62440a8a2d1450ec920c644688309047213c4115169900e1fe28b3c7e310c321e443051058e5e0e4488248a7914e1fbc3a6c72b0e9a1b0419c5165898e22628b1c72f06f244128b0c0f90996457e04082e0a2bb0df4848515b8e6a1d04368834ca21719b4885515982460c9a8abc3ff0bdd45562d584fca2a70d9c16083c4a2a3112c237514f8872020a8a6c78700c9452e11c862e8fdb21343f6514989a6145a8a3c5fd0c591dfe3bf87d0a28b1b5c1a651438d121d2a435c86b0c8d226e0de8123017206da3bcc7791135450625386b0a27f0954331513d87de11ba89dc6d10dc61402420c8a910811d463958750a27301ec03f81cea26f1a543a85135878a44ce44d889d0ffd44c6387874ea25f0424098455d8dee14022adc55b00fe157216ec4d709b200b216cc2dd00f20b62229c6970e561c3c1cd874c88a3114c228802ca25b1f6c895c72b0e161a3c3a645f38b8617ca894c5c70d3a102c38d8606a24f0e843b248678b8e172c10848498efe219c323477b8ef62122892c89d10851d1e33e873506e21bd43a35123889e11340165121805205aa88fc6e507af02641eb81110059447616586aca2371bdc2a78500a23317242e5802ca22f1c343a55115913622744395113a11a21c2888c68321b9443e344910d8e561d32885c2cb0d6144262e286f50cf2178a883c25505711f6e88088a68efb1df43ed50ff911a217a434c8690c8d1d4e3a990ff0535441617283388e971cac3a551038dee1cfa880c8a911311f6643c87d8a1ff1f6443c88aea1fb083c34f8212a1f701943f5878790de1e1a18ac3cd081d0a9e02785f7054e0842185c30b0da20c5287cc0f503ad43de027822f0546083a053c03904f6029a082c107020a1b9287ac2eb069943ce28d851f0dc943c601d8153010543be2fe843321a917fe2e385ff0cc543b637e830ea1d7076c0fc50e9861e0c2c37e82390c59439e18786ff0bb20fd2872c05107a6112c20650e38b8a17241f950e18cf618aa86fce0b0836383224bc49707a61032844d08921be104c208848b079a11ba86fc42d085e11ba844c4972111437639a82510cc5436e34e90d98896198a86bc039050611b405550d5809e4352765c5b51d954356109802b0821434e29685270dc943460ab81cca19f10bc24584c8a19b1d741d383a906961a7c15b50cb80a210cc04150c9a00e1aa480150c784f60b82862c75d1fb9430e2e387330e2e1b92860c281217142fe85c80a9217b1a0c14450bb81de073285cc039014d1ef644b87bca167013c85950b5845a42d285bc15703a942d602781db042542ce10980190105205644a8814a16312fc04147f18fe222743da50af8e6219e437a8740a15b1cac387839d0ea542ae44c877f0fde21ec19c86430d8d18d631a863b0d8e0ce4854c87f111a1fca263c8a90fdd130e261807b098d426633b9098a14f0bac18945e18b8a17821afc72b072e05841af82450679429645983c5100b1df440250a382ce0cfa0d9c123036542860fb909b8b8a0fbc2f446338e56426c3bf8899212a1fc43bc88ab0e9e1d4435a86330e71425619d86bb2129427e455909d913a1fc284dc72b0fde229c19d86c10e9d42660508266a12f1cc43a35095867a18ec39c50938f2622544124869913a21a2848c72d02ce0cf2847c7fd211b22a4453508b8dee1d1a0e9c36501423aba0e8c1d100ee074a844c3d3082918a603b807d05c1189e31380810c51) (ReplayFast.packedGroup 6 0x137e1ea84dea4eb453493a52798e061d3a93bc11109be00940b5487b874221ea93ac83d0a9149ce084812ca4e307440b68fa291070d74441526f8d021d02936c6ff0dc949ae03b811c8ea71a5c3a9526983ca174a205c69d0e36102c3015267887e18c2932c39d10b5498e322833ea4c30e7c3a7525f849a0ae292ec6fd0dc9496e1268662a4b307dc189525785d6470487a525586561c92929c3450dc91df67fd83431f45191e3be8646a39f1bf48e752518e361b92927c67b249b1bf42f0524b811200b2924c6952159145e091853b0a2d491e09183ff0a3149160a4812aa34b07dc2f151678e2608048d291670641490e1c78c3ca483182430250a18df6428291fc0b90d320a7291ec6e90de233f291dc123229148e6172833aa46b053c097514587320e3c59b511f8cf607e25e1c44b0b2d2e8e30485e290f71a8c12a887a93ef27dc5e18bdf07162ee45d1923517b61c0c3a788ab213a15dc5c5867f21160d5c421836f16f52f0e91a91450ece2f0a3adc75b0eae447c86e4ba397462ee291bc07b03a948d65ee8579177148ce3228564a4631354280522f8dfe0c3a916c157066548ae03b84caa453058419d522785d60c3a912c34302d9488e0a5812aa44307dc90fc67d0bd1487603b8562a4370dbc84b521986b2091419e521790aa1fca90ac343074d484e17586e4a42309541d44bc3978615b45dc40938126033a907c25121e9483612c825b05b9482e04690b8a28b45145dc52038e06480a8a2d14524152e8e2b98ba2a4172ee42bc8bdd218e48262bb8b8aa26f0e2c89b52078cea0d9c39c5205a13e1d3a901c38b0e9d480642b85d0a3ff07447fd51fd87f614528fdc7db0e7147e634f8602a3ef0f3420651f58e72459419d46c7906a1b1a8f9c69b0e2e10c421f8602a3e31a6c38b86070c0608cc3185145a28a15e45ee51458ae645128f7c4d509f947b60cf8f868187095c06182b8a3d708cc10751e987be1fec03251e791021c84417c82f110d400680290010a1e3dc28f2c3290619478e04880c6a3c31de444451df829a04aa8eec23f0c55476e375860d0e45218e11f862e90471114269885d10c6449441188350aca120c0d58518a3b31e0c3e68202a3af0ae415d82530425475612a834ca3a7024406751d1a00e401438f8feaa39f07dc18651cd87de13f28e5c1290f4a1dda8e4c3ef09aa153c37d84fca38f112c89ec67b2279464604880c8a31f022406451878cf61bec1f785e0a2af19e488151458dee2e8a898c0ed0199439e33f8740a18f19fc39f50bf81ee073a851c51d0ac1425637a86790e7d422677e81a71dd922a611e862a913b1bb42a18720913708f43174897879a104244ac729232122361c1889a8a0f1cbc28347538e561d4a445c03f21cd221602591c68c6f00e485f46358c6e18d2441c72921292206388915690f71ccc8a2487980a2422243bc72f214521be02291868d1f170c347486d809e463a42dc72b2261214e07890c6867b1cbc19e45d18b8217422f7c5c30bdd07ae01a81ea83db00d40f641e9806a07a21f0c03707c10f7e01b83de87c700dc1f140a38062028a094c0450251049e0228126824b011409241178066045a05dc043017502fe02180be817b010c05e40c180860302102c0470409081e02382068407011c10143e5806e0f92104c0470411100e0248402880b0124202440180921002203c049080d1d3e395874e8be3170c2f847d3913a1f4a427c89d10a51e264548788905f22a442d482b915220ba3d9c8a90f65203e437880e8f9721bc3e547c190de1f023cbc86f0f2d2066437882a901b21bc40c4807910a20323e4c8850f911ea644287a88f3b22143ce47e7900e1f9a3ebc8070fad1ee640387b8906b213c41a47b7909e1eda3d8c84f0f6121ae43c886a90cb21e443b4855911a222a409c88d10a91fee3fd8812909b1fec432483f8ff620fa416c7fb105920763fd881c8fbb21343ee47cd909a1f323e1c84d0f851dd644b87749017225c4054773912a1dca3e2c8950f891b1e44186c68f172204363478990f61b1a323c86d0c8d01963c580648f071e2403247818f0601923bbc78100c9004e3bb80128eeb1dd400947f98ff2201c459910c90870e5c0b3833b0d8a1cac19e86450d8218fc88688ab113a210c2b251378e5644da19cc72f06710cfe397833e86771cbc19d45658e5a15922e9c5c10ba546e602891b8a36f012c8db5185809a4612153c22f054d43f602790fc814f03c4053508b8e62422a18ac051062944be026912ea1eb1cd487a449780a2125a875c22d21d543be11990eea1af03cc86b420f809e083a108c04f0421084e0278212842b013c10a441180a2104220ac0510829103e028840e881b0144206441380a2104a3b2c7330ec907e601e81f886ab1cd41aa47438e621d0a056c039015902a601c80a883c7172c0f143d98b920f6208ec03b0239032e02580ca819f012c06746078b8e181a096c04d025904c60268130825f013409740cd80960332063c04b018d032602580c8815700e405540af807202ba095c04d0255178e2e285e28bcf17142f346058b8e1812301c5c70c050fce01f83f287e300fc1f843f7807e0fda1fac03f07e90fe601f83f8869b1cd41a6434f8e6a0d3a1a8c73506a10d4e39a83528bcb17142f245e98b8a17a23a2c7310e891d0639887408e7f)) (q (ReplayFast.packedGroup 6 0x45a0f0c1e102161bfc0238f0100923c4c6d98db10a55015e08584e100aa015c0a5814f1dfa3c5c963854c83c307840248f13086210b403f810b0dfe140c26a84d90259078603f810b0dfe01247898db31b6204040f08f0b05ea137a0f0c10b00923c4c218808100fe01ec37f81e092bf08cc8a34957879a0fd2085c0491e2614bc08548bf901e20f2085c0471e02012478990ef1e3222fc78b810b00fe0204216812d1e22040476f84eb12be1c7c1998f0a821722fc78b80491e26011c78090ef1e32042c0968149029a3b7c785871f09d2257a085c10b0052040476f86fd07ea3c44275895f12ae1c7c2e78f0b06063bfa45fc0491e26053c218855e8217011c78080491e2636cc6d8810b029e1494218852b825a00a4086860108211026300821283c3011c78080491e2636cc6d884090426009c0f084df8a5604b2204cf17008e3c040248f13009a36cc6d885fd0c023c64086871f025a22fc20480828217137c77e814b008e3c040248f131b6636c408586010a670434095410b808e3c040248f131b6636c49118029004e042c109852b0102104226fc0471e0201247898db31b62265c295896d0c02043426f86e48a5714ac29986e4932f011c780899703c24e749518f0aa73b0efc1da8f0721ee3c3a4cbc22f04623c1c1df8f0a92db3c5c0238f0100923c4c44b8f11216a43bc77f85e71e32173c4ab896d0a76265a86ac07f00fa43529cdc23104254e66080814902594b1e0248f130b4216a478a842f258e14bc014812d00ee433a9cbc6f7218d4e5607890b8a7270bc412c834ca3d7181c8f58602a72317a411c85e0a67f1bac99f538f81de11d29c6c0e923c54e2e07a91b0a713134c2b253878e1e44329c2c36f25c54e0e2e3871b24d94e061b78744a4db1354936537fa3f61d2a440c5c311014df60a5812ca6f7219488e5379a40e445488e53779fae3fd41d98fe4a3cf1a2c2e1861123cd4dd60a6812ea6e7228443286aaa327464c28c53718c2e1c8286dc5c721b54dbe0b38f64a6db22b442a8720a1371bec84d536b870a44329b4d33d0e414d9e391936590aa21d29b1c2cb04c54476336911ca6c3185c356445b88b60992424c8490fa14d7e344837f0d794d761958379232e4d6e42f83c0a6b30b2c1e053578d1219ac25786aaa6ab1d9c881535389764542850c68321414d461ce81b2a3cb22bc456885710aa174c39181e523c94d3e99a88aea69b0fbc33d85e9060e14129a5c30709fd4d260de838b214a44325afc6690af20da439c86e916bd4d1e17590a7061a054c08e53458bba140a427c84f10e54ace95988aca687185c2e9933d0e454d0626a8560a67f185c2e8533d909e2222900d201111d49a642b9268a677056485f5339a11a443299bc609266b2194356533387de14128d2c67d2349495e39a9256a66316e40e7528d820a4c8a872c411081a4394946410d821a042c372532f8112039c85c80a9257a031c996c44b0d4a4bfa995d31d0eed4ca6275932781fa045a23cc6490cae11ca238c4790c9e11c2992c2f104b20d4a991c151023920463e18810a64317b4102531f8cfa178a3e7c5ed040a101c40e87cea63b1f141018291018d4c6e01880df0eed4c662ea846907e5148e2fc852308214c5e328866108e9438637e85e8a1b310cc2fe90e121b2103a3d7c81d0f5d4c5627587dd87960f7a168c7830fba0b42989c38906f60e045c0530ba61618ba988c0f909954c3e07984c8a61b0204985c07d0ac14c2697084caa4fb01f493e5307824a003410153058d921b54280530382b248dc97c53018c92195c23a52ff8d06496a97ec5a103ad4bee3fd87a2a5f305642b04d1d8c16347297bc4c70ffa0f0a97ac43f0c5d4bce0ad83328f27021c3c952f182124612977c0ef23614bb620f8784a5d7020416f52e982464a447c743c7878e1ab44328802a5cf193c3308288a5cb1a04971c6f9212d4b86232846d0cc54b7e1118035008a04e48a644f5828203f4287812889df13bc27a86e4a5bb01e4317478b90c21e2a96dc577143d4b662ee83f4a5af043c37243098612041296ac22d041d4b4e2ee8630a5a313dc08e52cf80f218b2966c5f90c594b2e081811ca59317f431752c7891614bc20652c5811602a2961c09702d54b0604280bea57f01dc2b045d98bb213d41fa52bd8112039c064474da11a131c3a652bb8ffe1ff484e908d0e991af639786bd10d61fd4457874c8d7b1af4361910d2573427c19c52b7846e07e295ac1a5026e12dc07f87950f52049a8a7c03f229d003e8a680650f562074094800f08014ace42a8722912320d444852b189a6133c66d52af8e121c1c5d852ad8f12221a360c6c1067112de04380bc896312c402e84b6a557109c73d52a982a60c4a953c2a9075138ae7398e2b0bda39fa952c07f01020cca94fc079253d4a8e0a68332a5434a8458a835d157d4a861b38359187d4a7e03b8332853b091c14e529d80fe0cca44bc42d112d4a6e385912b23b64a6642a88aca52f07640f4529584ee07e2908c35324220d3a949c0ef015d4a460a5812ea51f03a4066528d8d3a198a945c08b02d54a26048816aa50f039c05752858d2e443277cc1ab1df14a0e37c836f05d61d0432883528d8f170c36352818742095489386d706a949fe1a783510dae19643b24abd86b60d9455e527d80ee0b7a93dc25506a9) (ReplayFast.packedGroup 6 0x38c471981170f321e8c41f810720521764817850f03fe151c23d85a10872007c00b802700420b7417786ff06261b942ee862d0e36165a2ecc439005238cca2985d905de0c4c9c185dd0c59041e07d805f00ae138408b879f101e51147ba8063042e38cc1e5945907c640bc2e69453087e18b4177938280af51147ba82170052015c81582ef28c2041c79e942506264b64814945528b30f2c031805f28b24ca427585cd0f3e203c1f15425820e3cf4a308057205651147ba821700525092a32c5eb0425509637e945720525164a2a4107a8c20bbc10b80271c6238cc0838305284a1b9480894638bf6084aa2cc50f00c6017c99484eb0f321e7c3d18815101e20fca2c8546a8c340c41129009042e0c0479e922d28b706347e95455a5e640ba9dec1891d7d102645f8546820b17f41094057842e009c7188e3328b640bc02b81051e7a48b41998fd305de0c4c03f84092062087c80882130c021b9408881751f511026a228f7500c6017c07d802925b240a427593290f321e8c8c187a5107e10249de81c50a8d1026a228f7500b600a47188e330a12515420685f908f6500c3728f030222504c7d44105842e009c7188e33020a50942049010a8bf083c808545da8023c0a02bc6cf0d9238c471982f30dfa402410c82252022015c818545b842e4bcaa2cc063042e0f2c200840507be17ac252862d087a40b2a2bc43907e951562198410a8a7056c21f942f0ac1514624e80c8a893056c21f855ea88b5124a22544f803e005c21a9180a89b115ca25c0ef015151260808f3d02123ea4a24814b288d51261159031042e009c10e9011042617f48158029044640247188e330bf6043437f92d920520f2c2f581011e7a018c02f80fb289240bc27581170f3220542028509025d51261119009045640c47188e33042e009c10e9011042617ec08685db24cd511e0ba8fd2a88b406c0a68217066550cea198f02a88703bc85c544181923c0aa1fc0a91d7d07fe10b87a5102a03ec013850f0252101c2f581ff287b084c808543b834a06847ba81091f5150e61e6842d07e150de20d8400a86b08fc0415433855e409aa18c10d025950be2d69032a85b022407380a8a857040409654299fa6064475f54278b7640caa12c21d0432406c1809008a5db01249765423802e007c0415421802a0074041541f820a0472179c30305e61b92a0ec07700f6158426a8562a8370f3c1f9541980920f2c8f454178d3a1812047c08d011e198a96cc43925b1505623f80bca82706ac25b5411879617b420152d182064b42a07c08508be028aa06c6f70e85502e07390b8892b00e407780828913122424a8662a81310ec2db84caa80f10641e5840107be202c40b52e58dd21ce23a6c37f048a1d328d6c37325c90aae8d6858b0af2163462a42a185420aac3315405882e01ec404931508ae02a2969c50f024d4b2612f80a2a2e301dc8b8426980fa01fc964426184c218ec13447c388724b4a0f4c1d90f9a1f0c0f482c10405081e3e68206a807127420641ed843207640f65401893a46429ffc07700f6157a9fec80d229a000c2004211854a084401180caa7f7021c05d4ecda7f60eec1da8ecca7f73b1c1d88ec8a7d74fac0c781791b054fe6144828d01e202a29fbc50f1bc14fd60489118a56b035495a53f38096019c15e82dea7e303546d553d98d523832675c61119d533de2e393d919ee0f7464b8c958c1632529ecc6170c1a324c1ee8cf4a32b4f6473684211cf5385e70b91951c3937260a2813d1b914fbe07393ed8112031a9f5cdef02ee363a9f4ce47031e36329f3c03d00720a3268ec0e501ae36aa68cc5c50b8e348468e8d18a7cb0524080811ca7c705440eb53e181de075a94ec5c70b8a08fc94e862ca7bf1a041b993dd8d9a425a954d2a90665385e112821f1c2d4f6e01b80351c354f6621484251cd145fe0ec917e998f331c66653d7806600dc6e153d585520b7a9e9c01d00ce02a29e8c153279f08ec1994e2d8112032a710ce211c7e086c7164e218452087c71053a788624e9a9e6ce0902ea37c29e5cdc50a1e36d29e4c1811bcd4f1e2de873ea78b052c0e64cf78b8a171c67e8cef99de182c67b53c398ba31643068c56a31b049c8c685469aa3106c3c04d4d9a9a35446a54d4d8c1a18446a64d518c2e35429e0c46f004202a29dfc5cf1c114ef609b81269bb701240228ddaa77713b46e453b9831a3722663c5c50b8e33243068cc6a76f1b4c36f85c70b9214d49dac48b081d39467418e810e3e39429d9c43f0c594ec62e285c70c4d4ebe3ae876ea75b169c2d28e78a75739bc2758e80a753124c95e50e38b8a17241fa939721c54e9e2e385c90a3a10429d2c31b1ba13c4601d8f10a74701943fd83e4a74315b460d539f886a03cc23584caa73b17142e38cf31a02182c67d52c79156427419d51a5831a06446bf51479c9e0efc71f4f1382f63c4a86ac7c50eed3c5e0b18c149e2737e40c681911b96366c788c10301164462315c5c50b8e01fc03e862a9dff0de45e24997887a25b607c84c892bf1bd484b485f86f2465c41cc85f0789078634487032219042e37e91a480af10cc4af4005808a001477640558f0e151a002c0491e2614bc0238f0100923c4c00281e1029a053c86a8f0b1e2e17f438f8f18800b042c270800500aa078408d80571dbe14ae41c84df8f36))) (q (q (ReplayFast.packedGroup 6 0x3ec010801f004e38c471984e9032e3afc997849501de3c0c0ab90b90152406c38f8549106e20f43d2914d02520364065902d21fa083c23292fe81833dd4022805f20621374817842b00c23cf40198057004200a4206847b0b3a03042ec87851052122ca01902d1e0650ec7e981970b463afca2684b28bb300a42aa459d8052011402f903109ba40bc21580611e7a00cc02b87ab229a1556206848b280640b406c8f02818300a4208840d08f63dd4022805f20621374817842b00c23cf4019805701f6009c092848b280640b478180d90eee460ca0980c11f520a441079011063e409c86690328a47063479e44dd9e7a516c1f0c5af03a10bce1f08f3c80c33cf409a8f7502123ea4030817d1d7d07fe21d84dc80c33cf40a0902f027a3f4c030813300be40c4010801f004e03bc24a8431086e10ec8159029205a0f2c242944d03fe205c40584ed07bd07fe1e594110806519480840cb8296055c8de405f9e7a017ca2d828f003e032c274902e819710fc0ff405f9e7a516c79e805f05e63dd40658523051f065c75f4287850e19441474523826a402402b80fb0042009c07790b90c6e097412681170f3e1f0494b945e85e7007c0848fa902ea05f47e98ebf0296125202fc07b082e10cc21e843f087240ac816902f2052050402f82f31ee9017e21f902f087240a4219902b079610f4816841700f60084287805f102a50dc242c47b08fe5102179c03300ae00847188e3302123ea40be8ebf265e02a4781845705e5032e79e80cb1eea0f86084925085e70364a0c42afa8a23c0a065cf3d00ae008400b80291c6238cc08f8135055e40ac21983e120520bcc2118421205e40b426e8fd30b3a432c0ad85f70f5a1f342428f03091e103c06585eb0bfa0a4480891bd0411121609a8423205e005c0148421205a10cc26e8fd30b3a432c2fb87ab0f2e148c02e8021004e38c471981891d7e435c2aa847b090a1234a0986631f5209c4088810f24ba07e22aac017219610cc01485548b3b108481680f3277913760ac80f728450bce7198e31055e40ac1f0902908663cf409a80450066015c00f802700521374291859d00ee03443bb87850f4a1e3c17985d91fa6125407b80e91d7e40b4781940f04ba07e417790ec85e7008400f8017004e38c4719945309b60bca2cec135008a00cc02b80170052432c2fb87ab0b3a45322fbc1591fa6056c2ecc433023e03ec014851d0822500c2fe8f03237a50ec092459d82b23f4c21980e301aa40b4781848f0aab10342aa84c889bb40bc26e85db0b9a3cf47198e31055e40ac1f0902909d604d4022803300ae008400b82ef03ee4ca4187879f101e45341f280d108ae432c05581571d7e036c7e944dd9c6638c4157902b07c240a42198f3d026a011408f803300ae03ec17793290f321e7c3d287c5229a034426e90e9061e17ac2fe86cf202246f40898125041202cca2e44dd802e03448658433005238c471981571fa618b407180d50bf240b478182f3091e137420643e18866008400f8017004e00a496c85dd05ba0bbc37f92cd0dc90abe79e8021003e005c0138029245e0abc81783e120524b6416e86ff0a010f8609a830380660f2c994850f008a015c07d80210f321e7c40a87a5229a100496980d108f602d4a2042afa45e17dc79e8135008a00cc02b8e311c6610fc2ec902907960f843bb82af102a222c177830321d217ac20285090b390f8608f801f002e009c068808302b6056480d91bd1fa60c6410780d528650abe2e683cb026a011408f803300ae009c3bb8065102a1fec1f083e308ae1384157931b04260ccc8de531b887e17ac20285090abd0abe21f811f00ee056c80d91bd0632084c10790270bd60abc2018f0308f611fc262902ca45f107420c902f0bb240a22fbcf3d026a011401980570bee40bc21f85d920520f2c98d80650ff648bc2e684ed07c54c6e010801f002e034404181591fa6038c06a902d1e06124c064525183023ea2917cf3d0bee499c81747af82521ebc202430385de10fc010801f002e009ca2483030c5a136c928488b85de10fc71986ff061e514c9c1862c8bb310fc01492d905de176444545f7826a03ec01484f50f4e1e6c2fb902925b21e8e27081168bef13d43d3879b061304d4994405f826a011402b8021087a10e481690292636501475f4057a88a3dd402b901b045640c402f8433087e10e4815902f20520c24a2c8f3c8613015c80d822b2062088c804821d2022085c0138e311c660c2202fc057203608ac8188223201208748088217004e38c4719805f0613518c18441ff82b2125202fc02900ae406c1119009045640c40ff92d920523cf410e9011288a3dd4031805f01f60bbc87485eb0bfa40ac1e59459205e16742848405102e1e6c27681168b3b157c0ac945a83ff015c177922e820f17dc3174057842e009c0839031043e404410982252012007c00b802100ae0b74270806300be03ec7188e3305de1bfc08c82f32706430c79e8601022e40ac3cc879f0f46203c41f81ff205e056ca17856100f610dc21d9029205a0f2c1ef845708c250fa0ffd4451eea018c02f850f03fe151c23d85a10b39041e00f8017004e008402b82dd042e00a47188e3302323cf4083902b08660414808821920121bfc17985f90a464d143164107822a015c27094451eea018c02f821701f6) (ReplayFast.packedGroup 6 0x4d94a2c545d8c2e426aa2dc66f0dde174aa2cc6172875515633882c104ca514e0bb83c4a1371a3484d543b8e1250eaa28c03d00e600ec038833306154aa6954830c83c707bc0f150b1898242c2a27c6670c2e215c432929508ba1aaa91fd34f0e060ee4a264647888a191c91f5325804e4c92a26c61725674acc0f0534f8d12199c0f08617269d1afe1ae8247234645948b1450782ce1d443a7863f0c7a1afc2835265886610323edc7390fb64992445c6970172222c88640278046009c0b554478d2e0b1c852875090930b0c121884904c94d9e9b386aca2b71a04128915aa88b1f5c45251fba3f64432675c61719d54c260799308a1b308cc86c400f808a003aa1ec66928794b5611e92d48813108c20441e9844607a2a0cc41928314fce03593f28a2f1c5428b51c18e6a47028e1c05123851fe638787f8917f107445f50cd8cd2433284dc66921351d361ac874c85e7036417946378e0618daa09c10124894d3637e934ca5eb08fc97a530b887e4c2a9c3c689270d4c6e215931aa30301348c0405781b2015a964c0dd259150462129410820f08cc08352d382764b4aa07c0d9281d08460758210a62b107498a5321843e4c828edc70523b54cfe0789412a63310f498c448d88661232808c36f20214b460aa92d08f8708e43e141058466041294bc219252d4a56333933e91031a44440486f846a4a52385c13510dd1a3e385868e90db08bc43648538476214aa05c089281551060a892ca800b010c0024957885a255a716c0e71c59488637e9220a87f19fc84551f7885a47da8dcc42f23710c562168314a1d700f487547f987221fe4882525d85de4972a1ed1fb270d50ee1958722a86f46b456e5433a5fe119c145542f837a0f0aa13c3730e89509619581bd1fbd508e2ec8cd0a82f0cac5cf5415887e158a0b7c23b02dd504e11a827705c1494621e9250917f04ec1e5850f07c622fc2a4430582a60c14a0f52138b46484aa02c0f3015d204637d85e683d710942e780a92172115c12e83e5102207aa9fec43b0abd4fee33f9096a77b10bc245841289f713cc27d86e4801f003c9fe80010f5604a29aec04502761e12926d24d03f107ae10f85cf03b207aa158c25705622c429a8c0ed092646429a2c6a509414ca611d927d06654c6e0a3871f0a994b5e07887cea127424c25952d5a6220abc31852cda3e2189a960c1a127f54afe04c80970cc517d607b84ca891b17d4246840ea4bb0bb40165251847a18c2917c1db25a946060a59180a4271084273845d081310241ef51e78e6a484a876c35926b943a617682ef08a1435e15080eb110943361659207222a1ac284dc2c70d5940c6217840ea05b05440e6502b8dfe13f215dc07b257d0ace15d8659056540a65cc8593178d406e2c885931455257e33c895ea02343d437c90098ca2425a7bac8ab213a48e279ed3510f723c0e45990ac8bf317e42374e338b9217141fa488b911606d2718c0e92321222e3db88b0901f03bc3e7c08b217117662b685d88f8333443d2c58b1a5d1e66388853b23cd18de374937e8bf31a0c85c84708bb315e42b98ce68a97453441e854a8b3b13a479e45238192031c23d82910f9d137620694170821121608892d68607189c157c67b213507fe1388662800707fc7e98003051f01f403c81cc83ff05ec7d481030a4503060ec820280c305dc7d4405f803e005c0aa843b0105000e02f81031f52000c0bd8fd280af021ca0a400380be007c0a88003092a3afc08181851f51000e001807b27c6017a001c003284e40ba001c41700f607fc816805f02a204047ba804502063ea402b8021005204ec001902b086610b48189029006e01841578509051e453441e80c1039e1684273854c81831c7c06042af806e04047ba813b008a015c07d81270f5617648a6406183560aba001c05f02023dd409d841700f607fc81681031f5203ec01080270a1e1214814843920620c0c00184dd102a1e9496981ab1e060184064847b080d13760808f750276105c2ce430380be07fc8168485205210e481881011eea143c09d841702a20c0c41b85a309ba152a242c1011eea143c20b807b00420f2c2fc8815090a10022fcc03702023dd409d859d808a015c2ec877683ff017c0a881011eea011402b801f002e07fc07b944f205e020c814813b082e10f42178037206240ac28783cb060620243bb84e70b390c0e01388150605167601083df08ae02a404f8ebe85e706bca0a405f85e6017a2aacfa9288e3cf226ec71f0666406a181c06108090a3e2aa842f205a037c06c8ebf1e06032e24e92bc818348b480d40618bd617b4a1e405f9eea011402f903109ba40bc21580611e7a00cc02b8027018240ac287818d1fa60a3c81480cb01a203bc07480f725da1ddc75f8f03205a1e5440a847f2582101c14885ed28bd0a3e26e902f00be40c4215806106063cf2065cf3d0042032c816828f08d602a2065c05f2062137481780611e7a167403f80ca8b3b10ac02b84e90b3903067ba80c1085e10b481690290bb213748178f3d008a017c818842b00c200cc02b914d0f3e4ca22cec045006616742fc8fd28b3b038c2ce45f9808a00cc2ec85f7a5fa01522ecce311c66037c06c8ebf265e3c0a060cf3d031a03047e9459d8b520152060c0c10a123dd4065c04500be40c426e902f0856018479e803300ae)) (q (ReplayFast.packedGroup 6 0x6f442f50098c520afc3b393cf2012527c8e2835b06fa05840de933d078a2ab4a6687fea38b0dd45608b7f06ca5092804ca1328f627ea5a2c59d057e1d9c17f94d3168a2a241be835b02c206f41e287ff213a48e45f0482387fe208c4404b4585fe1674a6982bf0ece1bb48e28a8513f6483c1ad8379168a40241e0863b0c7e29dc40193370215471617f94d3191e1d9ca404c8f82c24cf25a2c9fb241e4d6c8b141e3849e078a2cec7670e660bfc2708b450d4616745098a85151227ec1bc947b06b6323c53b926902ca2982647c24d2866521a2ced4cf0ece0bfc64783750b3a0d6c8e28d77162a2f840de94af8596217a8e2c161267a2f741ad933d1f520b2c556459d8ece0dd42708ac118760d94165859c991f1d9c64785731a89323e17f94d306fa323c4fb835b02c24712647c2ff168a534c35187670e6615cc1be824d177a0584647835b24d234dca19c683049a171491081f72865323e2708c8f290f171433e9221295e0fc264cc2cb21d9323e6478d410ade3262a3dd48721da273299ec35b06fa47160de832b23894bde0de91c5a5ee48e2647cc8f18f234dc8e28bbc991f1bb4268856f191d4ab601e8039050d471637683dd28b24cf494a4c8f991e2e3c2e0872f05ca4ab25a2c2ff0ece51ec3b394c7168a30fc54491c529a12d163b394c7168a30ec542824706b60584a5e4b458ece531ca698b45058e5346123816106b65344a6254d38ece15cc60f445988b21ac2a68c7ff213a0cf2a5ec1bd067a131c3fe94c507860caca5e54cf85fe05b2a65c025299512fe25f83f487e34884085843907e14d863339360a99b427490c54c7a98e284c1bd89e0a99700a40b954c9890a05caa63c37d070e2cea92cc6fd24b153161c394c3837a0f1233bc0a10cee099263dc07d00ee0b5a5b9c23b05ad0bfe17f8c7b0eba2dcaa60c1991c0952fe1e78454a97b2f741638b2296e73d145b954bb950a0b1c4f0520f95120cac4fd415382a64b2a7d7c25105d60db41a94f4586da483a764cec91e8a05f47d754b989a245062228564a18b1a2c8a045e38402178a799c6110d592dce3b38b731e662a6c813c3a128c13cce8628b730ece3ccc1d082d9168a06f481383650ae62be2813c4e100063f4c0b582ab0ae616f404c867b1a8235145de8d370dda4022799cb7328c243145b9876705b23ccc81381bd296f0d944e654b5874209541a852a380f24a8aa43ca850596273281acd771acb35943068d6e9e7f185c6b94b73a18a0d1c81a86a306863cfc15f82b90122502c2da816b02062dca79fd0c5068613842da8f3f0c524b5c9658b72a06b43143b382d915363cfe1a3834309c216b43aa8591224240e4a4384e709d240d479f83f500fe4b2a862c76705d649ec54d82d90b6a1d9c2b98a61037a43147ea527b874249eaa59d1ad0ed152c693e949ca687199c9a1504b811e02a280ed04b203a0ef47f052ad8e124ab4a2c428da7f2022c146484f8cce185c94a884f0d5931ee63d8768a95f0f3c33154ad81e202baa55c6490cae11baa38d47106a552a621b83f498f70dbc63d5009865651641e08805112531ee37c8c7a9d230dbc17586f920120d4a5b7cb6f031a3a42817c68d0d5916760de80031fa616ec991859d205d01860308fd2a243009489041839f26060c755406180c23afa799c4e11faa510479954a780ca20b4259548380f64e4e03f81cc9e673cfc7ea84e90b7640e2748cb6f03023e4a5b9cf33031a06447484b6f9e4205ec7964b6d8e0e14ec3924a9d96da2a7458942ffa9060bfc3b38b6e85ff0ddca4182ff272651845b9838117c931ee9fd8c7aa72713841bb9392a9070dbca4154a581e61f3aa41d483290151de87582b5057a08d4a3b54a3894611c2a50c14f0259527e314949d81ea0732a4dc23d05c12db616582c116d9408681083b3076a3f626b1c6111ac5026604c808b08e931ee2c4857318f5408681083b71fcd0bfea4882fea3d747ac32b83d8a93315cc6a354978ae6350aa4ac573177d524e2b98afa953b0b1c54e484981422122a48c36f12bd523601280c8a9130bc40138354a90b4e4431785e085ff0bfc5b7c377241e1da41bb85b50b5a1644a308a9b05b22dbca48853b205e0ec47ec42ff86da0bfaa41c383168b15cc53045e38e0a1a1c30885f1105e1c8a17fc76929122a6c16c948d290a2dbc37685b50b5a16c42c98591168a520c95794910cf61a2c29d8fd9076a408439282ff05f6223c2f188650c124472a48ca55070e2d62a47c66d04c92d16a48838716922d64a478b44a92328dc52a8a25291f14ec2539042a91b2dac1c38a8496df2dbc1c38a88a91744749b2943aa9130ddc3b4825509c21d542c894878b8a1bf417591e724ee0d52a42c9cd07062ab2a41cb9907022d22a40c573177951fe33e82750bc617a4a3ec439113551ee2b98b60a8f30ccc188547781d60b823ccc6ed0f3117ce43085f2a8eb0e149c3547387161d42a38c02728d951be04580aca4d31baca2c921724711ace30b866710ae1f54432929504ca117c35942898c2e1bac333934f03c20afc4579269051151b6175946ca7271be49c982eb241e0d3ca36d46d0206429c95b830ea8db0bac9a381f900fa08dc08e830ea8d702640b554698fb21f8aa33c391072e27aaa32c14d0259518e30486aca8c3095487a545f858e4d3aa2ec6ef28ba) (ReplayFast.packedGroup 6 0x18ec39c553186ba51648f091a28a0f0e5c283552d8b8a54c2a85c6e12a5953b61b294eca037406ca85548984b25222a2fc38928bd0bce04382f2a4b71cc492d515b86e2456aab3c5bb27154cae023932a8eb71cd43ad51e58dd64792291c21f0a45559603c8630aac7190c8b58d0119322b92ab0c60d1acd53de38b94f6aabf10dc2af555d894611d2a88c5731a1d0a8e1519510a3fb1c5c8fe94f693bf0e344ef55598cf253d290ec07b24394d9630b937126ca5562aadc66923e9556634584ab0d5554160e290048c87190caac4b6da13a224612383388c8715cc19595050c86162c27085911a1e29849588b6d1122145a862c66b21895416321916b25c715cc2c58d488c87190c5b1950506ae4b8ca7d535ba3fe2bd2971d16b0c862d8ca82835729fa19fc971533d8d1612ac99e464385ca1c2419583790ae6556c1ad86430b224d6aaadd16b0ae60bfc6a18c9923fe2beaaaccb6306b654162a186ed03965412321c6ed0c854d6e97b8a4aa2d74d6c8b5555788560152aaaccd328b2335aa9ec35b2a794d6e4598805115642741c8832b06b64d6c91c5553879a0fca931d09d224a498aaa8cb6319cd463609d918caa9f12b4240554d808e0114193554b903a100aaa2c6ff09fa14041f69544a4c7498c2b2554982c22972aa3d29526e20f6c29b84fca6e31bac9b84c4b895612bc625553b8e6254eaaa2c11b0105509e1ed8504a3ff1a04a134843a35647fa283c843213e141aaa1c32b064555062bb8ad2aa7f1844440553d82ca48e23bfc54316c509e63bf867684d709ac13c866287d319ec89183e900591a3e308868e87d30fa4237553b8d4a496aa9cc16123e954de0b28a56aa371bb4a8d543d8d1250f29a3c2eb0626040c9a355358ac614d2a6ed4dd03c11fe612287f89067043409845f38be620ca8ebc2b30466475a9b4c61726d24a529c0c36f21ea19449c04877871e0b9439784d102ce0cfc2b286418c8a19048548876867f0e3c1728167067d54ce30885eea2871c0c8a155318b8e189c741544b8116512a902c95708dd0d7e1cb920506bd537630b85c10e061cac37688af115a215c42a94dd10fd51eea3d8564a9bf1114a6f48a78eca1a842cb436186c2091433a88a69a97185c6a54211845e0842a97c0e9019154b636685c521d60c32a95d06b20da1c7c82855298e321b923e8c74d0fa1549e8109054aa4b00f401d83129eef0e249424f059faa3ddc0d28f0496c716245b155038ede1d0aa7dc6f90e852d8ea8194fa95ff2a5c57f82c116c5548e11d922caa4303bc85b551f8cfe4e12a84d09f298d540ea8187a48c87133c32152f786b60de40b092f69e6f060479b4643aa121cbc84e8642aa3b1a2433491faaa37185c94a84e70e41540ea81876f2a1f19fca8746378d1218daa8cd06b20ca13ac7a555178cea0d9c8fd5515810a034c05147a589c217643d25513886e158aa88c22f05ad44fe39986a3227d54264448b6ca5d701ec97555038b161d24a8484e12a0654442ec867f270207440b68a09037a058c7d155119a5e305433f9380aa0715cca88858b2a0634baa88c5731a55543e37c873eaa1b44cc1e1487d868e198a321c64310f90cf61be833caa1728bc2ca8a4ca087169c8214a9785960b1c54b55098afe53faa83c1611f2d5416195837924aa224c40283c2a04f0dbc81354ff85fe1dc4a7f85731a56540e5d98c99235a2bc2a80c1bd1f2d485e90b94c6a9934afca6454ff85fe1dc4270857328e23052a7ec2ff0afe1624a7dc57318e1485e90b9254a8e30dbc4af91ad0df20dbc17590970ca251c242cd415087e2162a7cc3a123a953de34d8602a4b71a049ef925aa05f0b1c81743f9886e0fe2a7ac03f007a17a2a79c1c507060f0a92ac70924a953c6033802ca9df170c348844510d553b612182c10ced42ae04780ac897f11d425f84768c6b0d74394837905ca1c5431a90ab0e711b0e0b094c68c87190c3618338a9d728541c18b80a9d30bac1aa54e78cf611caa72c383177d538e0de81b2a9c31cdc3b45165a2ca481aa6fc69910d543ee87d8330a9bb1c842719294a9b70914165921928a6523aa6cc04f00a2181aa66c2030f971f2c3d5429d858e1a34a66829d03420f12799c6871e65534e1c194d2a9af0cac4fb49c993920b044ef54d595ea0b045ae54d386d250ba2f8c6870c221c142f854c5858e53129acd20722664d62a68c67d0bc9533e1b492e4a1ab0c8c19282e7008e435410242ff8b160bfaa4cc6110e0a1c8a59acb29165a102c59a535986ce4d622cec68b0d590bfe2ce82ff2931525e39782e5232e1c5485442ff8b3a0bfca4b54cd86f6091c19e54c786f248e25b6c6ed16d952f61ee9294a967022c0b847d78c2e1f5aa4ac0210239524e1dc83bf1fe1522e03f885980fa18c23ebc66d0ba6216440987d710ea098ca43c63f0d5952063ea8264a67b199c30b86aa85ff1674a4a933d0b3a0bfc64c9492a8f7190443f42ff8b3a0bfc2b98c20a86718a49e7542582ca2efa9adc17b07854cf62ce94b287e307dc1f8802527f14cde0b28a62a4831824a1d520f837a058c7cc51c58d0e1844a45429b8fb2219414d86ad03f64902804c247058e4d6c19c4b458c12042a0f1c2ed03c5217e34d87170c090cfe3978845109621fc8b48643067d16763b382ff0b3a0afc5a29009187e2a2458a835917c2)))) (q (q (q (ReplayFast.packedGroup 6 0x550c0cf83c297db4414677889f10aa1b9ca2c8bed2aab15e4651553989a6059c2b24c2398461592a8dc2c70d1a4d9a958c6c50ac9328e37c86ff169e30248828a47191e2e9a397c36903961cba60cd2072266454a5a7cc19169e1bfc2bc8cd69847212c3dc81b898331bfc37c8cff169f441467786f90dfe1b9c3338617169e30648178c2310e930665a7910519de1bfc2bc945d17392d3e65192e30df21bfc3648b4f224e30649584ca3a20a33bc30b92e30df21bfc36485790cce2d2c1d092b106d23d142c991a315b6328c45082cb0d164cd2a6fcf45158d4b8e97186ff05121be468394df220a33bc37383692346227c42a951aaa630d8ca9c551ba8762ea26b4cd6922094b8e14486f925c55436330846ea9bf4414677861705121bfc68094df0ae2350aa6fc2890df2441467786171af5519e5cb916b17f148fe1ae837f23f530de33787030d12185ca2791a3186e0ebc91f544f8d121c0c450889f1132219442a908d0d5a1c8c1d981e0a88f30048b58b9ea6f7307c8b58bbc97db1bfc5ce4b8fa2d62e3a144c2890ae633bc882828917da4dec37c8d4097db2fb48a1537b8b160a22618c38b070a27ba571d16b13f50a2637f8cef220a1c0c571828906c630c2144cae305121bfc501836919de19bc37f86e70fb62dd2618d1a311324234a33874e95c71be437f9105051230248b58ba685131bfc37c944719de4414571825106da3d141bb8cff22861a2414488af0d06513c62f4ae3a88e441437e86f90dfe2b8c67f8c3122861a249bd88aea88f1bfca2385791479511e677944711561de41b491a2a88f480c88254358e06450c94c9370a85f0e1442d4b2196420e4459c4869848621a29a5c571180d1b063a8874f0c7e1b02983c24729bd44169a586ff0b164c1a43bc71510ed17ce2f98518a1531cac17290a922094dae3058a7ca6974d2c37c8d44a6971be437f85730af2340a9a4c6890ea14c1e2bc8cd8a5631dc489348238e22208a920cd03193a15bc6a252178b1631742ba8cd899fb0bfc3b84cef8dfe1bf467e8cd30af233ba900c433047218c28edc32b29a535a62be8b6299fb162c6774cf5a4320d64160883899df1be437e86ff19e215cc69b4bed915e22b442b885517d930de3338617186d33b61ce8b7c986f1ab4427887509ce21549b84c3599da33f43068cf4986733ac6774c3199fe340c30b8cf09833164c3a486fd0df21bfc37382ff183233fc6818ca519b633c42228617148e058c2c88ccf256215944228c2390aa50ec5d34c198dfe1bf4373857919ae336433483690e72227c42a95551739300e308860b1ad12fb6381951a941b30645068c02962710c42084a0d941a306255dc4910cc528365068c2282e702440b94a0d97da28346188b13186a1d9c61b8c330e06355c8d68aba9aaf1a24165836526912fb660c8bed1aad45fe23584fea22f143c7e150c5887a50d25f6d39717da15dc60c5099859643126b6c389288d1d2e381874a9aaf15e461a4c238ada308a601c5731805349616383c496a31c3c9b54b198ece431a589c57918312c0e94c91168f9320842414219843245fa3d4c7a90f924c1a577c27b25ad26c621b803f009603ac0b74967a3b618349004963870650ba473c3b720b11fce3cf81168e5f54348d147279d5a065c7974639815a51bc12d83528a8352549ca43f1855e0fbc9a5426786560fc4133916b06b615041bc81cb07861ffc84e953d0b0a35222a0d16b06b61fcc6ae43f184ce0fc48b5835b06560de42a081cb07861ffc84e91972a7a2bea2a0d16b1aae326458143f184ce1dbc8ff426787e245ac13385410e5e1c9c8b5835b0b4218e46a4472f8b421cbc3748b188e5f0d6c39747f38dd218e619592f706f20b9432180018e12458c31d87df0ffe2224aa6832306420f0c1e0943b026e086c0e4842b16a200022a0c3f10b42099c8b5835b0a8218e4393c6e91a9118e61f885a104ce0d6c2a0863922d6352469c863b021622249204639a2d63524a988d428a8345ac39786eb0dd235b485085771941099e8d6835b12c61cdc8d689670dd655a435c832b0b420de48b582e50e1254f40b287f50fe61fdc26387d510ca1f8442a877b0ffa5534191832107860f0409b81c904362bbc4738245193226c46b38b130c121c9c2a087810aca1ef431c819103da099a589d109230e079484c8c9a91cf239c5898b0b1a4a1c9c2a080650aca20b431c863d0886111425986aa9a4b18248c3921695df45ac5778c991a4a359c26a934d28f715dc64d4aef95de2c2c26a934d242f15dc56c49678b421cbc4b1d16b1a86326457d472f86564bdc1bc82e50c861cbc384953d02ca1fcc3fb84c7242e1f8442a877b0ffa5534191832128760f0c09b842b043e072400084d328f500068c6800100a90fc6195837922d6190c1ad83f119d2072c1e187ff213a54f466e43f18c8645ac2d0896307e2341a4b1c35b22d6190c4b3896306560de417287090dd218ec8b187df0ffe2224191832107860f04a1d813704360724215805516a3143431a43f1aac61be48b5864306b60cac1bc82e506e61a049fd8d0119ba40240b28b5124d209341f88cf2aadb13fc26b83f28c770d7431d5165a2ca465aab5c53f24a92c668b58d7b19322c62ab4d16b2ad232646b3895f1af555a658c895f1615458e3749255111218ee84e877922c6) (ReplayFast.packedGroup 6 0x171c2e485250821484627b911aa33346648d15201a77e37f28fec49d062946a636f86cd0b7638448d48f12a39f15e453151bd8c96422c36f86cd05fa16b428051939b7a13ac71b51758b8a171c03d92cea2a71a1c9bc510d8b8e44328a0c2cb15c9446e21b8e32a21b358c30b860b1ae9358e2e285c71ac635aa882c6a91c8542b62e285cb04ea421611a81f8a05303a40e64f039c224f647004eff8cb61b7c2e2864b0b921b3421a843708ea14041fb4d799c12364c0bb8df09aef1da4a964d5b88f603326acc10927e9354e17f939c9a7f392471a83bf1c0d348690e8cbf88761322611cc230005325e21e87ee9873135488d4c278512549492b4c2396c633a25edcbdb1f46061475d4bdb82f606447544b5396a63cec0c88e9696a706345a94bc58b0a17642bf8cda96d32d8c0014b53832e3aea587c67525c92c061c482c720792a0e5b18950935b169c2d2908493570b0416588f491174e5c2b1474b8d2a1d2a442c06900da1582434c69b0e2e536242dc6e90cd21a24381885b10d20eb41d7936690d3216c37486690d121c0c0f092b3115e0ee499a485b8cd21ba4a2792e48ee719d4434475386ce19d41c492850582090c5a94449854222121cfc39f1115111e0959534864f112c23583cd09410ba63409096853f4564a34829e85cf34fc2b68bdb03fb2f146bb800303fa30e45878a8283fb2c6454181fd197e4924455909d1a7e059c61341fd800607f42c78d2083fb2a0c69f81631506048c69f84d316320e740fe81b918461ee431e8f0283fb2a0c69f84d316320e7405881fd0aca1dec458885a83fb07f45b486a51506048c0018d3f09a62c6438784410c7a110c8568c97115a12ec418919283fb2a0c0918d3f09a611ec58c870f073a26b44d5869724c222b445588b1106244943db923b0a321074173820103fa2c0479e8565037203540a284472a960192173cb19150634fc4d689ab16020e74091870f24c222b43f0832705d20b9c2698831064a45d428c923b083a22c43db88ab224a1a5c79e856503720354322844708921d4c3b982270eed2c666bc828900062c6469f4d2d82c6308a35ac6970d692c662bb8c97163215e46bb4cef8d020dc43a24b0f851246b41b782eb161e53ec9fd86390b6a325c0508d5a984f0b941c8835b0675216e42d8bda978b15e469f4b019506058c69f4a6b89a645023fec42f0821000e6968003160215e467740038006309c1ac82451aa60b2c5358bc52122131c3fe94c28fdf171c2e2862c8d6b1fbc35a86bb25711ad688686b50fdd320e1c8938698f719a439c46c18ef622c4425916906fe1b02302c6070c0a0f4c9324bc580063bfc6134b7385e209641aa4b65811e029a5a9d105115e0d3e3ea819104c9000e8148c83239e3564a5a82eb069e0ca45e28289061a48bc9138b5316022d9416082d9000649148de434f9ab2320c175835304b60d3c5a98b01239e52d45b282c103a229ac900929f16e6031c814800318f63f4a814cb5306ca2c026acc357239e07445358c8316a62c04175836f24f635645b281bd058240a416c8f92a0532d4c58090290582090c33a81bd22a60614a408802a39f07445359029239e0dbc3b581bd23fa1df2900c1d114d6320c0de8f9523fb058c69651cf99060bac90851058d2e454c60c87fd0d6a4ce2641cc831a59356e0de83651d5d31ee6ad91df025631ec3ae91ba9ab71d74672cf81034a3c32641cc831ab62d4c580836519ca0d0c1d08a6b03a22d940de82c1205f0b647e94ce58af240446ac4c838e9215e42b985771ab23394641876f272d40a65e283851ab640a45b28d2d204e15e46ac502987022f125d1c73d17461ab20a9c36d1f5e0bac92c91cf2142054a6b2c08b00592d4e5a98cefa35a35625a9c5791a5926ee1ad836918851bfe144803d00760c4237ec28900e600f401d807128f10c16144830d060a0c4a37cd0eb0c0e48043024517859626ea144c6ff0a2e15c488286ff16a614ec267870725c633bc37e86f90dce0a2430486171aca47f4415888724aa2f72144d1050dfe2d4c29d870725c60a2467786f90dce1b24390888f10ca33f48148a850cce40bc4f09127298d40a637c86ff220a2d4c38386e70a761c84443882b1112449428b92e32476058ca5c85672051145e37f858b0a2d531e5098f6d8c8627ea77dcefb03623db29b2c1231ed9145e67791050dfe2d4c29d84cf0e0e1be46a09371110e20ac530851717792d4e88286ff26ca4b8c2c88b52a17b09441b690bca55f0caca634b538dfe162c37c9105255e2ec45a98cef0dce0cac69194c78cce185ca8d4b53a98e2d4c37f92e3220a1b24a828b57175e449c3218c0eaa0b441437f950516c61be4aaa95630c8627daab1d2e30dfe1b248938567183555562be8b6aaa0b164497154c78dfe0a2417f91050dfe4d962bf8b62a2c7458c5d84fe783963f9a6b4cbdd0c8630ea5a9cd69220a33bc37f92e305121be43648cfd26ca16445a9536596b22ec489391638c86304a5a9c77f16c6199c5a985950ace32e45de870926c92d4e5b1856716a535a688292e30dfe458c37c828919fa35a4364859116a72d4c5d591270c8630326b4cd690dfd458e2b886fe99470744a824bed86ba458a5a7d4c706fa1c24172832b2ac51bfe5a786ff2aaa2ffcaaa9105194633bc33786ff06ba4b945f68cd6aac7)) (q (ReplayFast.packedGroup 6 0x4fc9eb821d03f6011c70d81d904061f1c3e287bd0fd207b419889bb27621ddc30e8e6c979316ec73749bb81a2388c70d81d91c6a38dc5e48d671c121f144dd8e47a78a376271ac0e101ca38247348e6f0b7a07426b3c7bb1ace1fa47118e1b00b208745e48e091c6a36a40698d931c7e4e5401083310636488c6ec4e358f76388c70d8e351c7f097494b4e358f76359c3f48059043a38d47308317066138d615482d89c5f09ec16c4d679ace388e7118e3701ae03741dc8da91b263954712c2812815388e19486e10b8a172c36690ad10de39546c9830f0776037c7048e6f1cd205442de90f89acf07ec1958e1b03da4a5c12e82c91c6e359c73480df1b26375406c8da89bab02249ca4d678b8a171c9288e6d0c1a185c5e94bc98776035406d8e551b52364c5d4c089014d26ee10e831b040524561df8e0891470e1458d47138c1a182c17345d18e26067c0d08d9e83fb07f43b48dd4874b1ab488a8c7a870f0e0c1bc8a1483fb4f7c1c383a50ba207f41b78383142907f61c383a506ee07f432e86e1069a0e0459e86530cba1b84366950b061a421415a45d1874a0de41c3cdd50ed217449ef8c43114617449ef9085074a0ddc329865d1aea0e1c59282bd122a07f437086cd0622502c3578d9b030a37e2451c5c717b217145d48bd08ba3171c5ec85c517a20e940fe85d11752225672783b31c7d17461d283770ca6197454e82b5164a0e1e1d2838713f90e966ea85c7074a2f642e28bd10ba218246b3835717922f9433791a31142219444a82bf13762f7a44ace230b8a0e945e88bc917ca17443048d6706ae468c450885728b6079445187b1122a1974325828b013a225408a8f1106da2e047129425033938961d281fd0376509492b4895874a17145e88bc917ca174430481fd0dc21b3444a4e238b8a0e945e88bc917ca17443048aaf0dde171c5ec915317bd2f266b385d127be310c7118bc91c69388e9ef83a5155e0b2c5ef4d67874a192c366909717ca15e45df45d18b8e0e945ec85c517a217445d4c60d17c517461d28e630ba22f949ef8ba917930dbc1d34ba983fa393c37086cd1cb60ee46b3830c8ba30e942e28bd10dde19bc71183572346228442b85d107b6245436f86cd0b0a162c5e48ba9235213f2711c3691cb50e961d28dd58b8a171c3138e2e9aeb171c2e58d71845e084a69fcd3f1c050e961d287689ad703a481647139ba206ac6d146af8076172c2e48091020600b2281c161266d0e966ea850306de4f7c1d286530cb617142e386271ae20cac7318b711ad6310458b8d7505ce19c48cb87130d0e0b2c3fa8e3f10c2219415485ef0d5e36bc1fd847f094612846614dd583fa4ec46b88e4e988745d4a4d4a9d8b8e172c11982128a07140c0fe86e11c8e171c366830d061e42d454e49bb8d0e1ab2281c6cd03fa1b8418685c50b9626ec03581f927be140a4ddc6e1074a19746ea835318861cdc4dd4c438dc219741d28dd506a6171c36681fd061a42d4329835b167a310c9ef9085074e0ad26ebce491c4a0c6c6eb4dd586d20d6c370865d1baa2cf41d4834c9bab07f437086ff0d9a0c3c08191190122171c18690b50ca6197415b908505aa4f7c5469413205a06f47118d3fa74a37fa54ed4131ba90e962e385cb0522085469f83a51c4a07f4724832b153934fe2e385cb0522085472e8d3f052207f42e3820107522a0472481bd0636381c6eb8da78296527269fc29103fa44348a083a91a7e38d49c682951b4d4506148865d0dc20ea41aa510d8b8e172c14882151cbb0ea47124e239c8e380c0c593e91e2236fa70ecf1100ce1f3a6eacdd50636388a6b3d0851c7d2a766ba8be304022dc20fed29d1c5e1da472e8d6703fa33ec94e86530cba4f7c87182ff286635c470e8e3f153a0adca058d9b04be46f457250e38b8a192c2e486cd2206431c1fb4e5da54a07f472e876f21c537366e68e709aef35dc7054e5da53a1dac717ce831ae344342e285c705ce55846b84e299c5210ac2148e789c534aac73f4dcd9cf617b47144d7f82ae43e26bbcdff0bda38424b4c9691d05359e180823703fa1b7c36692f3066601fc6b1c5011c65354e212842b1cd507b670d81ed1c4d33ee2e385cb273526e66c98d9909d635fa4b4ce2f0bda39da281c36913710f1e6058ba904ce34120fec5cb0b8a07f411b81f927be0c0417d83c70eda39746e681d10316384a1e3c1fd046e0c0436f86cd078e4bcc28143c7878e07f411b8301273a354c9799284878f172c2e281fd046e07e49ef929d0ed23a0a0fec1fd221a07f46b1929d1cda359c6bb8769253a486c2e38cfb0d0e1714679866712ca25a419493df22823c4c1e3521b86ca0da49718ae49aef192c3668d77212e1da46b14d778dbe1b3417e85049acf4a746b382fd09da372a6b3c7690c964f720fecd630ede17146b385c71ae207f430682e683fb16845ef864b0d9a07f46bb8267243630f270fce831cde173c70f5335a40238426b1d29d0b8a3a0c7378e1f0b9e358c6b352e3a7be341a8c9d1931c794b3ea1090b8a47748ec0c481771b6d325e11f8c96a57308f43f750858b8a172c84252b39b261184734462d8b8a171c11f84390c594a169d58dcca4c33614700825f1bf9496603794f0a4af37ac6f683bf1bcd49266e78da1034a379a91dd1a11b710b5e039806f05ad48be23583f28a4b) (ReplayFast.packedGroup 6 0x17142e385c9086a0fcc235800f062a115c27080430292082405f8e0f1b0a382c2848031010a034c0cd841d1c0a0c1c17e8dfd1c06088c0a3878500ca1e3c41f92c90a92380438f89971c2105262d985b11c2502fe02182091c1e3614705808501a6066c702811b04120bf47018147083a00c42709273060e37446fe850f04464b7c3c2883d0f1e1524964871f1c024b54708400f8b8a172421a83f308d6484423d84bb097a122c27a93e31c1e36147058031010a034c0cd8e0505fa380c00781490c563744708850f0e3e3462007c2fd1c06051c20e80430b8e172c93983071ba237f428782230f0a003c3ca831b017e37fc148821489eb040c36986df248a14d210cce3300fe0472059c579189100460598df1002208642d787fc816702cc0bd8e08816700445e48218802308640088dc309ea16a40818df102f602cc70445a98d9a1b7c27e80111b864c8c70485a90d9a1b7c27e80111b864c8c3fec7fd1c1113d636686df09fa13d470487fd0d9a1b7c27e84f50b52382227ac64b0cb611bc0088dc328824c8c1558df100424f7c05684f491531b4c36f804d00a214d2433c04b24951ff60088dc30326064472a8d9315de0bf471b83bf1c951fae0aa843b0ac108663f580030ada08623f5c5c50b8e189c73682190ada1fa62e285c71a991e962bc87a48f7b525485c47a58ada15dc64246af82024612152c021264508660088dc304321abc4bc80111b86196c36f864b0d9a1e946978cd10b1a13f4638815508de11dc0798f11054a37c2357c65b0c961abc3de809d08ee1f162c1858518f11ef60088dc30d9a1b7c3578bc509fa055432d864b1b26160c2c2898518f23c442378df101e60a960bd82a48d5f00446e18219a7be074470482191b2638742d4c17b1be108660e8821889eb06146c942d19a12161468742a583ae382210cc1911c1108260a890be83db012c35740f98b8e17243fe40118022392c07c8e37122a07440cb8d9301de196c32580b309e903e60088e4b0b8e172c0f68d93031203e470441ed8022392c2e385cb03da03e607c8d711c4d07b670493cd03162bbc72a40e78b96172401c8d64818b08bc1528866802300440c68e088023004407b815703ae02ce2de8e6e81470aa48f1401180221ef40198cfb1c4e011c06282091c6e086c0518e09027a02cc14882951b524fbc07380a31af1039e1048e3719f6389c019804700221ef4062821b0146382409e80b3052a36a414891e301ce07b2059ce690f8a02cc3c287950cb6192c168825d0432364ca058da9258237c4237946e8147028c32d864b09eb11bc0c081971be24b146c940a3841238dc67d8e2700221ef4062878d01de03a46c98da90432021495980a2880f03bc868421f81d2434210cc5c50b96097412f92b71c35082610481971b25082642985cb0b8a21bc70d8cfb1c4e00443de8e55252e09749ca808b02fe37c20f6c1891b25031673485c50b96039406c80df1c6e36a46c9886f1baa38fc70d40b3882e16a2008ccfb0066389c02380c51bb204d410f87e90f0200440f68e688023004471380c51bb204d410f8033008e1fa43c080d101fa082414880d10f4e205c21d842f087a39ac7338e6d25a6143c2f680b3080e356c6d440119c4e03146ec8135043e00cc02387e90f0203440f680111cd107b607280e303da38da008c0c50fd2376471387c7102e082421d842f087a39ac7338e6d0a1e4c842f680110809082671380c51bb204d410f8033008e1e9c3f4878101fa1b4c37086d90b8e1b343f58e6b276e470c73384f525a60c7c73082091c6e038410c47eb9c4e03146ec8135043e00cc02387a70fd21e040ad87eb0a1216ac2b047eb82b603f409a870b02520c7c73082091c6e03849988e088fd3171c2e484170b52325c736841f276a399a2d4c5c50b8e1fa2062c0c50b5238da062c14d1c4e011c01986530cba171c2e482bf04361fac15b812b004226ec454807b018a03a4076840f1c1239a4733813d1aa122a60a6865d0ca60afc3f582b7025600844dd8e270436011c01985c50b8e310c704813d1151310e0a6865d0ca60afc3f582b702560084064812f0b1e07524ddc0d101ca03242498e688fd71fac06880dd01ae364c9f68da88fd7389c10d92a31c4e011c01985c50b8e1fac454c781082e359c8ee8e6c8fd7053409e81cd1c111fa68ee91948f8b17142e386a90c4e39b22d4c14d279d087e10f93b11cd908261048da901d60aa48f18df1033e08668688e08841306940f6ce0902ae03d40ea85b51cdd03e607a80f90636391a07cc0f9276239b4737871f03d903e607c8e6d0b8a171c5ea8713179903e607a80f9052208f416f40f99cde03e40a181471c1207b6ab38e6a81f34ec473689bb03da03e410e80470b8a172c10c90ad210a21bc72a93df1b2600c43bb914d0f8a1fac10483310c1a0da45e74219808e386c9ed81d923b107b60f6831b2826376207cc5c50b8e105c73788a91cda46546a9841f01f216dc8678e6683db1fa470483290c3a07b418d8dd91b86386c0ec813f27ae087402389bb0656369c3bb806504321f1441f825d040a310c73685ed1cce388c21784311cd239ac2d484e90a99388e2e385c90a5e10426d3c5c50b8e105c6b388a91cd9359e20b8d53083e149473347e9865218740f6831b1b4e376230ec6e10d9a42b418741ed9b86))) (q (q (ReplayFast.packedGroup 6 0x3ec08b879f0f4245340f490df063614946e845238a6e1ff2214c5c50b92028c21c83f328ae012c01f865b0c96172c21484750112046401640a39886028a214c83b13763612051ce11189237f41128035009600fc2e385cb1c1a10a405192111c1e148c7008f03189e03943c287bf26ba37440809119011249849cd92971bfd1e1607288292422383c2d184b908ae1184a168d848a47028c9088e0f1c1a3844025803f0b8e172c2e480c51bfe1e1406f8d85011200b40808dd10a46380c38f831b17aa47f46bb45238146012c2e485cb007e38343c280df1b0a022401681011ba248447078c491bfa03146ff81d901d63844214823b21e210b4705850f0a451e166248dfd018a37fc0ec80eb0146484470781ed1c2238342148225006a012c01f85cb0b92265c6c28089005a04046e8813b26560c6c9e88e028147384470684291b721e146c280df161a028c09f81411c0626c470740a3989237f40628dff03b238441128035007e46840628dff01d6012c0488d591ba24cac18f80a31c0d2c363c28e11189219742e2864b0b8e3c0c930828b160a1c4c58647859b72012c01f8785026a31e46e84785809617242e5803f011200b46dc8e0d18921e140728e01062631e66ac93c886271b7c37086cd02262bbc18947a395de53023c2d42d1c2231246fe8225006a38342148c79229a20f43c288290f021e6c02585c90b9600fc044802d01f636e422b8c850f46446a642cdb908521b7c2e285c70d9a383c28085a309d212e4675854c98f31b7c2e286cd009201147058dd1085a255c29285009893196c3258c43189236e40fe84750332502c1408e04989f380c708871f189d31266248e031c22310c2e285cb2422383c38f8c4f10de42b46c2819b1c09313e78182e698930c0417d8e05033236e2621c099086a38cc41d8d850dbe1b3428089bb83da265e0c28de6904b003c4128e12920b08fc8784099a42202646dc4825904a00423f4c7e907e520966d88c4320511fa632d864b01ee4e3a3c9c7e9000512d673d847f1ce90bce2d9820883fb1b7c2e285c90d9a0fdc25a83f281371d742cd405781de40b2007c0b10022194c32d85c50b8e003c04d8de712d620ec70680d9030e06047028db92422383c2d18427120a115c3c984a11c1611fc25988252306015c179816102c617445fc8caf196232cc9cc836f0b2207f465c866f0dde44b23c9c0d90162171c18a889708f612cc29788250ba21e4a482c83b1c1a02c4329865b0b8a17241f9807b085a02bc2508e0b27be24124b5cde7030a361204dc00f0022265c04d45f79d06441473e409b816200fc32d85c50c96171c2e489bb062a310c2fb806d082e10d421b8eff013611d407d810107ee48dc2da85a109c2192c32d84750d9a1cfc4b581851b0236546cc81ab0a1e46324b5cdf31bea241623f80b28bef196c2e2864b0b920fcc23a80f70bee16e48d845f78c96196c2e285c907e611d407b8e3309c2310c2e389bb062a1b7c02180b1007e1b34280890500d6085c04d80fb020225ac6fb8d831be6373c20e803101a604ec28785f692d703dc0c28d811b2a36640d5850f083a4bf48c649058dbe38cc36685010c96196c2e285c907e611d407b84e11886171c4dd8315007e460404193b712d6013c0c381851b1e36046ca8d991b120bf42878d8d063624124b5c0431bee360c6f98dcf083a00c4069819b0276143c6f7896b05fa0c1c2b68ded1bd2088c02a4c43807e1b7c2e285c900fe01f4034807702b22f26719954507e526ee05886530cb617142e48bc9094210d407b83f3188605644dd4c438cb6194c0588bc9094216cc85f42d18ada0b425e4c65b0b8a192c2e4842d07e6122c23a4997802203bc4cb85af236126ee01f86df00fe01f403495451c65265e0778997272638ca4cbc0ef0dbe1b3481685008167265c0598c4e932f15dc2c68cb8930b16d473e49798dbe1b34280483b8b8a172421a922e8f1f052c9394149809a042407340998b8a172421a83f308d60522007c00f00221b7c2e285c90d9a026421a8e3307e6140423585a909eb16ac99d4099801e00442e3809909ea0c5444b858f03a113d63c7883b227213d4719483b8dbe1b342da85af0a0238cc0368eff01ce04246f1478f8cb6194c05884a10da61b7c2e285c9023e13d471983f72236105c89c84570a6a16842da90e31cee39f406c847f096620a441d8e810276143c2a3858b195913d636f85c50b921b3427a83f30a02196c32585af02b24f8423a44f58dbe1b3425ac4370a01026600780110cb6171432585c70b9236e470680d909ea10dc88d93a725e20fcc27090df1c16374422b84750132066423f813501fa3814053878f105212d448ac6271e051e3e3ce811689eb003c05880110ca6196c36f85c50d9a13d4250850112ad13d67068e0f001e13d400886d30dbe17142e383151c1611fc3c780e7021214d46e8850f194e32a43fe8e110c1a32aa3fec6df0b8a1724366850128ad1e3e00785a99b7205260cb8d84801f02c4008803f0ca6196c2e2864b0b924844081800f0292383c70684f522323c4404c8d8507e6066c2308439085a381470884a11c160bf423f8e030e3e313227ace0d1c1e02c4329865b009a01444548dd10942462c70541498cb6171432585c902a202fc1f990bb08e902fe0a8807b0399003e08182192422) (ReplayFast.packedGroup 6 0xc7c2878e071a2e0aa490091e3060248ea006c0c7039e033406981c901a2003406290b71b45003606384730a4a103c31580f90392016402e805b001e1874a918e0f1bfe35dc70583cb0a1e10143d7881b001a081a30ec0c7039e072406890b71ba1031e2398525081e18ac07c81cf039203446ba862d018e187470140c7818e08243c2461d8b8e383c7088d770e3e2f52063c0c70c3918b66ba8d3f0c5a43e2315c6d30dbe18ac29a462d82a218743c24473839e033406e80df0392034437086cd1c1a38ec85b81d502a218b2207c0cd01be103c73e80df0392383406e95671c75103e06881cf236210ec0e780cd01a607240688da3092613220e7c0cd039e16ac06f81c91c1a16ec73e41cf819a037c0e486d30dbe073c29a858f0a96261470641cf819a07240e7840f0f421ff423985b31ba11ff62d98e0e8f43003c1ed87878cb6192c23b44738b42037406981c900b2017400785c50b8e16cc6d18e011c16149406283cb0a1e35dc2028c671a2e20541ee88370a8d103e0e780cd01be003c1ed865b0c9611cc6ee8e711cf2143c73c800f07b61b7c36684fd08c6139c62941cf819a034c06f85c70b9203e420a849d1b5503366c081cf1b2a103c0e48d8501a2003c1ed865b0dbe192c36693a70b66366423b84fd1b2e117427380d91afa500450c80cd1b0518ae21793b6881f073c6ca85c70b92103c07c862b0829103e0e78d95274e07246c285c70b9244e420793b70c5712746cb80d91af9033606881ad035636446be854d093a365c06680e50552362a0e7c1cf001e0f2c6c081c91b0a01641ed87a11b2e03946c587870c5616842d789b91b32117428784088c5707243158d848f4307246c285b303a11e1e37086cd02ae18b630e8310839f36040e48d85039e143c6cc85af039236140a8862b81a207520e7c00f0796073c6cb81c91b0a054402c80d1001e484c8ce8d98839f07246c280d1018f05442d981ce8113022415480c68a9b123c2a5c5c70b9240c2292c43d2571106e1e5840083fb53340924041831a05ec6de8f111bd500460ba8dea801f153402093a7001e18ac0088041242236f407081fd08ae196c3258dc50f0e11d46e385a708361e8425c88290a96064c0a48dc11b6a04dc1df8dbf0c5a372c11492ed05f614923d0c62b002201049088dbd0b8a171c35486271b951e1e0088041242220ec8d2800e8c5700440209211001e46942a58aef0a9a064c6e0454d831a003a2a5c011008248442a5800e882f17142e58e2110de385a1fbc0eb2321010600781cb001e064436f86cd00220fdc21a8e330a021384020800f1b3205140bd81931b06363c0f682fd1afa363402180d5082e4ae41df8d8a882f36346cc85c50b8e366c215871f045645f44d2871313250fde020800f07ee06446cc43f7801e18ac07180110b8a172432580410cb611d41f9842d0872105c1fb84e103fa15340c881931b2a363c024830713611536007862b002217142e4864b0082196c23a83f3085a10e420b807f00da0fdc27081fd007e3c4c2a6822b044a06446c383011b19153628487870a9a00c43d08301060e36341dd8d8e8f0f50ac6ed454d828a038c9d6914d107a15343c393eb05fa310a3c3c787032236523c3c5090a1e49cc0c88d808c57010400780a38322365a020c00f002220ec02080e301c218ac71d8089014e064c72c404180221b7c36680410a0238cc03d806d0b8a255c9d8883b001e00fc78980a30a9705ec0c68db681474ee46e486df0d9a140471493ad0da617142e381490f9e14d46ed93df0146331c2c58d1b1a3e25dc307860d0a95028e9dc818d279501065e493b1002220ec00786530cb6028c0f692cb02923c44270805111524f4c2508457008236bc08b84b512890106028814912ce38a49d687870f7e0104416883f097239e47388ddd0a1e151a020c0410b8a1ff43068615117201923fec0410b8a171c4c688bb0c3e01923dfc5c50b8e185c308898c8f0f01440a489671c524eb43c3882d107e153473c8dad1ce611fc25947878cb6194c02884a1009e01040a489671c52171c3c38e2100ca22dc45e88bb0ffa37323c3c14912ce17142e5886f15de385c0328193006a3862051c0a3001e0bf410cc17b1891028e007817b001e1efc9d88011107638a49d68df91bee37d46f680a3032608ac1738def0d520c1c6f58de9014e00d401080890432368427080430f0e4c6a624c1931bdd2f26008803f0dbe17142e4807f00fa01a403b8bc8988705ec0514b0d884e12cc8bd8546937701ac3f749b18f42366c6cc8d87028a16941128054932f067c04c4967828a04dc6ef48258a1e01523fec6a91b4a11fc71c47e98dd6259a3dfc145028639323d0c0350062361a3c2c6e10d9a0c42315c0e327e1149601980351b7504fe670860d19bd045e73f93f71ce9028e6fb8df90e3e37b2007c011104a003c08b813f01461b7c366807f02b2358a08bc13f022d148e2bc8c62885303fc0d6918c83d3162ca88413f8b8a172403d87e8822f0544051c5b503ad026607f918c808f18ac0eb400f801e004436f85c50b921b346d180a30872515c21492b90c5a011c04c8500808f00440078da30852028c21c87ef1c0638041138e0d01ca36e409f80330b921714a2b84e108720fcc025803f0cb6192c2e58233047237fc6fe80470a46383c23a8089005a)) (q (ReplayFast.packedGroup 6 0x6600c80b70032016c00b801502e1016e00c805b018e246446380cd12a201c4037894f02ce07540e28fa2819b240403880170b2204b44a588c702464dbc4a740c7818e0334492890f000616444ba88d301ce26d42b8898281cf021c4ca89830de621da066c0c700e201d45b185910abe039c32180cc81cf01c400b812d007600e447e891b118a14ec0918f1b1d3205f47b040cd807600e4481853b1f923d5c0be8eda818f01c403a85a10ac6031c2a1807100e6033447e833306564172066c6430ace241a063c5671305016e00c805b018e249448782ff131603344c586a30ee2039c2ca897481cf021c4ca86f30b82133c2bd9497127a2394225925a819b2524038806f00ea16842b184c905ce12ac1bc875d007600fc837907309d63d32063c01900b6031c49186431219031e00c805b29fe006402d807300ea15f406386310b9a029a063c01900b615f403880750b42158c2a1803b007e029c30b8f5509da41fa062c9110c86249a053c0a70c8603064908087124d029e48480871221016e3ae891912022574038803b007201cc195837906663b2200cc255014e0e8400c94e907420954060890100ea01c4039806f12ba0cac199805b010e1d9c4ad89550c62075c4a8861703963fa202dc90112ba0cac4b086e906d2256c63d88a5100a534c4634019814e0e8412a80190e6e016c060873719f9016e67e92808033029c35183a104aa01bc01c8015003600fc03a801906a20d5494086e119fa1d9c39e805b227e0ae424c84c908e2115202dc06f00e60dc4170401984aa029c1d080c10eaa031400c837100b503160398071066601d448889b506560bfc2b181d12aa21dfc7f340c18d4601c4037807300ea45b485980c105790066351806f003201cc03a808705c218c415c82b52802180c10940c1802e4a2205bc91312ca26dc3218928814f26dc48986fd04ce0bac4944089807600fc2a784fe810f1bd4aac405b849a1a049f34059885a554a029d0fd24be083a023c289283d004e27884f90dc9003600680590392004c6e880d1008d0036009800d001e0f6c32d864b00a601640e480131ba203448d880131bc201640e48dd1001a034400783db0dbe1b346ef862b09fa139c07c805f27be1f3c6e78cc7041206049e540598392004c6e885b30026003400783db0cb6192c029cddd01b2014c6cf4013802601642d9801301a246c4006808701a242e4010805b0026003c1ed86df0b8a172c36684fd2646075c03e81f90f09021e00980d12362003c1ed86cd0dbe13f49ef805f978a17643e0405b802601642d980d1216d0166009800d00b2016a02ec34d02d9016e00783db0cb61b7c32586cd08de141494993df0555016600680d1001e0f6c32d864b00b24f0400783db0cb61b842e2864b0b961b3404f805b10de0c3413d846f295901660098151001a034400783db0dbe1b3402c809f2646016c11d90b709fa003c1ed865b0c96155c23794210151016e68e8da501b238ea02cc64b0cb6003c1ed80d127820032009c00d0392003c1ed865b0c96004c70680d91b46014e237942c8027072402e8de701fe016400680d10dbe1b84009801f0042044c85c80cd00be10f448281c9001a016402e8de701fe004c06880212172014c70080d71b4603346fe805f153a37fc0ec825d00b634fc98e87bb252d017e0e4800f07b64cd400786df07b61714366858b0b0a15e466991551a51014e0108de7014e0312009c1c91bce00342e285cb013e368c06b80871c0221bc2928dfd1aea017c00781c91c160f2c708805300b600dc6ff8d7703b2004c3ba881d0f8e504405b820480bb00340e4800f07b617142e385cb00ba383404480e7013e013c0288da301ae38044378525266a35dc4c640898392003408180c11b46035c0448e008183072402e93511c1902263d18db880bb00340e485c50b96022202cc00d039217142e5805900ba3834044c0d901ca368c700809f03da21bc189405d801a034402c87cf27be072400783db0dbe1b842e286cd00ba040c6dc850509da33c40cc8e0505024cd464b831080bb07242e380e7013e01b402780511352368c6bb80d72572380202cc00d0392016402d80d1001e0f6c2e2864b0b961b346f380ff0112017404f8da30ba2035c700886f0a4a37f499a80c727be425c42982d905c20a441178dff1a7e04943e580c080bf122c2a5405d811207246f3800d01a2003c1ed802121724f7c02e805f040e073c9d89334840f003c707862b09ce03e4667850f1c15017e0e4802101a2033485c405d8dbe003404480210dc2044c0e480d121724f7c6f3800f07b61b3427084fd00be073c02e80cd8502031202ec0d1001a02a422b90b90392017402d800f07b637f4066827b1c02035c6d1854d1c160f2c1ef8809266a325c1198d3f1bfe076498e41cf8b8a34dc2b685ab1a9d03360e480c5830e3812044c1c91bce0034068865d0dc2383406c80e51b463804062940b175237fc9ef8e0506a60224703831f066e2dfa063cde70ba2171453b409f8072172c2e48866801b033406e81cf081e11cc31580f9001a38e46e980dd1c7a143c0e48e0101a24f8c06e80d31b4a034400783db1b7a464c0be809f1bd6501c23d9190801b11cc207862b01f2033406981c901a2003c1ed85c50b8e1494063800d1aea548c6e88da31c1e38446ff8d771c16) (ReplayFast.packedGroup 6 0x262a00ac01b00e201bc0eb801906e60b5c1b78017002a23ac48f88db03960b040b88038811300644d582c711ad00e601d80392335021e00c8247048a235a03acf2d032e3aaa00dc08700360064479808900e601c40378075133e030401c898f014e24d4143895522061a042c982db11c2251c26282c30142129c7604287810e006c4bd80a70ade24d2053c01b010e25ec06093970ae6255200dc0c10032006c47880a711da4e5c2b988ee814f00642bb88f08037006c04489830b82168458c8667014e15cc4ae40a78d1a260c39680c1272e440ca06893d0d020d5c221884911c9006e00c806f00e60b7c00d82c705820a1c471401b8182021c044801b00e601d431883611366029c30689a129ee114e2c985910819029e01d8039014d0d8630b90488183021c044801900de00ec01c807300ea1d9c47d899d136e26cc16f8631058e185c053cec3032e3d02044c361010e029c229870309a222bc45588b30faa427440283890112263c0608923050e514412388e306ae515490c40c189c60d82044c45306c2029c044945f08f2138c0604479814e114ca2f83890e06134445988051156427445787d506c2021c143945108f22382268cf77014d114e05384d108a6243a268c36109a22494271c36f28a1134617380a706c222bc4598805115642743ea8389050e5144472847986ae536a1b0c089135e029c1638089136a1c0c04489af014e1a5ca2f8f77133622bc1448865069b00f401f94f50bce1994a31429b8512429a145c16511e1029e0538019011223e447a8689050e235c14d836f05150a6e00c808911f20a1c46b88f50d12029c144803b007a429c145c8e90ff223aa143c01900de01cc1b982df2559029e1448019007600f41ab90a711d223ac8b588f68113022400c80a70b1623ba053c28b014e19a414d88fd06c60a1a14dc4d1014d0a2e044834d08f2029c145836105362364268c2c709a111e637386f10dde0cdc4aa429b814e0d841618243069a19a43448039007e13441c4920706ce4334a8b912d1142128c380890b08f20a6a268c34d014e19a43448039007e114c457886529461ac21b0c0a7069a0a2c0448689003223bc47488d70de21c3c1c29516851700640378039007a01cc341825105be0a2a1a6c58b011216344964287872a0a1a044c089069907563bc8c7a811300ec01c803f09fe081c01d803f09fe14dc2c680a70d1200f449e86e9011250d430488111269029e05381d4850f091c35a41d586c2006403780731276238c16f858b12b600f4157898f0dde0a240ea801911ea00e414390bd06ae469c49143618b16006401d803d0512256c47a893b055e263c37783611246429c17583570dfe0b041c483292331103e1c282cb22ee51d219bc03d007e19ec2f443138d121ab2164c6892239029e2ba897e80330064189854d081e0b240538571120d0b2616480a706d60cda164c54d0656153416480a70032468c44f88550e561c0c2e086e90e4a0f7c43f82e30df90f7e038803b007e01cc27284e306663d1a1a8c9551212190c49042c98032029c2a683370dd2481c4528805113e21543f083670cea1c0c148802f07be24341958385287649541a8912d078610ac0a282290592188c86a884d008a01921efc019014e153419b86e9240e2264846868928ea1d3423988fc866f029c2a686e9003200f401f833707be13ac61b885b11c218242f2867b09a113ae1ef88e289a3161c46e43df866e0064053854d0e6e1d24038803f00e61da41ef84d10d0619f449d898f07ba0ccc486832b20b513461ef8019014e09342a68039007a0a2c9f382bf06ae13444c791a3114a20141a8890c89a300fc91043df849a0064053854d0dd21c0c01c803d007e1a2433483df05164f9c15f835718f647ec45088650d5a182430b85e5070a24221efc3370032029c2a686e90d0619f461b8337014e161c49a43378a9a029c1898019007a00fc46f895b10b6182430b94d112a9029e18984eb066e029c00c945106de0dcc1ef88da814f029c12e847303b1029e26880a68a9b0c4c275c95d0ae6260a268c5c106260064275895d0de651441b78357124a09144c184d1121e1c3c85444eba8a213ac37580190e060dbc47e832b070a513449144eb862600648b5890100321bf48b582e306fe537448640a7810e0c4c4aa899528a20dbc053440f920245ac2398918866f0c4c4b089b508e6031218ec2b921fa0aca189c31d062615dc2758018863b0c4c2bb898286270d3401d8039007e0c74189893c863b0d3400c803d007e0c7419b8935010e20444a1860912761ba434480898e0600ec01f84ff011214dc4978b030e410c761a6803b007200fc18986eb0b820064381840f0a6e153c18e888726e224ea18ec92f00321cac846882b1266134c8a4874f0f120c7447f454b808a472a275c90722d62474239c2eb0df9103e01d803f09fd0f7e8b588d886a30e1419583c0869b0a240734337807600e401f831389fe081e2d5847081cf01c401d803f00ea081a00cc0e70031081e27f93410a0902de05b8476840b0e0ca7141d986ea51420eac6650cde19a4a7a898e839f00ec01f8504824b00ec01f82890dfe03e6371850481cf00ec01f84ff00e201d48cf82890a0a146c2b085ad007600e45a940cd8d921b5428240c79f323be47b440b78896132202dc359295d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec39248879eba3e640d28ef0852b0a54412c825035e068c0d68ee2904b031c0d0819f1dd10a5641289e4800f0a54003487f90fe118422e8ed490ff41f42318ed890ef3c1c23f904090e7088c113900a881f0cac207429f84020ffc14f486783363aea429c1811e7521060b38841098e48cc84848518dfe444205ec15701ee02f2426c5c50cfa198a3e4c0030ada297a322c10325150a7e05c869922b20a7c3f186450f91212636886e309f9195632a865f0941207632d865309411e460488097057117760749403093a5232201c419079611fca078403103a1e42153c1db054e013c21c85dd21d609ac37f941a907f0424a32483b899e1c5492348339ffa118c75a482d8c961cfa415c165141d20960b289ee9047140c50a481f903e54dc504481f82c23c5a40dd09f26911f4e027823301051f1e4df816315691ea67d68fc50d523f2a1a9caf306a615e4584435395e61f4c3d48ab906a60d0c14487c686a72bcc1a9857315bd0d4e40d8b090f522ae4175836f06a61944845481b8af22bca3d4c7a916162c1c8b58aa8901b0bb40fc47d7a25e3e1a3e9cb05160e1f5c3e947fd8ede4e023e9caa90f522c2c8b58ab90fa60cac1c28b090ed250f482c835728660bac8ea8b0115311f5e3d48b0b155245ac8088ab88fa71ba48088b088fa307447cc47a98f522bca3e5d2630fbd1f1e9fd8577159d110e22185648f8b5424a3a47c185120dbca8147bb845201523d7c6e509fa0f6c00747a98af215cc2b6857716122b7c57e8acf0ece4e5a35ecf7519050c16182828900fa08dca0f830e8ba71bac40988550ba61c8c0f2832906191166344824505960dfc1ac874d0bf61af443884588f4b01fc91547a3a9b2269a3d0c0e9280105162d2814508110fa63d28c7108ae16341f441fd870a423ca17400985960b045a1400784361ea43ca80bb000e00240fe4797846a0c323c4c6c5067517ee122868905961f44a4744c58bf642d21bdc0ad015e0084935428d886a13120fbc37b2011054e33e825106da3ebc0fb815305191e16081816887d31e943018d2e802b00541f4477f802a42c23bac01521d11dce00a925c82df00540b7475b802a3c4a3a7c0152419136e00a84da8e5f00543ad472b802a47021ebc01507ad114600a84508dff005489142dd802a0b7237ec015219500b600a802c8107005404146f38e6a05b2373c13b10491b3e2ec8aca87370e6c2c6857705822d821cdc58d0aee2be21cacb2107360e545be46bf8dbe509c00746b78e6654a235ac2bb28111a5e36f86d50db61b3c4194657a11206c40d48f708c9f04ec287847f1619191e3a494fc808f0554023462d85d6309a311cb63288d187638495428c0b1cb498340718db601c2301c56d0f890e1e1c283868bcb195c30245d98d22208a1b0c6eb06c1106e20c841a807f0bac01f45c186ce2c3a2bdc289244d0e4e14491e6861b0a24186430f85120c3a14ec393053915be39686468a9b0a248f244eb851251b2272c37924d1138e01591ea89a31bac3eb44798a124ba2239c68b2a9d116e144934688031bac9b4435f8e1a0d7a1f1c66d26c50f7e375934286c31c0ca2643518dd651621a6c03728310ce602793f2866f33dc007431186f254f213bc27725ad0b7e8a1885125290b6e324864f09410b5e0a281430e490b1624f84990cc50b0e1ba834505170a2418842878a4248d20ecc1d90efe000c29c8a5283b328fc51d853f148905360a6812b025e14c408641cf88ee11d421a812781da132205ec0152189004e0aa8013008d006e00d8d450aee327200dc58d0035002e3cb880d017a002c2004125879610641f140e789ee0554a8940c5a80a02a413f808e81831cd41759382814f01ec96e40898e0e1a2c1ff86110bde207c24040878dd21bc466c4073947a162c530407182aa13c4023406f9e960624767403f85120db4186403d80763fec1d98fea80770efc47340398276049a017cfe51dee11fc7f1401b8af231da00cc5930819005600c8015003623cc01c88f6803711cc00c801511d623a4172802f00360d7433786ef051647d201cc01b005e11cc00c801511d60d7401e803f21c248843328039010e01bc972402f88e6006400a88eb06f223a200ac473002a022400a8473007e00ec46d92211242006ca28835723462294402889f10aa1f8444c89250dde170445a8729005e1bf447e82e30e120cacaa18321287649543c483c10e5e04ec10d842b0a1a0f7c1628054802b11cc00d8071007e01cc1ae837b002a488405386fd06660b8c4489169114a468c0928350814f005401f9221132a006c35f890e802b11cc00a81d8807711cc01d837b01130e0447e403b80760b0400d836708e60224490919911fa0cac49240898076090c160801b06ce19d403792e523462652037c899114a131c402833907820b8c19486fe807701bc1bd803a80df00f401f82890bce182419b82430582006c1b3867508e61ca449189170d1a0d349bc88730d6e1f4c22d87728077006c01d806f22ca2432037c01b0dd20b9a01dc03d007e0a242f386090582006c1b3868d069a4de443986bb16d900e600c89ab0112238a00dc473002a26d414486fd018a1b8c0e78960802f06a40d88f66802b514400d807100de0a241b981d7002a039c00b801905ae00ec0e5857f11de237c1bd82c119ea057c5b740179506) (ReplayFast.packedGroup 6 0x10ec2d587a50ac123ae7ac86a91ea506860d08f0e91d30fa42d585af0b26004c91a88c7257a181c0598431094e26e2463c01316a5221e62a8c4518a6176462c47759e8613b481f4431886223f235ac27b2959181e47486071de606947b246798b8e17149d985f68c0f06840cf8eec8b6f221c4818a250ad6287224ec2d9224e0dd2228c8ef1f5910c60c6817b1e4d0ec68018f5302ea3f12156d4e906e907768648fdc816f06340c9817b1e49004e00988eb136e164c02f4013816e16dc4db8593016e0554471897b128e1ccc3ae875510221dc415d890f0ac247cc156908b0c96004c17a943f015e0ec44bf81dc855b1ccc4c782fd1366244a107c98309421dd400940b7936e164c2ad80b70eaa26dc2c989470e6605b41078487055a0aec35a87cf287e19fc23b83450d7e13ba107c0b7136e1d543ae8593128e0ab4487820e858b02444c192be841f164c98686f7235e009c89086a10e661afc242816b251211443c892bf0942083c33c8431122a1372156c9b70b261dc2129c9851f76067c7c241db9fea3dac0d68f9c816f26dc2c980b711d61dc205bc1db087626dc249848b090e164c0e8875d0d42251c39986bf0ee20aec35a85610dee19fc0a78663241602dc12983ef1229094ea7b9187123225220edc9b70b264c3497989b70b261dc435f8947121e1d543ae86a10e66094c48a930b0cf2471c46381db093a0b141568606918f07444848b6e84a726dc2c98947121e25120edc6bf0dee0ae4159866104ae094c027934505ba231c0ed49458b261d740e8894491ef50a40c9819b1d5523ae3b3855a800f04e400340ab811602aa406d11b135507760ee86a9101a23dc1d68fd4876f4ddc1db88ea92b724ec4ad49e5924a0c0a31cc2eb0c7125864b28961030e066c74e4965832625924dcca250af228724dbc5ad0b2d26d61ad836906ca2b02408c4f70b8a0be4408407580ea06440c68e8a9367248c8a345b78b6e1faa4d8d1f707de47c24d7c1891d4d26ae325865b08dd25761d98fd286170c2c187480d92ba3fc22ffcb6f0d5217fa185c80d0615269e1a18374929f1ccc242816a924353dc4a791f7120120963b9830e83bb24840ee88251fb5246e476891b094e28ba003c31b000d1d6e3ad8e10934b0554965499d810226724d0c06d00d2157a4cfc43f0c5e267603e855e93374bac93e855e921b2434238426d84fa09b24cac35b06d2284a4c9c17502ee3a524c7c2f7002524ce17b90c2922324445bc43e98c060fa247cc8f9126601d435481971d69262e70281871bcd26160d181a71ec5260e9d3881c92ff0644766497b8b7607421d8c3b11fca3fd41d68fee91cf249c2c288e692ef312c65d8c4b094e31f24baca890af2297a17cc2f90025259e045878492cb06440bd8ea292c33abc0c28f968bf317e4054495b92b6064c0c68f4892bb3f4c3548fee92b73fc40cc8f3892af256c4ab819903363a224adc193031a064474749579d5e065c7984955924e006c2c689518c2e1844644494596de17fc354894526ed17fe2ff818d02f63ca22ffc5ff11f1253e8f985ce928f46b44a3494b8e6653224a4c93d1e723ae40be8fa0928f16b43b844138862104a48bd27d25d615820eec91703b9100e0078d771b46383470584031b0917fe0c08fa08b9f1ccc42f94f70b9e17fa4a2c6a9076f0efc1db905292871a0c23a493d831a064474a493b837a1b4249aceb9032e3ce2499c8f9032e3ae2497c38713ca0dfc4fe492d85660ae4027866104a6095c1ec49298df64c7a141c6a3056d07fe14181fe9123224400143d9805a0b741ec4921a6ee0ec6490905307624132493cc031e7e358213ac27505b1249621f914a9247239c0e286d092430ed41dd9060923f147415d90ce8d6b16b435a8595098524762ca850911da246c253901a923723b450f4919818e1b4248bc3b7077e415a48ac43f0c624b3403e8906921f18a448749138b8e245205bc43b0a0a507405b49118c16185c5ea490f8576457c2b0490d887602da485d33524c20d4a484ca9711ba0b1c165856915211b463688a750c2229c2483c431214524167c581a720e91afe36686be910f287c4828a56818f221c06346d18c2e4daa07cc6d101f124162ba8a6c920715a42c08a6092031944a8648258d52524c47b4517858e145a063c0c7104a3bbc0d88f5a91f323e479a48ff8006293438380030802299247ecf3503023e7247dc23d10d123e679686a91e7123de7e886a91fd1173e1e9840c806b00d42e78425274523d678481a71dcd23ce7838fad03563de2478cfdd1e0e06947bc48ef9fba067c7bc46578cae3c3c7fd81a51f0d09363288253049a4932473c8e70005221e41288870352069c77048ed895e12ac50b48eba03e0ed481b48e99f463bf40d58f7083bb408c1da903a83b70a2414586e505ba076c0ee82b691cf18446a548e58b4a410a471c43f0ac10e9633486e9074923860c08fac91bf3f747a181751f59237616582c7152902de05b84ca91b70b1c54843bd857e46ec1de83b91fd5236612b8b11056d21a63178869010510b6028842d0105235e0c88e9287ab47dc20683d50a091b9e02286e691a703cc26548c78a0a0f343b948c5806e47a245ed467196d22ee3ae876a91731adc3b548b7a02a086c81246978a521a5a45acb6919c5224617384af09563132196c32d0646)) (q (ReplayFast.packedGroup 6 0x1b5c00c8113020607c4961805c83e3006427c84f70226040c39983070bce05ac0b692bf1e8a0dbc34241eb8226006427880cd872605b2055c46108ba3aca052cce51fe500ae43f8e1f12d2322200cc11300261ccc429801926a24af42c9930d265e0aa44bf40198026044c052885300324ffc01587cf133e45b4912869b133a499c21f87ef1342238c066816d03d64b9a015c0a50032267c38b869b002645b44ce92670ab6164c9ff811310a6022c39980ab03e209bc42684550bca00ac87b41f1814a0064a2481130026267c8b69225087e23bc12640cd8cfa1c5c34d808b0e661f0c2ed81f103fe1214a64802d07ae125c1d084e28033044c05288530d7e03341818717251610fc3998029090a1bec48a80190d9d0336052811310a61afc04592c500f2029c93387170df6253a052c013019a02942d585af0226214c045939503b9029646380cd0b5616bc2c9811310a6004c341892102da02940ee81eb95de21ec4cd40a5811605ac0878027014a16ac2d791870d7e138404592f10e6607743b18aef10de21b43b084ef12b607aa463c0130226214c06685ab0b5e4b1407881dd83ba063447547638cae1b44803818d1eb1033642981130ab61afc4638bc3019a10ec98786a10617238ca5240cd819a1d8c4638bc30ab6461c35f930d0226165c91284a1120e056c18588e38d0643740b640cd8ab6231c8c3801302264bc429b916d019a0f6c21b88ef0cae1b4447f90070b4e421a463c11305764b14429485f886e11c2429c01312322d4a367c43f25990ed60c98f4a874706647f9439993822b4456286cf15910be61da903c85e3062476242ad85e200b214fc399053d0a0e9ef848483d7401c7e68fff03d63f3a11ac19711d5044e11a81130b2616bc2d5885302aa238c3b0885f087e4ec4181855f136211c448092bd055a1ccc0aa843f0abe13c417c8393055e4b341d190ef0505217e399890f09ee13e4278918708e226ac95e87330dca4e6400982ed0c0e004c463885f21ee240a487c80d008d23ee7f58f7106363f3a471c11310a605542d585af0b2608d447192bd08e213dcaaf48e3a732031c009916d06060554471855f086e493c46348e3818e45b48c388c78da222167e5817b200d0c0e21f899f0c5e08e41814869833202dc0c08f9690a7044c2d780131021127613d849c9023238c429817b1e551136238867f212a11d422683f48227044c2ad467982ea062c7db43d98d0609cc331424f811e42e2107cfdd076a40920a7c7eb09ee11c2089c2350b2e1a8439988690ec2221408981550fd613dc483820f13564cbc2384113910a0aec11a859708961a8439983d90876247c2b0814f0cf24e7c23686bf01f2093c26c81128cf34c0c46343d9a61a21a411a859700261ccc1ec82a9130623ec98182350b2e004c40842a98e664cbc9f782a90cf123ee48b932d121d20468e3894487b34c0c98682bb046a165c225801312860b841ec891507de539a1ecc7a910220772127d309011e482c12783d88ba31744924404180823802474c18d02f6064474348e3831a214e4298fa282fb05f40bf8ece819b52ac066876490d34c3411a8013272e45b4985918710d20554981833311ce401c83d83b520bd21a611a801322da4c2c8c382bb272e46c44738f59200e05d47e5481182ee26122e7cf911ef21aa47c643d58d5241ea1decf5303023f121ddc31f0636416218bcf871ee60c5c7be42ad81e223ea11fc1ab1f6d08d611a8013047e0ab485787450d0226749ff82e1128d0ab611f82aa852b3c547e281ab1f1909f64dc858d137215dc530424d877a46ec7ee83bb204908fe12685570ab216bc0098235047e09d4a5693d301e24cfc13f826f27f205bc47d8021294209f4370830c84fb09342c985af0ab2155c11f8013046a50343998275295a4f4c07892bd267e09fc13789292096173c3b1927f018e2654368816f20c63dfc7da904f06320a5211fc7a5046a004c481827d047e4a7c434427d877a3f740bd8fac84eb25944338ff2849b08d4009940d07d108d600988e3046a26749ff82ab23fe0b8211ac8e304fa155c1ea84f109f224cc44d86b50b5e4e640098733046a4254881824d0c96263c3b08448846b238c13e855707aa13c427c893311361ad42d78013046a2554474424d8da223a211ac4f109f224cc27b87330bce2044a3f8275046a09343b082ac91fb05ec0c88ea6889325247d18f71035a3fea13ec8e307aa05542b09139120e22149cc84f90f4a004c399890f122e09f4351873f0b2e11241078761018e16da474cfcb1dba05dc80348e387aa004c39988e9212a238c31393b10e2e263a474c3d502aa238c21f855f276213dc27c84f1087e24cc31782390e66263c49987610c4e4e4490f86510559238e00987a511c623a43d448e380261e941ea815511c61ea415d91b111f926167628edd0d523b624bfc6d3114d25ee880893b132626bc795494992923ef40d38f649293068c8f644498d424c3415d8733121e4f5413e88a70da61122475c8eb1e850f5600983d512321ad45a94449893211221eac3d505560f540099095128f004c3d2899d24ce1ea42ad88e98b5e23f21eac01311d21bdc84a8919128e1e9400985930aae0f549668902928f23a40098919212a1e944a2c915120524662d7930292071ea447ec17b03b923be2d792f88f4b) (ReplayFast.packedGroup 6 0x4e5c35a8297031109b628f816f0e6201f4023938b080609ec136429791220a5ca1a897685ab2d94235426d8ede2d4a0c4ced9200606247a9416f80fa10149c5805f0aa213542a9877104da0fcc025851f093e12640b782d507260dd21f9c4050ee201f49c582330a3e147432a898f07e62d4a136c4050b2a01f495384050ee201f49c582330a3e147432a9225131e20420b7c0eb00964bac16c816f04d910163b8807d2716147c2cd8733093a263c5a9440387ea01f21fcc6a31c5e4c021fac629243a457c2b14297852e206c2558c5087e72bbc408430b8da20c2a119c07d087625b4988844b046616541db876f0876222a1dbc6292a7649f2119c07d087625b42ca876d2676146c28f8233019a2f6a185cf91200e0edc7e5416f82de38547328e52852f12bc40d4293a3660a4c14b8f0085f30be418581ad035e3bb2185cef303623d9217ccf0f1f0e06ac7de41c187961064202403b80760702178c2f11e85070617c9024813f1c2c00587aa80fb01f404f85c70b8a070431385f68383027c00783db00fa10ec0e092ef0f0e17d20e0c763001e17142e38e431c2654b411481c90f261b4449381c10afa16041a6851d1ced08ce290850901e64c3c469846d046611ec225849106160f646fd8e151bca4ad46d94399a8262d4a119c4930d9d0776084928a829f4e5c1fc8470813f027c1f4814f0e621d7a04fc14f013e01f40ee84f709e10776a87805e829f053c1f4814f013e074403e90950c46154426a86f70e7e141434083f3004a02b45a9414f829e13541ca807d03a2027c11981dd039f499c0e786268467053c26a839500fa027c11989150b3508ce0e881dc829f01f40e8809f00be42549cb8622813f01f404f83e9029e08cc379875e8467053c21d81550ac613e427b807d013e074411984bd17b611b41cc85e10816239c442439987321f4c89443b7a56a3c62119c43b00fa07449878bda829f01f40e8809f07d210ec0a786f316a6119498784910805073e1199128829f0744408409f8e62027c3af843b03a2053c84a843b03a24874265867f102244840b683f522b65294486409f8e621d7c04f414fa72e234c5a9409f83a2053a03ec1d100fa1dbc3b893df076e4ebc2ca85210fde1afc00783db0b8e1714313865b0c96046417e83070a66031c04f86cf039e242c2718923120914ce2e385c50c4e1b4444a8e62876f01f43b893df0ede07442e385c50c4e48742ca8d21101a244c05781ff92461e9203ec76f0e3201f426a81ff0cfa19320ffc76f03fe01f43ae87330e32263c2a981d110660edc2358915265e1bec29941ff906607fc3b7807d09aa1c6439981d10cfa1dc44c7864d0e7a14142358431123a1ccc4f2839508ce1a6c933807907b101f63b781ff087e505442c807d00d2113431745e980062d8c51f444d8d361ccc38c8047243a074433e87710e7a11342358027257e1cb2226c08f20960f6486084670bd107fe3b787190e6607fc26a81d1106619f44c7864d076d07fe419876f0e661c64023921d03a219f43b881ff089a0eda299c533018d20ce41984d503a21dbc33e87330e321adc4c7864d01f24e7c23548338cbe3482396c4db0c9919ae39694ee88b319ac22c478581221e12416c135264d01c636a80708e5f0d2439746998dea2e8a2b7c6990add206e65e84a7190d097e754825f1f49005e78280171dca069c77a433b872e0cea1eac3d520ed1936326816c87b3023c1ec47ef86de05b219dc81b06751f0e1b9940a8f4b06446cd47638d9a20b23afc51f131d1cee07b84c889e3147c278462390b20772107c0030c46308a01ec03d041e40f2367c0ed197d05c6398837102e11aa62b685830afe3152342c1cb0f250a0e38c876e82e30a0c0b8467d8e761dc232fc5950edd193639a925289bb43940ef84dc889b1cc4242808b0f9e0dc40b843d987b242e21fcd095086e11341fc43958df64cca1c6c3950c9a31041c68be28c9b0e545b846379586099c55743a392a20e8a312d16b17690c4e8879113062517fe02c8625112d02ae055883283eb07d449445e78b0a15b45b045db858e0b2c54942d585aa0b4c04140b78bb621a405b81871e3d176e43480b71e61157e334863689e326ac4c7864d0cbe11ba277c44b05b611ba271c89112ee185c47e446b91d211ac74e81971e3d11ae0c281811d1107fe03a81ff0d5223e40c688d688070f64a5243b78bfe10c21dac6670cda0d4a1d1cc9519190e6621f94850c4d0a36235828c860710fc44d407380e615cc2bc8a46858b0dd4140828a85530aa41da8f3a855306341d1424d81b20394783423591d606043d442078d024d520ffc93d126907c62c68577177907ae2ea8626829f4894408411381ba037c822406f80de3fca02ec235130900660c7818b1d2d004e089801902064a2c009801902aa01742af93fd10bd017627b8207029d00ae21d84708027044c00c81032516044c00c815525961e940898019020605540098593120e4a2435081030e660b6c162816a8027044c00c81032512006427b87a5002601742e585c70b8a194c36993a70d9e1d942fb886d0b2e16bc01585f70b8a171c842825d080624ec741405d803213e427b87a502264bc400981eb0ebe1c5c3b0841300ba182421f889b124a189c97a91d711de0edc90f887f0732195c0048877142d01760f587610ebe))) (q (q (ReplayFast.packedGroup 6 0x13c625784f090cf18a401e473b83a200f22d4d1a50b51197e07b90ce8abf29a4536855f14dd119e139808f08cd15560b28a10877740641dd8f86834f072c0d34491869a395a247c7550eb2252a0bfd06b0b4641a20bac17502fe197c79d440b89221cea0c5c40b194105e62aa848f02f2062c790485f923629a2419c8331421216603e801290a703d49f1430b8616206a426c9bf139e26f48b589ca908b211475281911f3d21160bd81851d6d20ce0b28a5e8a3b181c28e430b8c4e0c2a008cdbd00223802418c9ff22d6279a417c49109952086368881b85ce27dc543916b141d147628e880d8ada1614530431f863e405233cc6790fa7066c0cc8e96832b06540c381991e551db6128920a8cf33b3c0cb8f4a832b3edc0c08f4a82ff19e40bf8fa2803301bc00c8ebb032a3cea32fc1791e550a5e14b865e85333d0c0c6c18d1fb90a4e149903d20260a6478342258a6a016427e4035844a00d226dc06909b5119e23394be84671694aab416f846605ba1c6c389071a4c4c592826716791cb639a887c84e709cc14286628c0b1cb42bf876d0ada18145ff47cd964615e458f47a5916a15fc2b68cd6885f1a0433f946e81db03b4217426984d217f4053448f8f4a3e4a217c48f085d1e960bf8f2c87130dfc1c447959ad233fa264c42700a910be21784c88f0701f413d455da742309213dc27b0ab91dee2c1856d17d51db62b6857f19b91d7e2c1856d18c51d4666a8643176d1cb62b6857f19b119f6304867c85a3168416843fd87fa305a2f7c5ef18351ca60c783bf07663e640c28eb08e4f3af40c88fd08e431c840c8817b1d3d1c867c981851d55063e0c7819102f63a820c7c18f1f291b06360818d02f63c8a360cf9503023cba35dc727031a0644746418f830a3ab20c1c18302f2063c74f46b180122b4a355c2c115d5178e308832b0702178a353c6e923891a461b2840e8827104c8b984148cfb461c240466b975633143218d0c8c6b050ca53462597de188e2bb8c1a8c2732dc3218b9688e71a542394605a2d62e722f7d16b17711456417949888e70594222847288834d7c358809d08825572256c2ff1a0112a66939163199d120e76981971e9d12064939034848f0de4123447d8af22dda1c4c3891145091e374824688e70d6c36092b10c450ff63128d34874b1aec18842498af23432123c2e50c6a2fb2101c5c30e5219a437486110e0a31ec1d288a1113e218443288550be217bc35594990e42086c1fe84ad08fa051c3c1886b00aa1f3412382490c86080a125cc8306b6542205dc3ff0d221c442e184d3088a19f44238845104221844188483090211cc44085150a321a9c254861326ba18143358795049602ea181c3031a8d1c2e2bc8c1a8d7745bc33e46358c6a18ec28687df0c39178e8b386bb0bc507de172832b03ed1b3e2bc8b5a896f036484984b68cfb059453545218da6148232fc65f1aa915860aa8906805700ac0aa856082eb3d2c7f981751f6d197e2bc8d2a8cab0dc4174462386fe4b1c3a844f189e23b3a0b8c08b02e21f3a2fbcfb702f63fca2fac6e30aa1001e06b8006818743f406145e18dee49ba2becc2502ca34aa1eac3d5207915766958577190110ce10e8227202509a621982690fa5154e16e855c8aa31d3c1aa4539aada1572290c6cd0dc21b7c3d741f580b207d421641db8a4214e20cfc19f03b514e6629854318d5053e476814e887310e43e94533893e435a292d52720423fdc1df9038887710ec77d45218a7e14e462e43ad9f463bf40d78ffa834f0eb47f6895d1fbd067e0d381a3033e3e0a0d3cfb9034e3d7a28eca6d0af2295a28dc0fd231914164568855115e215c30b854d0dc6551a221c6170a990f3e269844282df000c0b783cf0af230548b58bb289e306447f944e388d22aea265c0f3280a482c97044af8326219a24ec8e5095e3f5a23ac475093912be2d18fd8895703cc96244a580f655921cec39d072e244224ec9f724862a1a23ac9f7072211d2212c4250b4616947fa4475873a283a226c713185510ee0d381a91dd5109683985a71fed10663218bd688172fcc5c78c9c876f0edc5444405a12e017a201c1bd0b1a287a1d7c66f26fd0eb620183af075a3f42201d01d07723f521fcc9ad200a168c80143f58ef615921f9c5a51fe50f3e2bc8d3082df05bc61443b795c6284a119c56d0b0a08ca19cc32b03f90c0e5df826718410b561738c3d04ce2f7a14bc5850ada35020b7c16f1ab909ee2b6858318e909b6007846308ba365a119cd4526f63522015c437005507fe0078425083239d20b7d16b178d053e51084a5146501f603e814f0b8e171400783db02de4e2c18189ab0d6a073c70880ab0745073e2e285c703fd062618d8b8882df01f421d896d0b2a01f421d896d2622053c32d816f076e1dbc445416f89ea14942e285c70eda3a0c4918e12829f01f40b78731029e062426a86f7271608cc9cb90950d6a073c28f840b131e19344bd42338cbe053a0c4c14f0b2a09b20a7c16f0e6208cc03e851b0a3e06240a786f7131e19349c5827b0d6a11aa13dc7310cfe0fe416a414f8a3e05bc398807d008e4e2c0a786b507ea0dc40b6846a829f01f40b781890e6208cc33f83f916ca053c98b847508e219f43ae83cf07ea0ce4a54844d28fd062628f816f0e6208cc03e853704da263c9c5876f212a) (ReplayFast.packedGroup 6 0xdcc2c98765244a0c2417e93e50b7e075c1bd813f0982463a1bdc6d90a42174403943738b7e1b64290830905fa4f94315837303af1b6429085c50b8e189c72881d686e7003c1ed864b26a6167a0ebd2172481045e026805102de22a40eb81170b8a0c9c3df833713310c9e454816f00a201342e285c712e626444d18713022d0c264bc8308863318342a64309801e0f6c94282dbaa5a0ae62e285c7186617142e38c34849f117473e420f89ce3a020f6c4e70dcd076600784e72775075e00785c5126225341ee896e839f336c6528cf9199e176452341898432262a0a7c9ab055505269dc8e0e827f053c4b5411d885e425a07cc00316c604fa055c01f00d20472020c00316c6505a00ac003130e18344c4401183a200540088041029217142e3862710d2013400783db0da61b7c37086d905121d6c3c981cb1bce15b40c08db9060e4f9499a87af10b234ca020c015002216a435786d90a424f942d44011802a06249ef80412866010417e801503124f7c329865d0ec61afc2d493af0f8610cc15c85d10022145c3d24041802a01042e386e11aea42b4145818927be0b642e28627001e0f6c329865b0cba192c3b193af057a07b43e18477029e45840554041802a06241b793df0b8a171c313800f07b6194c32d865d0c961d8c9d7804108de073c3e1843327a60ae42e8875b0da203e20e7c015001e0f6c2e285c70c4e06243b193af06de4f7c329865d0b520c1c485814f0f0a0ae42e285c70c4e073c07c404186de4f7c329865d03ae1f0c21980f321720ae42e8801d01f2145c02041d7801e0f6c2e285a9060e242c0b6814e83131dc470986852a5905be03689ba829f05ec0c88d828157192c32d800f07b611bc2e28e031ba24cd405581891bfd03e64fb85c70b9608541b98dd6802b074400a402b8c6e2c5a00ac16f002a1cc48bc401582de00ac16d8015281603e412787550eba11ac17b926d063103e6144802b049e1d5416d816f002a502c23582f70dca0bf43ae80f90e7a502c2cb84990a66075a07cc04b06ea154402f401585b600ac0b7828903b203e400a82eb06de060c87990d311761dac5b994e90eaa096c395814f00da01ac0338069259e11aa00ac0f903b20b6c015816f06ea1cf410787590eaa0c2437182ed05de0bdc23584cb2156023c85c807b00ce01dc00a86ff240a111a184c02b02de0dd4107875d05b607643aa87590e7a03e414490f30d6e14a406385e90632132c04790b900ee507c1844319851211ac17e941f0c52075a107c0f90c0a083a07cc1d900560a2426a80f905d60dbc45c40f983b200ac0b783750e7a0c643b784d505121d6435b90ab011e0bb417782f701f20f9c92c90b8863300ac0ec84d505b60a2423582f70d6e1dba0ecc02b03b20dbc3b843098862169c2d18f371f3d093e3b7802a83b300ac0b783750e7a0b6c14483090b321d643aa875d03b20bf4a0f80770c52093c0eb41d9805605bc1ba85990eba1d543ac83090ab61cf416d828908d6023c5b290b900ee50c406381d9253e1492184c02b02de0dd439e82db0b321d643aa875d06120bdc08c941309f6263c2cb83190996454485543198b2e031c18c915108061094422877b06f221ba18cc487091611dc8b08721125a242413d430988d6132c855808f21722f0c89e807b00ce0aec252859708de154c19384dd09410b6e015828905b60dbc39e848f0edd0b6e3b8802a829f14d426d941e80570b6c01587c3063100ae16d950f0055039e18492fb262900ae073802b02de0fe42ca871917b602b40579405004201dc1bd83b1029e04ac303437b85ee49b41bd43f9805605bc18c80ad015e50140108077057604b430383f908074b6c52b42db82de00ac16d940b17b50b6e01582db2826147218cc02b17b50c2e28b89c885b700ac40840e781ce543c2cc80e706de00ac0b7909505b6166c4088bdb08f60bdc18542db863220420c1c5310a520e4a073c16f00560d5c4088bdb01ce2044a098bdb281621ea015c02b03060bf40b782db0e3248940b6912705b21cea16dc7ef0ac200ac0c182f7270605bc1ba8347134e040ca09828921a643cc17e91ef08060b6ca35859b09c64a2498084a08807100c1fc935109dd100e01e947d080500ae3f7816f030600ac96582fd08d115860c192cb05fa05bc234c9a710cd0b6e577803c8057060c081928b0fde00aa0a7c14f10bd00ae2cc81830b2e05bc4d3916d06ea040ca3582890d420fa494488a70e5a00ac36a84fd08d2225c16d44ef8cae16da201c00323a2100c8d5431f97c60de46204183a44a05bc5a98aef0f9e4a7c01e40e7a826502c2cd882f0c0e060c1fc80e70ac213ba18cc37b17b50c5e18b8319063d0dce1b9914513ed1ca627d941e86e727dc4ef8a0e82df0dcc3b8816e86670b7428041d78e521c820b7c36d06e621f40b792ef01de54840eb8151058a44ec02f416f86e621f40b7836d06661ccc4b39413265e1472199c16d10210c2e2849413265e4e0c303830a82b7056c9868332910b37ec0bd8e1490fb074443e416f86e60db40b7487d97b60db40b64433801e0f6ca3794a513550eb621988b683470eb40d481a31de521ee30385b68abf191415441838abe000a030c18300c121be4fc853f13d921b643687090e1e2a2a436c9f90e0627f2435c093018d21a62e285c70c4e1dbc74186851c25)) (q (ReplayFast.packedGroup 6 0x148c63685b7204e2fa2121c0cf0a4631b43b385b717d233bc634852318da2d0416380cf14362e141c18c630ece2b2416c82430cda39042b745b7819e148c6368767170a47fc5648c6b193231a22d5c6e90e065472067c75f18c902560498095019d16a694c889c8b4f18442ec45a386fa07143e8458789a621022c1c6750e7115861c289bc825b1bdc2d6874306de153c37b85ad0e7e1a043a1939722ae1cc42ac816d0ac2501421786b5015a02bc9498021094a04b44818607144215dc52e456182da16b42d78bda87c70f8c2adc1e50d31155685294728aa70d9c90382cb2269154636586db0a01002e06c847f001515364f182c7150d14d628181a3184112d693b84b48a672ef46a28643183d0e5e14492a8828b05141cb8ced1421149666b8c1b05ce190c5dc45218c262fe228ec8dd29a9025604a83f684970b9c5f88b8d02ca092a004c00911b61ac228ac1bd06b6541a277c36f264a13ba27dc6810e8913be85784eb250513b60b1882a89c7058c2aa44dda3fe2bda26dca1315123db4523418382c60594509400d801a060a233c00d08cd132e006872884e7003413944bf801a132a1ecc00d07b112d6006864c8943003482540cd801a033224cc00d10a1124600688d8854f00341534305801a0c120a6c00d0299031600680c484d70034135448f801a1ada038c00d00e1011e006804689130034a644487801a4afa242c00d227d0ac600682b08903003427d4393801a0e4a047c00d011d11a60068488854300341504447801a1212219c00d283d10c6006926c821b0034086442f801a4cba212c00d2519105e00692fe8817003486c4405801a4b82201c00d0e5d0fe600690d287ef003433143e7801a1b921eecad328ea2a821d8c66b18190e4666b94c516950dee0a98cd286e733243538cca83b307641734337940228d4514864313d10cb600687351e8a4cb41d4432787ee00f2184c86b06a90b6e50a826713f90aee3ca82e68573058c0b08c1e809f1b14027427f83523dea136c7230f761c92127c32b13f9086630e809924a9071e4528805038d083e1b494b683ff0954a7441f5a25e195a0aec11b02b907b65c5916b17dd07662f78d4283af4a9443141c9870618720b7c51502dd071e8ed8bbe82df1c140b741b382064a220d1c163104506261c181b282e3485432b416f8d0e54ca061c2ff148d01e605794ad00f2030a0a7cc9f094e330a0a4ccfd1a05030ea1680ad015e0acc01180c2828b28441c889f8827f09fca564117874e031a07cc377034502ae0fa9438814716cc205406d86b217ea028c7090659013e38885f2802b0364327400f89ce0512006c00f03a20032007c015001a003c1ed89ab0b7a16e41074015801a003c00a85bb0b72093c0e44015801a1b642e2864b0b8e1b3429081d727be4f1c9498627029e00346cd8197030a372ca208df8801b003c1ed85c50b8e172c08b80a300d6013c028816f001a35dc7088989131a48040fc93df0b0a26a2006c0a3009e05bc00783db022e01b405580f90b8e171400a813f0f0e105c22b84e1009a00340288193038e0044248413f8b060cda07cc0a300da02ac270804d001a05bc028804f001e0f6c6f08e75026e03e422b8787082e0d3207cc0a3022e019c00e80a904d901b6051806900da045c35f856303b205242d289528147003c1ed80a30f0e07b47888189001e0f6c09f93b11c2207b40518307240203e44d581170fd601f40b885c50ada34ca0f6c00f027e4ec470886bf1b7213b415c4171827e4ec470881170f2504fe051800f07b6045c3c3813f1e2207b209fc1170c961b3435f8405001e0f6c05189ab022e1afc3c380f30da61b3402f817103d9028e08b8309027e1afc00783db0b8a028c10c82bb1b0a118c0ff856d03363814183920118e50aee08b80a3043209b60c981910022363a051c30901f2045c15d826d03fe028c6c2819b00223812051c5a701450aee32586cd07d24f7c84b80af0f060aea09fc5c50b8e04fa10cd40527be0fa20ffc0030b8a171c63e860d18fd03e608b86d90b8a171c290830901f215fc36c852105720c220f6c011043104fe07c85830afe0dca08bc13f05b616ac2d086d90a4205bc028804f009a003c1ed86d30ca6045c1938787082e07b415c87bf09ce38ac3d141ed83fe003400780371cfe37840f68e7485b704fc00783db13560b6c19b93d304d90cde2e285c7128224e4306893685b7012c028881d001e0f6c4d5816f1cf636bc22e84b51255045e36c8521022d04fe09f87630b6204fc3b185ad05b50c262e385c50c4e1d6a16dc5c70b8a189c3ad814f8db2148400783db13560ae418484e705b504fe09f85ab029d0726184952c829f04fc2e385c903922c4c2a7814e83934ec400783db135607247088e0d08ba0c262e385c50746322c3898c92839307249d8800f027e16b418484e1049e168400783db232a26ac2e285c71d0639f41d18336861304fc2d6800f07b626ac184952c866f003c2e285c708ba0cdc6458c9310521c4c40387dd1ce9053e00783db029d0dce2e285c727850cde22e84b885b7117473c413f827e16c416d43098b8a171c24082b9066e161c2b88c7285b7003c1ed89ab03ad083e36c8521001e083c16d413f827e1b64290865b0b8a192c2e4830903ae12fc788818883af1b6429082aa827f1b6429086d30ca6) (ReplayFast.packedGroup 6 0x26e00886f72a061bdc2ca80110e86026c15886f705d250fc0e88961016e0104a5682f5034d025604a84910191049e1c18379141d047e26a822482270d6c0de81610d861fc40c4410985b2002a020d1ad0082207c0b681d1019a0044a8083650a2a2ada020c1d1019a010437b836f204e50fc08382d915fe18e447b410786de13ec1b793250d023d147d791af0805033653488cf13e2033452b800307c60044144810705d64c94a7c89db058e178c533869b21861d3c26c90f50aee1d7450f800b09320b62083c011019a27c4504816d103e0de41ad8fb70eba3eca066c9f114d229bc3448b51070a22ac84e80cd14120d6c40f9238819b27c45348a6f020e271c1b280cc820f295c2cd8577065a287a066c40f000502ae33794ce81030dfc121407f8772002a024c21d0636152a01dc49b23ed002e01d800b1fb900e617b83e6806f124c093400b83a2002c7bc815903023eb40c6800b1ef200d608492228017041c2d990451c8a002c126811300fd002e2d085b3007216bc82380ab1e8600d48228fad006e002c09b84e102a203bc3de91ff03d100de213813b1f5a03fc08f8e45231a23cc01b846100fd00de586847b027900d68228fad026e143c820850902a23eb408f80ef01963c1c12688f3006a115c22e80af009240fa01ac50f2082144428484270276054402284b708f647dc81f84e701021bf48248035201600dc1158301204900de022813b006a00dc213935d00ca45f441487fb0e3e12e41ef83e4804b00941e985f88103020410b840d07922312055c03911c1012621685ff015500e601c804902563d0a024c13300723c1c0988049207e16cc82285a128824b44279904700ae3b142308015208247dc29680cc826716cc8228039049a3c1c0988049207e01142d0847b02663d0c0a8944125a213cc2c79047019a191409d84271d8a00c42308015294e410410b8897085a180494f83ac826704ac01cc0e9205a3d0c722803882631384a208f4309d216bc82340bf888e52ca024c3db017e1dd405f8f431c8a012401cc42f007101262d99045017e3d0c09880490842168412684b310521e74416413188f638c4095c1971d8a04cc85d40bf8b66411402483db008a1684a20810309c20a242d7902b208e47bc322802709ae04ec9448ec51e0e093400a9041025611ec05f840c8257108401b84b3294e20a44138217100e1e341f295150b9a079c12e81f92015012622b845f28963b1201cc1971d89002e27093e51ef2012482385090b1e04ac82285bf084e04c4a2090411f5a03fc01c87ab00163c1c09ed2bd026f061476240498092504c7bc404980923f74a20811f11e6163c152952e826316cc82284270a5e3de428485a1026e04c47a1413789d2146a098c5b3208a109c2978f790a4e14b428485a11c8a05440668fad013213842968289086504ae2d9810780763f72080c48b23ed00ee0dd829902f63eb40c9903305fa0644762803b0686259a024c1bb1c8a012422888f1085e06cc178407f885e3b12024c1c5050e411c09885090a5e4104a098f430066040420e8049026e01fc27480548203038c06d80d5208a3b149d48f0680ff04c42948531027a3eb40808e4504d240941d6822b10e64124144812b07ce01fc083803b069212242eb948a84d304048ef413d83020562098c131020306ec080810911bd04de09b813d1ef20566a098f42826704cc2d99044826716840a58f7902b2411c0a88f4302ae04cc783824d084e09a482088770a1e027c479944b08ae0faa134d0471e8613a412680331ef200144168427204a1e7c8a683ad045609a482443fb81fa4b7c3f9400f8796003a1f5c4e900290f8e02085e887bb28345fe8bff140617645fb43bf8d461d921b8c50318410d3653e864314810cbe6aa853f05cd01060208002864b18443058c2c80832d8c020429d86ba31ec4508899114a1f64263880505390b5e16b832f0785098e33a8583288a098a191c5130a163e3a160d0810a1a3e22086c10d02610ac626a86f7091d09461ad922883f728fc020c0411802508c0fd8b4d04a22b7416081d106ca06f41b7902e84a3508c0208c0106e21a0412882b119d2254c14490f51f5e47fc992840285630ac451f42cf8e6e017a158c2b119c50b36a4884eb1d210ac60fd8b4d037a35b41b48365286e339a0fdc05f0082300481387c080832e7c51f804125ed06fe263816706fa1e2442041b98cda0b2c0dbc7d510ca0f8a0bbc2cb07ba2b640bb85910a462b320bbc2cb13822a841c182c715220f7456c80cf02462b2c0bb81b715620e843eb9280836f134c38a812307060b940b392630f6a1f7c0c483bf064505de06782cb13822b2c2698aa102460e0c56a817715620b940b387cb039105de16583dd15b22b543238ac715420cac06789c11596134c38a812307060b1c54886a30e660b3c16682bf04aa0e8488382b501624a1c0fd83250fc61f943f388610f6e20d444985f1036e06e428c835115a207140df83fb069a0d4ca7b8acd02ee3b442ea83eb0b261214158845487bb0b2c1ee8ab106fe0d6c55086bd02ca2b2a1eec2cb07ba2b5c1b48aa1070a16ac56a43dd85962a841ee88ad10aa2b541a8949106a5148e2b68aca84870d6403682cb28a64862067c0cf18de148c6368c6b0e0631a450d8d57235a2b22067c0cf0ade090c2c98c468adf)))) (q (q (q (ReplayFast.packedGroup 6 0x7149b242a598b60a640098a19056228641528c5d18b60ab42c98c45020e1a2c5c191ff18be09b408f8b3f07422f9a158c1fb03b6328a156d16d18ba316c62c86110532164c44342a598b63174563817700160b645c19433065643b45f383a120b20e0c50c426d870209b214cc6a90b2207ea136cc5b058e1ba4334832b0e1251749ac93670c122b1c0858c568387070c13642878af2041a128d4751705068e34481a284332a8c8b58ae0820f041c66d8219235a2b6a10cccd90432335a083c2cf04a2335c33485a101562ffc1ae8cd925ca2e7444c8159098e041a128c0ab050e2ffa10cc0ab054a2ffa083c0ab17fe0df4172825081570ab45a58cd9020e33743818f7711561de410c8cdb0ea602ac1bd8ada843333640838cdd0e060ab45a58f77115e1f5414482c104322b6ca7693fb18a908661448654820f041c0de8a3c820f0b7416082ad0432041c56d82d90a3a0d947e9421999b20b041568b4b19b6021c14c8cc50e3208641bb8b9d18321c2415842dd99b20bac14482c10e6a0b7466d8299198a1c641828425245a15ea16ec10703a21d9c27742c185ba0b0466e42dd85ba004216fc51d02110b7616e8cd885632b6c1588cd685bb0b741b78cda85bb0a642c88cc4855b0ab466e902719b60b742c8805e85bb331414c8cd8855b0ab451e42c199ae0db456d8357173a103c66c42ad973a335c3878d5728ea2b6c456885502a6334c1a88cd8853328f466b82ad0dd21cdc5ce832b07064d6414c8ada85630cac33486e90d1a0b1ca2e9367168a334a0b7c6690dd254fc1ff885d21fe05bc3bc887518f60ee479942ad97fe091c5ce42a599322e72083c289020d0a6666d829919ba3d140a983a119a628f41b491a322660e4214cccdb173a054c66986ef0cde28f41b487da850f0de45ce426985121412087c2c70015007600e810e817b007405e4253803a0cca127c01d0be9093600e8824849700743bf4243803a1dca112c01d0929086600e862c840700743a741a1803a453a041c01d07ad01a600e86fe80cf007416e402d803a00b2026c01d0105012e02589eb0ae627ba025c9f9003e27ec0258767019a01342ca89ec809b007c4fd89ef0d421ccc28487070a7e15a400989e7089619fca1f83f113e610041ed846f08ee12f41ec404b803e27ec4f7939713ce15a42c980cc803f15e44f7401d80d2019c0e6804b003e00740b5804c82d312ec2cf406ba6e64b92025c04b00d5045e345820280d7086446a404d80962344033801d00d646b485c88c105c20b2c390404b803e0074025804d044a068408b8243235e3a4208bc169022d090e0d08769044a012c02691af0c0d0686112801d003e05ac025804d0342031a112c06900ce073210cc5791199079e04d859883b30c8c16041d5a24a4e22024c139009106fe83b847f20e1069e8a187030b51068e3a68871059106863ae8606821f043c1568168833f1c0c9b681e0831f297452f861714b106361b4835b187d06263558b56827b112c09e415985ca0d7433486e9048e18ec8fa87df111250ec3108218829f07543ff413d8d060fda08fc445023d04de344866d059609143a6835900da21c4220411f86ba059c0df837d1132220c63d87f70d720fd205ac38b06fa2fd202cc6f70136163c096859123de01649fd83ef016a047c09e81371a72296438181459aae46b41a9413d86ae351c52f8cb7071606f489b88b3100a0f1416591ad15ed04de37b91ef07b60b7c94a8857111e0d445df411f81361bdc02c90c70b6a16c409691ef07da0fbc9fd84570e6230e4a09858f0b421384284813702c606f47ad8f9d1f3e011409d811f027a3a7401884c9042e18c417e8fa104563e5209ec163282606f47ad92bd1dde00547cd82f707f1047e06c811e826f02d404d86f7025a47bc02c83ef07b616442c78137146a28e416f8a30826f026c2c88137151611cc7488a10826f02d4345809b0dee016486385b5025a47bc1f7867f27f60f6c2c88c390b1e1354398813714f2093c333884f0fd215341658a810d3e273c38d846707ce0bd40c74137816a1bdc04d8059025a47bc1f783db05be11cc7488a0a816b1bdc04d805927f60d5c86385b50b6204b422b8c39282616442c785a109c21424173813d016a2a1c51984731d22283a05ac163037a3d6c7ce8f9f0276109c2a3883d103212e425880b5023f037c77792bd1d39016604d859100b2257c1ab811f05ce04f409b8577144104de04d859100b2257c1ab811f05ce04f40de8577026e326a09eca5d1a8606f409bc33913ed04ce17b895e823f026c02c91570b6a16c461c94130b22163c74883a7023e0c0c61888bd0266129c7dc817b1fe904ce5f58c7704ce2e1a08fc3a7023e04cc2bb8b9104ce2fd2099c57710620e2c907411f874e047c2bb824a823f053c0cf8a8a80b3026c61c94130dee04b48f783db0b221384284811f00b21c6c748813702660c0c1fe82df183a297c5dd816105ca0d6c19d41338266068c271816502c60b7c5054133874e189c0ac8133028a0c7a099c627074e05642d0813d03123f2c7e08fc70b6a15dc20e813310622e420c4c61110420e745ec41599f7615dc1d1413d84ce283419283871f7504de31382e708ea27dc0ec84ed074e099c7dd844d141904ce1298f6f1f4210a47fc413187162e02095c1cb019903267fd81a11f79) (ReplayFast.packedGroup 6 0x4947c08e5f017a143c8338101000e032c217806e819702647a580cb0f4205f2080c12b20d604947c0850f20ce142421384230201001e05e85090256049406f8f0d20d63e04287906702ea02647a581350066011472f810520a20fec806800703563edc33c944b101e09dc22b868304e2002c43c90db044e47dc8be90652a5623141e49264800f02647a581251f0204d405e81751e1a142409580df020a41441fd900d20d6143c8338033008a397c06685b3032a19e4077944b101e09dc3418271001621e486d8227000e47dc8be9017004a52ac205952a820b02642038678817b04ac83581251f0202647a580fd026a018c0ba852b0a8d018e095906b024a3e0404c8f4b01fa04d40318427084610ac20e906920ca41b483382a9017a414408281290f5a1e9c3f6879b105a15141984105824a3e0472f831b020a405a080c10120d105d6095906b013213a47a5412b81be16bc0e88ff301ff06f409540f5806645343f940df85520266108809905e641a204cc0991f6e084406f80ef0455026604c80dfa05a084204cc21128820a2404c807b01a203d407480ef00163c34767803108c20f8427084a3024a3e04022906b02fe04ec213801520ce45cc208840d08f60874a5340998422037c0e0809902ea510204ccfb701be41940e0906b084603fc2d084e7013208aa07fcfb7044604947c080ff01be41940e0906b0846142410882a1231a08240bf4223838241ac06f84e720c907060e084f90e86153c06f82110446082483442238a9e0fa425180fba5de11c206fc21101be16bc10880df09ee10dc0a8856281bf04947c0906b02761424108804501f63b3c018823d047e16842d9906901be132401495230446002a11fc23d01f63b3c284906b047e00c40928f810276084402282f320d2214c06f84c90016088c01442a1842204947c081ab27c603a4786423d84221384a208fb701f608ae0c28ece81f741ac115823d047e026427094fb00e5026611e8509024a3e0404c918d1f6e03ec945423f842205442d090bf02fd08f60928f811cbe10bc7868645047d08ae108842720d216cc9cf422384420c04806421d8452086c83685fd202d084610884f08203040483242118c8a17da0e0ce5f0a3e011a06ac0db01aa3b3a0bec17d1f6d05d614491ee824b049400cc03500310496a09819480534144111802920190066a09817503ba0062032c13b0a1e4194836841f006201141159033043a049445f88090ff620540e0841b0bd617b430a847b202e0844032421d808a41b4832850f027608ac81985370796107c018823d102a20dc2a4952b0c3e1ddc06d821d1fe508f61159033083e00c40e0841b0bd617b4306860f08f6405c93a82118422034c786422b883e00c406e82290f021ddc93a880b102a049430681c0843b04ec8328d7f0b42118c20440e38766002a06ace5f01c6038406a906920663c34a16940b0d0611941378469054238b2014d0511cbe0874113822b202e40cc83682a700524b6415382ef02320c3a0efc43d097a0132082c3cd091a4c6408285fd03be46e41fb41a1847a068214fc85510260a24aa386e30ba5013e14f812307fe013a14cce9b1d0a069475d410d821a48d4a09930484a34c9416642078c2e0b2c33384d103ca0c3419483c110062194a4386b2838b0dbc17585d2834f550457a419f8a1214fc0e29005246a3dc20adc32b0a7e3fac0ad90048267212c3dc820480fb2cbc0998b37167201f4596870713a6067c59e92031aae22ac5478779235a2d7c59d419f93a6069c59d8767040e067a0d3cb390dd20da463d88a5100a476c58d419f84a22a3a03ec07d167a067c2c88b30833f15b4597409b82da026a099c573165501f603e8b39166e1d2414c8b3b034e2ce459b8a0d0c22219416491ad151d01f60cf8b3716721c6c099874b115e2cbc14c8b3b16722cc4432933d16661bd439885670ad22cac59384d5287e0fbc1f3807d109104ce38d8b39166e1c0c14c8b3b0e620a9445788ad10ae215459785731656135461c86f72a8e0f9c0998b32854b067c3a58b38833f067c2c78b28834f22bc1c681e0833f2ce459b8b31034e18441528b2b0dda150c1c4819e854b2ce415282ad915e450a152c29916761bdc26a84e116721844598850910ae2184432868f26ae501c5939295287e2ccc03e91cc834f2cc45948b39166e0a6459d87310a12283459a871b0d3a18248a188af034e219459593570dee2c9c33f848901350a66152829916610a9659c82ad0e922cdc42d86090c2e2ccc152838d0b550ab62c88b3c854b0d9c0858a8e853315ac5974251859604220fdc25103b619fc9c2950f03f61d9c1e3426d837a058419e837d107107ee0fd856d020d09460ed951f04a20a648d6826c853319fc09b828927f60d5c2078b7484db086455942518cfe301c8d6813715c1076e62d81db18c20944456885517061c3c1368299158e355c50c4299850e317c62d8c5d06a21d1c62b426d97060944455909d17ce0c44083425198b6076c1288c6083b7316c14c8c5318ba0a940ed876718be2e0c12382ad17ce0e8459f868d04d90ab650c8c5d054a076c3b38c5f0dd20a646298c5b06560e0c123935929be2f9a0edca19055a0a640fd81db054a317462d801317060cac1c193af20a90ab614c81fb03b6314c62d801317064a7c50c9375216e)) (q (ReplayFast.packedGroup 6 0xd743748c7b114a201444c84c7113e1f845a7807a812f025c5568c8f1399025e64c824506b20b2c13689fa80eb01440048733012e28445be8383051216440868c1100ca048c03a409780121d9c04b847d16fd025e3b38009012e1c2c61d409780120a2404b80ad016715e450340ad8512025c3748369029e476a04bc0510e66164408680090ece284c609838302460ae403a40518e920bfc004876700a20a1c6044051812e1d2417f87670e6601444fb89eb174e19a4374835d0e720a7444c8b1d098e1a8c083835d06fa047c0b3915d172648642ba8241154604f40ed4051812e1d2417f80090ece1684195805125ee136a028c37905ca1c2419586e906ba091c5f6863b0fbe1ffc444861d00a255341e083c3287608a4070842b00aa265caad8958812f1d9c3a481df029101ee1bc815880ef0bb40f181ef061a08c41cb407582da1d747ae406b85ca0e3c26986412a72134c19f401b837a0df400487670b6a1d740b680291f31005e334806a80131d9c3ae85b500ea00243aa8593002e07fc1758308802f0e4c1278072801301d42da80090eba1d9c39985ad0b62164c3aa859105123d141c9844724ee4a2400b80770036297a03bc32b13ee2e5c4f78bbd154e1a2c0de86e90aa64de438f843a805f2eac1958d0c802f16d403a87670eba00242d685b10b26164403b8755072613343998289088e0bac7a2875902be0ca4013912102d64b0c93b92890116121c0ae8665012e005c15e802f015a0afc117828b05c2084c265807b08e2114c05991f9088a18242b2884710ca1674a6b4097865615e44fd40778eaa1ccc1448447072616442d8876724ee4a240ab801b8e660a24223816b01160bac3ae8f4500120ca43b38017003602b42388481051501d63aa8697072500262da8008805f1a8c883402d9ae20af2004c0c700ee0bac3ae8f4505121d9c39985b10b261d542c88759088e002487a912102d64a24045802d00ea1e4415e8629045e0b8403d840d012e030c17e84cb08e202cc01788f5034a09fa04bc09701874a7c1614097888e05ac04584cb08e209f203ac2d9002e0c2c03a82fd0e4d00b6a09883f0585005e16c8125002d00263aa839305121ccc22385910b2616c43ae8f450ece095404b834704b2024c10182d9005a0a6c1e893991202030c0048016818f1d7403b82890e661d5422380c721ea05ac17d830701161aea063c2890e66111c96140ad8eba3d1412a86a328ee07cca3083070b220a242d68755072612d404184ff0bbe121203bc75d05d60d5493d8f4505121ccc03b80ad0b26024a056c0c728260534360407784b6198432c865105d649ec16c82890e660c2c3908b6f0eda12fc056807708de1d5426541f98dd61c2495740c38ece1d2406181df85fe0a1a011d4432526008c88f808e80130e6c0044039851200e20a2d0af0bc207e2065c0cb03be44f2062cbcb028a2f440628209179e1d9c10b40c5818a08420a2c21113e61d240a24217842e2f020a2cbcd17a21c0c0a28bca842f15b45da4211979e08262bc8bb4838307e41cb41bf846208b4186419d84761e5a0cbc42f0c0d0626147922c81f30dd400340c981f203220bfc3b9000d05f6a09881082eb27dc30b89f282af15e4544413989aa123a022c0370596011209ac135030a060474b41359e56065c754412b884e529c2c484c882530a4c03789d0824b2a6c2bc851c822b145c00541059a1615e4691410186d2001a07dc34d141903de07b85af09fd03de05e84ff09ea03ec1f440ed80de03b207ac3430c0d03b65f28b99073e2c8a073c1bf1e1d037607280dd1db1037e9448091004e040c12940cba30e0fbc33d913d08ee10f498740bd818a53ec1b780bd2a1e189205ec0c52a1e032c05e874905ce099c90440bd8196031405e950f28f615dc51089f70b22044c06740cb818a4d6c06280bd05121cfc32494fb06ae0dbca8791ad212a1cc41228c7514ba01140b680a1037a0cf43fb85890f62041c0ce812d022a032c29c948308d5032e25f80af01de16fa062d1ad212a03141a980cb29f60dbc06f857709b9037e1ab8577138a2ad40b084e5154d0316a7d836f2a1e46b416580c481af297c0328c1d06fa091413c921881ab05943e28aaa81a7091413640cbaa1e46b40bb94fb06de03160b6800b0c521ad4a4e8bda817b0044a7d409b8b22026a052c5db0311028e09c83fa813f1d9c020409987b21282037c3170775019641984e302c23072031c3ef227a19ec9c8824a804b0f340124029857200a2022c4ed2a92306a01bc7c702ca05844e2402983062982003c007005203547f94029800e034472f80291e1a036406980d720d23b3c81985b3006e44e40514037897e031413784048053397c21780990cf1001e095800702fe001c095906b07e6001c2d080290cbe419a014c037000e1684095906b024a3e0404c8f4b01fa04d4022841d02ea03d406f80f700524194261845701cd00de095906b01323d2c2748037024a04ac8358f810916419c287847b1e1a02647a58063013e029407b80fd026a011407a802920ca106c26f881680c7001c095906b0a7a018a014c435005100de00385a1025601bc833803703a246fa014c2170052055c0264037825641ac0928f810b42026424992bd006e3b3c21a843d2a320192037c0070b4203b4003812b02fd001e095906b0132) (ReplayFast.packedGroup 6 0x1dba057c017235a271405785a30afe041c06981e6806f0b2c8d6803681ab15b48d68ab50596306a057d1ad002e2bc41658d2a811f005c008406da35a1cc405790b90cfe023a02cc05900d9006e16c801a8103005c04040d3802e03fc3ae9270818b0e1c497837d026102063b7800a80db15fc0834017802e02f2017c0e113ed00ae16c810e802f0024036801705aa01b40178017001246b4015402f805e257c1658365002e01b417f8009018a04b41f880d3142a2fd40de8081100653ac1e240d381a6289c2bb8a62818b29240698c0a805f01b400b802f00120b6c165825d00da005c017800901a606f461786170a6a05b40629483051e527c3188faa818b3e4c7d084a52935005e1b78016810321943ea866d06ae028433b82610c7e156a00bc06d05fe002400b810b235a020456c857715f50206004806d05fe00bc4af8017021646b4175901106ee02041da8365018a32442bb8d38818b0b2c17587310c2e081c26881e5061a0ca41e08801038a1c043838431019d020667981db15ca0d94103401780da002400b943f193615dc6a1402f85ce00bc004806d05fe341404081bd0dee195458b836505ce0b2c1b78e91287e047464f80a103a6527c75f408180da002462082e7005e02048d68b168103034c173406d818a0b9c017838b018a0b9c03682cb01ae0d5c34481bd0aa901b603680d7235a03141b78abe80db03148d682e701ae01b40408af7018a0b9c06b83570a0e00ba040c37f06ae1a2412281b925761fd4040406d86fe035c39e8357018a0b9c34480f901aa091403681a308b21fe409b92bb006224fc64683c50782186430d814301b643ea06ac0d5235a031457b40f9a35a031406a82e705962bda06ac0d706ae46b406282e701f20b2c06a40f9818a0b9c06b8357235a0ed439e85a101f22aac1ab81650f8903e61bf8689048a01b40d1874d08b204dc95d935f006221c449f8c8d078a0f04222910b0c32186c06d863481af0314173802f235a0314173873105124fec0898af718ee0494165836501f2035a089c11306ca15dc56a412595ee31dc16583651aae035c380870d05d610c46864113837a0e2c3449473116620142bb81770789042e22b943f03f5034e1ad82cb01a503168d6810b0226031414493fb034d042e089895f018a042c8d6837f03c20d4c30b83b5115a1c0c14f837f03c20d4c1da870308860b8ca6e8218821746b4085411f86560e141b0410b8226257c06283530c2e0ed4381828927f6042c0f0934f115e22b4134817710ae0714a5e8ab2822703141ab873d235a4e1408989bf037a0ce454f41138012099c39e9385235a0d5c062884d0a0e2a9a085c38b0ac10316085836f0216044c12e895f05124e1474893fb0c92031409290111d220ddc0af92791156449408f8a2114a20f3c52e411fa0220ddc93c88b3100a27dc195811e824b030438d86f908b50316062810b20220ddc9c2866505d6044c381812506562f4c18c912a824b042c808837702264a6c14493fb1926097453d863906ca02840de8ec703123aba062c10b20220ddc4af8113018a357c195912b11662014539811f86ca258a085c113023e0a249fd81ed0216188a08fc10b02262dec195800906ae206c0de81fc82271a441568113071619b41658689001221943568617018a524449741138cda0b2c38181e1269e0c4c45788b3018a18243ea880512be44241ab81e5078a0644130410b8012099c1bf824502261a2416581e1269e22bc062810b12bd044e004826713ed042e3368357036d03e61b7825081c3283c3218a42818f1da400487708187298c344886d012e1ba4334885b247e182430b80c3125e282ca8b810b137d030e04b885b0d121ba4618818f2a2e054c4e240978f9200be05280971512547c508802f014b288c2bb8a5e805f025c544802f151619fc8d681371395025e04b802f29c1025e05e8974805f297c017815680f70db4080402f805e02f203ad483051e18ba02dc6c7107501464da80f8803702940054017895a00263b3800900ea005c00d404b8e120cac17286e906ba091c5f6863b0fbe1ffc444954d06420b5c1e083c32876086c070859112e208ca00dc01b05cd00061ae86e905ca0de41958000803727dc093832b00361ba41ae82470c761ffc1e18591037a294200dd2f71509005e03a80510e920bfc00487670b42016c0178017065601ec97b8a61132a060c2bb84e5144a428453b40178ece01d400b801b13f5005e02d802f012e014403a82890b221ba41ae866925ca228444c886110ca131c84d804b002e007c2c9837d06ba030c5ca8587172d030e1be86690e66047c2538b1f17562e1ca9886a31102105c1718bb7089e1c5c2f290c3041a019a025c63f0d16030c02589e88187058419e40978c12185c08580c4805f1d9c0048075012e00bc2bc8bbb25ee297a017c0090b221d9c03a80970af22eec52f8113005d025e5f08a89031a058436187f70f6e16441028d2680b701d4028874905fe1d9c04b80c317c22c5402d81bd1511030e03a876700a200243a482ff012e4a8406180c70af22bda063c669232e091402d82cb069e1fd2061caab048a0b2c13689f8812f025c2d0807b06ba1ba463d88a110ca19a406182450596098c0f280c7009627a484c859d13ce0abc0ba40c786ba09b2061c5a100f602b62bc8aa680f7))) (q (q (ReplayFast.packedGroup 6 0x1c0436a86c9016e05746668b9b06e6028a05bd34d0c4e02dc09f8137031e0e0c83d40b7849219d42e088a1113e229442b886510aa201405b8baf23b6294205bc2cb2a8e3ccc68b40418e320102054cfeb0eae3f8200dc0470035027e7a2836d0eae001a027c2010d26013a04dcbeb0af202da01dc04714c606f404d80c106d2001c01d8afb013e48947d1836d06e1027e53194e51ff5026e6a3809b051e298c6888bbf252248b4091832b008e3df204dc09b006634c204dc585018100ee53180c106ce19d46a381c725c900860d084390565003609a881101de02a4010814b01ee065494982850d6a002ca16816102ea00342d785b326fa05e42a883bd0942434404f803b1eca026c88b8fc8838300349cc942d00ae181c0bc4109829e0422049c2550125041606282e501ad005e00b8104837f005c1074029802e00a20ddc017057506e600b832e836f005c29941b5802e136a0c5c017031506ce00b89948357005c40641a7802e073a0d2c017052d068e00b87cc833b005c254418f802e19f20c6c017076d062600b85e68307005c0f84179802e09f20bbc017058905d600b83e882cb005c1614161802e180a02fc01700bd057600b81e882b3005c4214157802e52ea0a7c0171535053600b91b48297005c1554149802e46aa0a2c0170ee1050e00b83748283005c5de413f802e2ec209ec01716c104de00b8a548263005c5ac412d802e2fea095c017146d049600b89e08243005c4fd411d802e2a22089c017187d042e00b8d5481fb005c53040fb802e2f1a07cc017151903c600b8d1481db005c50940e5802e29fa070c01717c1037e00b8b6681bb005c54240db802e348a06bc01717b9035600b8cc081a7005c5b540c7802e35ea062c0171875030600b8d48817f005c6a040bd802e35ba05bc01717e502c600b89cc815f005c53b40ad802e340a055c01719f1028e00b8cce811f02dc05f895681033d1416c4073802e1644525857114a9015600b807280a703ec4fa4043802e2d1c2bc8b488067011c006401da2624a3c2df4019a6a238c42df4015802e01cc8bf827c801b16442c785a10066010c006806d0b6616bc029801900a601b40038e3102da15dc2b9819b033200743e98e851d363b6476d9441002a1354060902b062a3b5a00ed1210de6022c322801d1eae3d4c78e8edf002a3d4414483f880a7005c0368e31004e05b4912834701022bbc40781dd01de0a3c868831d00a60152040c06d006a4894013816d0af215cc0408483002e0a24918838b1a0d020600b8347068a38c40dd86f302be51040a882fd018210c4a4e8701051e0c7410980ec80db01b4003922501020e645a981b30cad020695e81dd0cad01b61ab8080801b005c2c7800d197216446a48043006605b4379815f05120bac1fc838b037a44dc45887b7036a02c40368007244a1df42d980e680db005c021858f001a32e401985911a9244dc1ab836500da2be2040c55f095d01b600b816d02a634dc2c88d49177a1c3c1758d410cce110c6a2400d808600cc0b6858b0156153c26a8289001a030406f8501002e040c961816d0b1602ac08d802706d2001c91282fd0cae0a3ca4e8213063a0156149806f0f99010e00b804300a90186154864509e1010e00b85910af2010c5464033802e16440198061239e2a32030c0170066010c02aca610102005c1b48a608087005c03984d50af20edc0308392806701b42c8858f0a1216840198bdb0b6616bc021805517b604d40a8818520523a1202acbdb026a05448148ef280872f6c09a8151293a002c06e808f0a1202c402182f9052a0124018819b030a001c7b282f705fa0a241838fb107f20e9c439803f04be3f0c02c847f024204ac7e440499d3606ac75440338b424af400282f90c0e16cc2d780ef052a434404f8fc91f623d94779842701b2015c0a380ef032a3cac01984e901fa01540518049044e3e947d3800b05020a8a04fc18100ae027678e81ab1dbd026e00280e51f923cac7d88fc31de600cc0a0822708fe04aa047cdfb030a3672036c17d0b2201b2040c0170b22163c2bc827d00e6297c5318a2d23921c0c3748695075e2962036c14b29060a3c112800d018a504c1d3848280c3005c5448591151a1c6c4fd8a7f06560e1494d8a77239209f202cc017015a2ab2028c0170b0a2ab2023c017018d011600b8d7308322832020c01705a100de0288017806e3a4401b80590696011c175836f235a005c398859b0b324c941d486a500c210c40209491008a07040d9819d037e0ada030d471006d01660238037002e1ff2023c037008e19449c24047806e0dbc87a875d0179011601b836f0af60a6c11b81448083005c1414037802e07440b691ad006e0b6404780410d460114078806c808b023c4b040418512005c3b7874121ce04fc13a4037806e020401b800b008a1cc4047806102f2010400987190136011a020c017008246b43988759097e1272022c045235a2af2022c037002e01147e98fa9039615f2022c0370016027c01b8b6f060e46b4390809d002e072c3d2827b0ada0abc60d8af51a66091433882650faa200c05783c4806f00dc00b855d017a46b404f8045235a00dc0e5856d15ea02bc7cc805914ba342c1af80d31a8502be1be8a5c806f005c165803701fe3e8c04f80d5002e03fc7d1809f0ada02ba04fc017013e) (ReplayFast.packedGroup 6 0x3e0318d0b00a60b9c3748bb906d2019c44c908d0f6650bc6a1800f0b262d7465a888d14b9018e1738bb914ba0e0c029836912fa260428480630dd21c241958067113e229442a880528760b5c39294f307820f0c21581c280cf018c083805323461ce4699867300cd01a6031810700a6468c2c08d3300cf016c63a40638b16014a02ec36900a5016e15781f3230e08e41f7867b00b60e5427f86db09b2019c21f8069227a11dc079808d009a24942ac90db22e1016e15781f3230e08e437d8119023601a403180ca80a7069401980d701ba016c02980c680b702fc06d8163037a081479e87b50c7a0752029c05301b606e4173810b01ba27dc0918145033e4c0c23c4059805a449a029c59301aa036c4fb80dd017e000c1bb812309a6111402983a101a602e4696405389a6048c062810502ce498c3ef81c905cd014632b92f10191013e02e87cf046900be01780f880970084058402f8096055c017886501ba0494346811d009e4d84057404f8096011c084815300960374092811d01da06cc0fb8120805f06ac066800306ee211c401804b024a03742c9802f01fa11142c88137271205ec0c38d248097012c2c9804b001e164409b802f01fa03b41d28120809703342b680fc808b0a241758139018500be0958579145900a61c98142804315e402c89c515ee0da437491db0ffe1de463d8af4802f011c01b40098656002200ac047000d003e1d0800280132fb4374835d06f218ec3ff85a50785000e004800f077e000c36485910e660054270810d002e0b9c4fb81271f0e008409180db0096303a010c12709c203740258a0e802f002400783bf0d9216442c9916d002a1ccc08686d50d46004c27e9305002e028400c84490b660544074952f236e095c1fb81eb293a0f543d481ad0b9d005e00485910026003c1df86c90b2645b400a84130e660434001814d0e02025c01081d9002e281c07e8a5b145a27bc37485c32a7e0b943c540218b42293c4658137145623245028363022d005e004916d002e15e407240178b26005c2bc812a802f003c3518009012e184400a83bf0b22004c98286d50d9213f42c9916d08261ccc22283ff002e420c0a880a70c4e008421c81a10baa025200ac009001e0efc001916d0b22164c00a806f00a60cdc0da802902de025a014c02f05cd005e0048013012e16fc2518088802b002400783bf00061c048b685910b26028400a80130032005c0ce8029008a069c055861101590116022804f02261e64096404f82ce3ef47e4838f0a760382014c1b7020d005e0a68017020e0ec40438521099e00a40278bbb1a7a0b9402d404f820e1e643a84029941a1e6460e4017802e4d2c50686110ae20f7200bc1671f7a0e3c2b88ba1174a2e4c2d38b9a802b053438082e713ee06ec91e8525002a190c0358cca802b15c4602400f802e003c004916d0b22164c00a89f6802f003c004916d0b22164c014804f002e15e406a4017802e15e405e404f8af2034a00bc017009e27da014c00f0af2037200ac05114b9003e00480150052003c5ed4029810252c404f8f45010252c4004800b0b2616448b682c700f9005600a8081296205b47a2809e801f00242c9859100260074040916d001e16fc07780290f1e52c4013821521a204a2014c0090b22004c00785bf01de45b4a58902d00ea08d2007c0810b22004c2d98015014600242c8916d277a03cc2c9828d0b661ccc40881c108ae11b423280990cb205f402a884906aa003c014817b0af24004525400f9f923d947d18fc31f7e143c00740a38b660024039c007030e064c7d1406f80e628ea00ac5910026020403780090b7e00545a9406f80121644040916d273219140b6948909e20bf410a806f003f007c0904081801216440098593003a45b400d80810b66028ca4494b12242085414984150346010c1c180e6814700242c880130b2600740b6801a814300242c8801b000605b203ec07d13ae27744ec88c30176275204fc009022901466858b5d196a013c69d402d8ec2000e001859300121b5c028927b013e0284a44802c814338c4193402d84aa1a8c38b802d220d027e00180510dae49ec12a86a30b261c5c94f919129124e6c15e408183ea0322028c08100a1024e2bc89d880a31c64001800900a200f494886d70b26024c38b80a10526027a050d4890429027e03781a280a3000c36b859301261c6494f93751e8a4344004800b0cae0c2a020d0591e1606c47be401b81924a4417c400380060da400880a08007010407d800300361c64066812303a20524195838301524dd47b887571ed10106020809f00a20044050836b0ada0502050c755000d027e020801b014214fc0708369013d028605080ff03a21d5480240a18e32004c02089f680f34784ab540418b0a1d543b0801b0e3207440a4815902b60e0c08e401b8082006c0018719175a01e457387171e8a0e845aa80a11a25006e38c807900360e840518f4515d9028e38c80790012006c1d085930dae49ec12a86a30e2e028c01380170026006415e925f05a6084a051caa515d2270c57583830656184482c81d720f502862f181f902a6345a00dc7610e323d1400d40938126474c1aa407984ba1c6400d80410e32028c067807900121634078407984ba0e8403c8719019e02847698183070605e2051c6d729f20e8438c80470e2e)) (q (ReplayFast.packedGroup 5 0xd0c147801906da009c18e801c803300442d7800d0de6000c0b68019271a03a42178091093e095481690d10cf205ac1a181110012527c0b2804f0052131415a400d8022000401980030b4200ac2d792912906006c6b5821f0bba065409a800d1c4a1b74145401b800200aca41828f00664a442d785a10036001414a801f1eca37ec7e48ef30276109c0168195026a00340778497004a1044206845321a21a741d3827300460d04145402d81b2054402b949d1d52002c018819b010a118400383071f4a0884009401f8002007c0c2805700590036000800d077a04d422b842f003e3d947958fc91f860fac779403b8012527a001c0110b6600040088003005500460e880108027462496440118086004c00884f100821dba009c0110086018402186f30ede004c4b387550075010e008804700e50106009816c80770a24047402b910a00aa001c003244a16c42d982a90b6216cc00384af007612aa01fcb53007e0002001c0010b624d442d98003007f504c32b4003800600cc01f8169095500fe2d885b316a500ee26085b109e200d64b380090f9d00be07a8050805b0124742402b82fa065c5ed40219e16416402081af03523ec401a8fea803f060404e4009808e0db400f80092a4652740a8857a80130db400f81d102a616cc0078007051e520c31881990336002402b8984803f3ebc1b68060802f000400ad2f102e10026475800e8003008400080b3002600841b48015001e011c1b6804b0012008433a83690af205e401d804500b61a245258a590e1a1bbc9bf400980420da4003836d00960b2c004800b0c52005c5ed85411021005e96b92cb16a50026165949f0015000602a8017009600048508178800300ac00f802105ca0de4270833506d200b433791f500ca0024000402d805a0082015c0210de21ba452280210dde00ac016c57914b100ae01086e9002e012c85080a4802f097419a80168043003c01080af024200bc08f811c8043048401780210162003c08e81bf081d00860a980528027011c02c80130e9200ac0238059002600b40d185930086000c0198020805b062436780de8057024c0174021804204f408082df06863eba010c57902c61114098813327110076007814f05960082009c047001e00ac016839300260174007829106da3ebc03b80830b2e1a840878735265209ac01f401380ba017c0078291021e164c0078013003a49f4a58812f00da181a02fc00f0e9200bc03d802a80bb164414482eb0272017a015c2910055014e0c6802e801f003c2bc8052801f018c68582e7001e34ac02986e91772017403c8068801f003c60d8bb900c6342c173824700a5) (q (ReplayFast.packedGroup 3 0x401a804d09e221fc23882fd00721c740049289005d0026257912f02be00040b9809b016a062c01f82990c660eac0c88b91041623ea003c01706da1e12002c00d008200340088005242a001c0048151039a015c0cd800b253e3b2a005c009001a001490a800702a2527403f4005801205440e6949d00160064000929f004205fc008800902a2527400580190002073494f8021044e034402b80050b5e000c183801b20f241dc7698f0f201e109c0a38031010a1184009401b803200040048151039a4a7c010949d01c50026006801b01de203c86880090116532c12181770499006e006816d007619e4005800d068e) (ReplayFast.packedGroup 2 0x3c02380110006000400686f3008200142df800705522d4c2178014800f003432280090022000c00285bf001a0104019912f000213c417e8007006e00bc1a180eb007900260088003000a16fc00689a50aae01c40aa92d102060104019912f0de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29398 : (runProg 6 (evenMask 217) (s29398,get4 s29398 0) p29398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h90 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29398 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7473 u64 64),(R u1 Z5 1)⟩,⟨Z935,(R Z4968 u79 79),Z935,Z935⟩,⟨Z1787,Z5544,Z1787,Z1787⟩,⟨Z2659,Z6302,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z173 68),Z3839,(R Z7826 u64 64),(R u68 Z173 68)⟩,⟨Z1119,(R Z5050 u79 79),Z1119,Z1119⟩,⟨(R Z1998 u47 47),(R Z5689 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2788 117),(R Z6686 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4330 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1328 90),(R Z5175 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2185 u110 110),(R Z5785 u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2999,(R Z6970 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z4635 u109 109) u120 120),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u32 Z1558 32),(R Z5430 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2362 46),Z5962,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3351,(R Z7256 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,Z7638,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4998 u79 79) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5565 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2683,Z6402,Z2683,Z2683⟩⟩,⟨⟨(R u14 Z248 14),Z3877,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1158,(R Z5090 u91 91),Z1158,Z1158⟩,⟨Z2026,Z5707,Z2026,Z2026⟩,⟨(R u117 Z2846 117),Z6768,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z499,Z4398,Z499,Z499⟩,⟨Z1363,(R (R Z5219 u91 91) u124 124),Z1363,Z1363⟩,⟨(R u111 Z2222 111),(R (R Z5811 u120 120) u124 124),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3073 u64 64),Z7056,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z707,(R Z4694 u120 120),Z707,Z707⟩,⟨Z1594,(R Z5468 u91 91),Z1594,Z1594⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3418,Z7305,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7672 u64 64),Z88⟩,⟨Z1023,(R Z5016 u79 79),Z1023,Z1023⟩,⟨Z1871,(R Z5585 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2731 53),(R Z6489 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z306,(R Z4052 u79 79),Z306,Z306⟩,⟨(R u32 Z1184 32),Z5113,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2071,(R Z5748 u120 120),Z2071,Z2071⟩,⟨(R u57 Z2922 57),Z6823,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4504 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z5249,Z1474,Z1474⟩,⟨Z2250,(R (R Z5833 u109 109) u120 120),Z2250,Z2250⟩,⟨Z3206,Z7116,Z3206,Z3206⟩⟩,⟨⟨Z765,(R Z4909 u79 79),Z765,Z765⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5488 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6130,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z7381,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,Z7735,(R u4 Z156 4)⟩,⟨Z1097,(R (R Z5034 u79 79) u109 109),Z1097,Z1097⟩,⟨(R u46 Z1939 46),Z5671,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2751 117),Z6570,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4166,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5154 u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨(R u121 Z2943 121),Z6901,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4582,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1509,(R Z5290 u109 109),Z1509,Z1509⟩,⟨(R Z2293 u124 124),Z5855,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u111 Z3256 111),Z7183,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4935 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R (R Z5506 u91 91) u124 124),Z1735,Z1735⟩,⟨Z2607,Z6226,Z2607,Z2607⟩,⟨Z3575,Z7435,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7502,(R u1 Z13 1)⟩,⟨Z942,(R Z4972 u79 79),Z942,Z942⟩,⟨Z1799,Z5549,Z1799,Z1799⟩,⟨Z2666,Z6318,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3859,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z5054 u79 79) u124 124),Z1124,Z1124⟩,⟨Z2007,Z5693,Z2007,Z2007⟩,⟨(R u53 Z2808 53),Z6733,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4346 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1334 90),Z5181,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2189,(R Z5789 u109 109),Z2189,Z2189⟩,⟨(R u57 Z3003 57),Z6983,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4656,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u32 Z1562 32),(R Z5448 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z5978,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3357,(R Z7277 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7644,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5002 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z5570,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6426,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1163,(R Z5096 u91 91),Z1163,Z1163⟩,⟨Z2036,Z5720,Z2036,Z2036⟩,⟨Z2878,(R Z6778 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z517,Z4418,Z517,Z517⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨(R u111 Z2228 111),(R Z5817 u109 109),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7066,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z713,Z4704,Z713,Z713⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5472 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2472,Z6070,Z2472,Z2472⟩,⟨Z3425,Z7333,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R Z7687 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5020 u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1891 53),(R Z5655 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z6498,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4085 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1196 32),Z5129,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2081 u120 120),Z5756,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2930 121),Z6830,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4542 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,Z5266,Z1485,Z1485⟩,⟨Z2266,(R Z5837 u109 109),Z2266,Z2266⟩,⟨Z3211,Z7135,Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R Z4917 u79 79) u120 120),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1659,(R Z5493 u91 91),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6150,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R Z7391 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R Z7758 u64 64),(R u68 Z161 68)⟩,⟨Z1102,(R (R Z5038 u79 79) u120 120),Z1102,Z1102⟩,⟨Z1962,(R Z5676 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2755 53),Z6606,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4194 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1251 57),Z5160,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u46 Z2149 46),Z5773,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2947 57),Z6908,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4588,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5307 u120 120) u124 124),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u46 Z2350 46),(R Z5860 u124 124),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7193,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4955 u79 79) u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1744,Z5523,Z1744,Z1744⟩,⟨Z2611,Z6238,Z2611,Z2611⟩,⟨Z3581,Z7442,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3639,Z7568,(R u1 Z17 1)⟩,⟨Z966,(R (R Z4976 u79 79) u124 124),Z966,Z966⟩,⟨Z1815,(R Z5556 u124 124),Z1815,Z1815⟩,⟨Z2671,Z6342,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z212 65),Z3863,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z5061,Z1129,Z1129⟩,⟨(R u111 Z2011 111),Z5697,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2818 53),Z6739,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4362 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1338 90),(R Z5188 u120 120),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2199,(R Z5795 u109 109),Z2199,Z2199⟩,⟨(R u57 Z3013 57),(R Z7015 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4680 u120 120),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1566,(R Z5453 u91 91),Z1566,Z1566⟩,⟨(R u111 Z2433 111),Z5994,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3380,(R Z7292 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7650,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5006 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z5577 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6454,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨Z1174,Z5103,Z1174,Z1174⟩,⟨Z2051,(R Z5726 u109 109),Z2051,Z2051⟩,⟨(R Z2883 u64 64),Z6784,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4480,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1418 u26 26),Z5228,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u111 Z2234 111),(R Z5822 u109 109),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7072,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z722,(R Z4717 u120 120),Z722,Z722⟩,⟨(R u32 Z1609 32),(R Z5479 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2488 111),(R Z6098 u64 64),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3456,(R Z7352 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,(R Z7696 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5025 u79 79) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),Z5662,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R Z6530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R (R Z4108 u79 79) u120 120),Z334,Z334⟩,⟨Z1205,Z5133,Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R Z5761 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),Z6848,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4562,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,Z5276,Z1497,Z1497⟩,⟨Z2270,(R Z5843 u120 120),Z2270,Z2270⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7157 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4922 u79 79) u91 91),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R Z5498 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6174,Z2581,Z2581⟩,⟨Z3527,Z7423,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R Z7781 u64 64),(R u68 Z165 68)⟩,⟨Z1108,(R Z5042 u79 79),Z1108,Z1108⟩,⟨(R Z1972 u110 110),(R Z5680 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2760 53),Z6630,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4222 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z5165 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,Z5777,Z2166,Z2166⟩,⟨(R u57 Z2952 57),Z6923,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4605 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1535,(R Z5311 u124 124),Z1535,Z1535⟩,⟨(R u46 Z2354 46),(R Z5865 u120 120),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7201 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z897,(R (R Z4959 u79 79) u91 91),Z897,Z897⟩,⟨Z1760,(R Z5529 u124 124),Z1760,Z1760⟩,⟨Z2635,Z6262,Z2635,Z2635⟩,⟨Z3591,Z7451,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7604 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4992 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R Z5561 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,Z6362,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,Z5067,Z1146,Z1146⟩,⟨(R u111 Z2018 111),(R Z5703 u120 120),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2822 53),Z6759,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u90 Z476 90),Z4382,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨(R Z2215 u47 47),(R Z5804 u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3037 121),(R Z7036 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4684 u124 124),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1570,(R Z5462 u91 91),Z1570,Z1570⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z6010,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,Z7655,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5011 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R (R Z5581 u120 120) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),Z6466,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z301,Z3950,Z301,Z301⟩,⟨Z1179,Z5109,Z1179,Z1179⟩,⟨Z2056,(R Z5730 u109 109),Z2056,Z2056⟩,⟨(R u57 Z2917 57),Z6791,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4496,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,(R Z5232 u124 124),Z1469,Z1469⟩,⟨Z2243,(R Z5827 u109 109),Z2243,Z2243⟩,⟨(R Z3180 u64 64),Z7080,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z731 u47 47),Z4732,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u32 Z1617 32),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2498,Z6110,Z2498,Z2498⟩,⟨Z3467,Z7364,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,(R Z7704 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z5030 u79 79) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,Z5667,Z1928,Z1928⟩,⟨(R u117 Z2745 117),Z6546,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4130 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5137,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5765 u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2939 121),(R Z6873 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4573 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1502 32),Z5283,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2281,(R Z5850 u124 124),Z2281,Z2281⟩,⟨(R u111 Z3245 111),(R Z7172 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4929 u79 79) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5502 u91 91),Z1706,Z1706⟩,⟨Z2600,Z6202,Z2600,Z2600⟩,⟨Z3540,Z7429,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R Z7790 u64 64),(R u68 Z169 68)⟩,⟨Z1115,(R Z5046 u79 79),Z1115,Z1115⟩,⟨(R Z1976 u110 110),(R Z5685 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2784 117),Z6654,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4246,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1322 90),(R Z5170 u109 109),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2178,Z5781,Z2178,Z2178⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6937,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4624 u109 109),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u32 Z1554 32),(R Z5425 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z5870 u120 120) u124 124),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3331,(R Z7237 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z913,(R (R (R Z4963 u79 79) u91 91) u124 124),Z913,Z913⟩,⟨Z1764,(R Z5534 u109 109),Z1764,Z1764⟩,⟨Z2647,Z6286,Z2647,Z2647⟩,⟨Z3596,Z7459,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R Z7478 u64 64),(R u1 Z7 1)⟩,⟨Z938,(R Z4969 u79 79),Z938,Z938⟩,⟨Z1788,Z5546,Z1788,Z1788⟩,⟨Z2660,Z6306,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),Z3840,(R Z7832 u64 64),(R u68 Z174 68)⟩,⟨Z1121,(R (R (R Z5051 u79 79) u120 120) u124 124),Z1121,Z1121⟩,⟨(R Z2003 u47 47),(R Z5690 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2789 117),(R Z6710 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4334 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1329 90),Z5177,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2186,(R Z5786 u124 124),Z2186,Z2186⟩,⟨(R u57 Z3000 57),Z6972,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4638 u109 109) u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 Z1559 32),(R Z5444 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5966,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z7641,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z4999 u79 79) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z5567,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,Z6410,Z2689,Z2689⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨Z1160,(R Z5092 u91 91),Z1160,Z1160⟩,⟨Z2030,(R Z5709 u109 109),Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z6769,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z512,(R Z4406 u120 120),Z512,Z512⟩,⟨Z1364,(R Z5220 u91 91),Z1364,Z1364⟩,⟨Z2223,(R Z5812 u120 120),Z2223,Z2223⟩,⟨(R Z3074 u64 64),Z7057,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z708,(R Z4696 u120 120),Z708,Z708⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5469 u91 91) u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u46 Z2465 46),Z6042,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3420,(R Z7306 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,Z7673,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5017 u79 79) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z5586,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R Z6490 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,(R Z4053 u79 79),Z310,Z310⟩,⟨Z1186,Z5114,Z1186,Z1186⟩,⟨(R Z2077 u120 120),(R Z5751 u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2927 57),Z6827,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4506,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,(R Z5254 u120 120),Z1476,Z1476⟩,⟨Z2254,(R (R Z5834 u109 109) u120 120),Z2254,Z2254⟩,⟨(R Z3207 u110 110),(R Z7117 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4912 u79 79),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5490 u91 91) u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6138,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z7382 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3791,Z7739,(R u4 Z157 4)⟩,⟨Z1098,(R (R Z5035 u79 79) u109 109),Z1098,Z1098⟩,⟨(R u46 Z1942 46),(R Z5672 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2752 117),Z6594,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4174 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,Z5155,Z1235,Z1235⟩,⟨Z2138,(R Z5770 u120 120),Z2138,Z2138⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z603 14),Z4585,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u14 Z1510 14),(R Z5294 u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2294 u124 124),Z5856,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u111 Z3257 111),Z7186,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z859,(R Z4936 u79 79),Z859,Z859⟩,⟨Z1736,(R (R Z5507 u91 91) u124 124),Z1736,Z1736⟩,⟨Z2608,(R Z6230 u64 64),Z2608,Z2608⟩,⟨Z3577,Z7437,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7511 u64 64),(R u1 Z14 1)⟩,⟨Z950,(R Z4973 u79 79),Z950,Z950⟩,⟨Z1808,Z5550,Z1808,Z1808⟩,⟨Z2667,Z6322,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R (R Z5055 u79 79) u124 124),Z1125,Z1125⟩,⟨(R u111 Z2008 111),(R Z5694 u120 120),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2809 53),Z6736,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4350 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1335 90),Z5182,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2191,(R (R Z5792 u109 109) u120 120),Z2191,Z2191⟩,⟨(R u57 Z3010 57),(R Z6991 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4662 u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u32 Z1563 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5982,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨Z3359,Z7281,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,Z7645,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5003 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5573 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2715 u120 120),Z6430,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1165,(R (R Z5099 u91 91) u124 124),Z1165,Z1165⟩,⟨Z2038,(R Z5722 u124 124),Z2038,Z2038⟩,⟨(R Z2880 u64 64),Z6781,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4472,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1401 32),Z5225,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2230,(R (R Z5819 u109 109) u120 120),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z716,(R (R Z4709 u120 120) u124 124),Z716,Z716⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5473 u91 91) u109 109),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 Z2485 111),Z6078,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3427,Z7341,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,Z7688,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5021 u79 79) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),Z5657,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6502,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,(R Z4087 u79 79),Z330,Z330⟩,⟨(R u32 Z1197 32),(R Z5130 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2082 u120 120),(R Z5757 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2931 121),(R Z6838 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4554,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R Z5269 u109 109),Z1487,Z1487⟩,⟨Z2267,Z5838,Z2267,Z2267⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7136 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z4918 u79 79) u124 124),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u1 Z1663 1),(R (R Z5495 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6162,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,(R Z7397 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R Z7762 u64 64),(R u68 Z162 68)⟩,⟨Z1103,(R (R Z5039 u79 79) u124 124),Z1103,Z1103⟩,⟨Z1963,(R Z5677 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z6610,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4198,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5161 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2151,Z5774,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6912,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4592 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u14 Z1520 14),(R Z5308 u120 120),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 Z2351 46),(R Z5861 u124 124),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7196,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z887,(R (R Z4956 u79 79) u91 91),Z887,Z887⟩,⟨Z1746,(R Z5524 u109 109),Z1746,Z1746⟩,⟨Z2613,Z6246,Z2613,Z2613⟩,⟨Z3585,(R Z7443 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7577 u64 64),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),(R Z4977 u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1816,Z5557,Z1816,Z1816⟩,⟨Z2673,(R Z6346 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z213 65),Z3864,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,Z5064,Z1134,Z1134⟩,⟨(R u111 Z2012 111),(R Z5698 u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2819 53),Z6742,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,(R Z4366 u91 91),Z436,Z436⟩,⟨(R u90 Z1339 90),(R Z5189 u120 120),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2204,(R Z5798 u120 120),Z2204,Z2204⟩,⟨(R u57 Z3014 57),(R Z7021 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4681 u124 124),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1567,(R Z5454 u91 91),Z1567,Z1567⟩,⟨(R u111 Z2435 111),Z5998,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3382,Z7295,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,(R Z7651 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5008 u79 79) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z5578 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z6456,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨Z1176,Z5105,Z1176,Z1176⟩,⟨Z2052,(R Z5727 u109 109),Z2052,Z2052⟩,⟨(R Z2885 u64 64),Z6785,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z546,(R Z4482 u109 109),Z546,Z546⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5229,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2235,(R (R Z5824 u109 109) u120 120),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7073,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4718 u120 120),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1611 32),(R (R Z5481 u91 91) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2489 111),(R Z6100 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3460,Z7353,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3776,Z7699,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R (R Z5026 u79 79) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),Z5663,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),(R Z6532 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4110 u79 79) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,(R Z5134 u120 120),Z1209,Z1209⟩,⟨(R u57 Z2095 57),(R Z5762 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z6855 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4564,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z5277 u109 109),Z1498,Z1498⟩,⟨Z2272,(R (R Z5847 u120 120) u124 124),Z2272,Z2272⟩,⟨(R Z3237 u47 47),(R Z7162 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4923 u79 79),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1698 65),(R (R Z5499 u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6186,Z2582,Z2582⟩,⟨Z3528,Z7424,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,Z7782,(R u68 Z166 68)⟩,⟨Z1110,(R (R Z5043 u79 79) u120 120),Z1110,Z1110⟩,⟨Z1973,(R Z5681 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4230,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1316 90),(R Z5166 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2171,Z5778,Z2171,Z2171⟩,⟨(R u57 Z2954 57),(R Z6931 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4608 u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u90 Z1544 90),Z5312,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z5866 u124 124),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3317,(R Z7226 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4960 u79 79) u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1761,Z5530,Z1761,Z1761⟩,⟨Z2639,Z6266,Z2639,Z2639⟩,⟨Z3593,(R Z7452 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7633,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4993 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R (R Z5562 u109 109) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,Z6370,Z2679,Z2679⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨Z1151,Z5071,Z1151,Z1151⟩,⟨(R u111 Z2020 111),(R Z5704 u120 120),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2843 117),(R Z6763 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u90 Z482 90),Z4386,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1349,(R Z5208 u91 91),Z1349,Z1349⟩,⟨(R u111 Z2216 111),Z5805,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3039 121),Z7048,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4686,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1571,(R Z5464 u91 91),Z1571,Z1571⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z6022,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨Z3413,Z7300,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,Z7658,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5012 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z5582 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z6470,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z302,Z3954,Z302,Z302⟩,⟨Z1180,Z5110,Z1180,Z1180⟩,⟨Z2058,Z5732,Z2058,Z2058⟩,⟨(R u57 Z2918 57),(R Z6792 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4498 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,Z5233,Z1470,Z1470⟩,⟨Z2245,(R (R Z5828 u109 109) u120 120),Z2245,Z2245⟩,⟨Z3197,(R Z7081 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z758,(R Z4904 u79 79),Z758,Z758⟩,⟨(R u32 Z1618 32),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2499,Z6114,Z2499,Z2499⟩,⟨Z3488,Z7368,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R Z7711 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z5031 u79 79) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1933 46),(R Z5668 u120 120),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2747 117),Z6562,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4134,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1231 u120 120),(R Z5149 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2123 121),(R Z5766 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z6877 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4574 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5285 u109 109),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R Z2289 u124 124),(R Z5851 u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3246,Z7173,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z840 65),(R Z4930 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1712,Z1712⟩,⟨Z2601,Z6206,Z2601,Z2601⟩,⟨Z3543,Z7432,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R Z7796 u64 64),(R u68 Z170 68)⟩,⟨Z1116,(R (R Z5047 u79 79) u120 120),Z1116,Z1116⟩,⟨Z1977,(R Z5686 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2785 117),Z6666,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,Z4250,Z387,Z387⟩,⟨(R u90 Z1325 90),(R Z5171 u109 109),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2182,Z5782,Z2182,Z2182⟩,⟨(R u121 Z2980 121),Z6941,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4626 u109 109),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u32 Z1555 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2359 46),(R Z5871 u120 120),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3337,Z7239,Z3337,Z3337⟩⟩,⟨⟨Z917,(R (R Z4964 u79 79) u91 91),Z917,Z917⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨Z2648,(R Z6292 u64 64),Z2648,Z2648⟩,⟨Z3613,(R Z7460 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7482 u64 64),(R u1 Z9 1)⟩,⟨Z940,(R Z4970 u79 79),Z940,Z940⟩,⟨Z1789,(R Z5547 u120 120),Z1789,Z1789⟩,⟨Z2661,Z6310,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R Z7836 u64 64),(R u1 Z176 1)⟩,⟨Z1122,(R (R Z5052 u79 79) u120 120),Z1122,Z1122⟩,⟨Z2004,Z5691,Z2004,Z2004⟩,⟨(R Z2805 u120 120),(R Z6730 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4336 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1330 90),(R Z5179 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2187 u110 110),(R Z5787 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3001 57),Z6973,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4644 u109 109),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u32 Z1560 32),(R Z5445 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5970,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3353,Z7263,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R Z7642 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5000 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z5568 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,Z6414,Z2696,Z2696⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨Z1161,(R Z5093 u91 91),Z1161,Z1161⟩,⟨Z2032,Z5715,Z2032,Z2032⟩,⟨(R u117 Z2848 117),Z6774,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z514,(R Z4410 u124 124),Z514,Z514⟩,⟨Z1366,(R Z5221 u91 91),Z1366,Z1366⟩,⟨Z2224,(R Z5813 u120 120),Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z7058,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z710,(R Z4697 u124 124),Z710,Z710⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5470 u91 91) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 Z2467 46),Z6054,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3422,(R Z7319 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R Z7677 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5018 u79 79) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z5653,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R Z6492 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,(R Z4066 u79 79),Z317,Z317⟩,⟨(R u32 Z1190 32),Z5127,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2079 u120 120),(R Z5753 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2928 57),(R Z6828 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4520,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1479,Z5256,Z1479,Z1479⟩,⟨Z2256,(R (R Z5835 u109 109) u124 124),Z2256,Z2256⟩,⟨(R Z3208 u110 110),Z7119,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4913 u79 79) u109 109),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5491 u91 91) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6142,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7387 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3800,(R Z7747 u64 64),(R u4 Z158 4)⟩,⟨Z1100,(R Z5036 u79 79),Z1100,Z1100⟩,⟨Z1954,Z5673,Z1954,Z1954⟩,⟨Z2753,(R Z6600 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),(R Z4178 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),Z5156,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,(R Z5771 u124 124),Z2140,Z2140⟩,⟨(R u121 Z2945 121),Z6905,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4586,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5295 u124 124),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R Z2321 u47 47),(R Z5858 u120 120),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3259,(R Z7187 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z864,(R (R Z4952 u79 79) u91 91),Z864,Z864⟩,⟨Z1738,(R Z5508 u91 91),Z1738,Z1738⟩,⟨Z2609,(R Z6232 u64 64),Z2609,Z2609⟩,⟨Z3578,Z7438,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7530 u64 64),(R u1 Z15 1)⟩,⟨Z956,(R Z4974 u79 79),Z956,Z956⟩,⟨Z1813,(R Z5551 u109 109),Z1813,Z1813⟩,⟨Z2668,Z6326,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3861,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,(R Z5056 u79 79),Z1127,Z1127⟩,⟨Z2009,(R Z5695 u124 124),Z2009,Z2009⟩,⟨(R u53 Z2810 53),Z6737,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4354 u91 91) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1336 90),(R Z5183 u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2193,(R (R Z5793 u109 109) u124 124),Z2193,Z2193⟩,⟨(R u57 Z3011 57),(R Z7000 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4676,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1564,(R (R Z5451 u91 91) u124 124),Z1564,Z1564⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5986,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3373,(R Z7282 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7646,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5004 u79 79) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5574 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u124 124),Z6442,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1167,(R Z5100 u91 91),Z1167,Z1167⟩,⟨Z2040,Z5723,Z2040,Z2040⟩,⟨(R Z2881 u64 64),Z6782,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4474,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1404,Z5226,Z1404,Z1404⟩,⟨(R u111 Z2232 111),(R (R Z5820 u109 109) u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7070,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z717,(R (R Z4711 u120 120) u124 124),Z717,Z717⟩,⟨(R u32 Z1607 32),(R Z5474 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2486 111),Z6082,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3428,(R Z7342 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,Z7691,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5022 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R Z5660 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6514,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4092 u79 79) u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1200 32),Z5131,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2083,(R Z5758 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6839,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4556,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z5270,Z1495,Z1495⟩,⟨Z2268,(R Z5839 u120 120),Z2268,Z2268⟩,⟨(R Z3233 u64 64),Z7139,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4919 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5496 u91 91) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6166 u64 64),Z2560,Z2560⟩,⟨Z3505,(R Z7410 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R Z7768 u64 64),(R u68 Z163 68)⟩,⟨Z1104,(R Z5040 u79 79),Z1104,Z1104⟩,⟨Z1966,Z5678,Z1966,Z1966⟩,⟨(R u53 Z2757 53),Z6622,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4206,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5162 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u46 Z2154 46),(R Z5775 u120 120),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2949 57),(R Z6916 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4599,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u90 Z1531 90),(R Z5309 u120 120),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5862,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7197,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4957 u79 79) u91 91),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨Z2623,Z6250,Z2623,Z2623⟩,⟨Z3586,Z7444,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7587 u64 64),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z4978 u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1817,(R Z5559 u109 109),Z1817,Z1817⟩,⟨Z2675,(R Z6348 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R Z5065 u109 109),Z1135,Z1135⟩,⟨Z2013,(R Z5699 u124 124),Z2013,Z2013⟩,⟨(R u53 Z2820 53),Z6746,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,(R Z4368 u91 91),Z440,Z440⟩,⟨(R u90 Z1340 90),(R Z5190 u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2210 u47 47),Z5800,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3015 57),(R Z7026 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4682 u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1568,(R Z5455 u91 91),Z1568,Z1568⟩,⟨(R u111 Z2444 111),Z6002,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3385,Z7296,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,Z7652,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5009 u79 79) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z5579,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),Z6458,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z290,Z3919,Z290,Z290⟩,⟨Z1177,(R Z5107 u109 109),Z1177,Z1177⟩,⟨Z2053,(R (R Z5728 u109 109) u120 120),Z2053,Z2053⟩,⟨(R u57 Z2914 57),Z6787,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4490,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨Z2239,(R (R Z5825 u109 109) u124 124),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7076,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4722 u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1612 32),(R (R Z5482 u91 91) u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2490 111),Z6102,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3462,Z7360,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,Z7700,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R Z5027 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1919 u109 109),(R Z5664 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2743 117),Z6538,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4116 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1211,(R Z5135 u124 124),Z1211,Z1211⟩,⟨(R u121 Z2112 121),(R Z5763 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2937 121),(R Z6862 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4566,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,Z5278,Z1499,Z1499⟩,⟨Z2275,(R Z5848 u120 120),Z2275,Z2275⟩,⟨(R u111 Z3243 111),Z7165,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4926 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R (R Z5500 u91 91) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6194,Z2598,Z2598⟩,⟨Z3531,Z7425,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,Z7785,(R u68 Z167 68)⟩,⟨Z1113,(R (R Z5044 u79 79) u124 124),Z1113,Z1113⟩,⟨(R Z1974 u110 110),(R (R Z5683 u109 109) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2762 53),Z6646,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4238 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1317 90),(R (R Z5168 u109 109) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2176,(R Z5779 u120 120),Z2176,Z2176⟩,⟨(R u121 Z2977 121),Z6934,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4610 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5421 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2356 46),(R Z5867 u124 124),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3319,Z7228,Z3319,Z3319⟩⟩,⟨⟨Z903,(R (R Z4961 u79 79) u91 91),Z903,Z903⟩,⟨Z1762,Z5531,Z1762,Z1762⟩,⟨Z2645,Z6270,Z2645,Z2645⟩,⟨Z3594,Z7455,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7634,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z4994 u79 79) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R (R Z5563 u109 109) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z6394,Z2680,Z2680⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨Z1153,Z5072,Z1153,Z1153⟩,⟨(R u111 Z2021 111),(R Z5705 u124 124),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2844 117),Z6764,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4390 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1353,(R Z5212 u91 91),Z1353,Z1353⟩,⟨(R u111 Z2220 111),(R Z5808 u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7052 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u14 Z673 14),Z4690,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1572,(R (R Z5465 u91 91) u109 109),Z1572,Z1572⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z6028 u64 64),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3415,Z7301,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R Z7659 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5013 u79 79) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R Z5583 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6474,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z303,(R Z3958 u120 120),Z303,Z303⟩,⟨Z1181,(R Z5111 u120 120),Z1181,Z1181⟩,⟨Z2060,Z5737,Z2060,Z2060⟩,⟨(R u57 Z2920 57),Z6818,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4502 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1471,Z5234,Z1471,Z1471⟩,⟨Z2247,(R (R Z5829 u109 109) u124 124),Z2247,Z2247⟩,⟨Z3199,Z7108,Z3199,Z3199⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R (R Z4906 u79 79) u91 91),(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨(R u32 Z1620 32),(R (R Z5486 u91 91) u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2500,Z6122,Z2500,Z2500⟩,⟨Z3489,(R Z7369 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7726 u64 64),(R u4 Z154 4)⟩,⟨Z1076,(R (R (R Z5032 u79 79) u109 109) u120 120),Z1076,Z1076⟩,⟨(R u46 Z1935 46),(R Z5669 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2748 117),(R Z6566 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4142,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5150,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z5767 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R Z6883 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,(R Z4578 u124 124),Z595,Z595⟩,⟨(R u32 Z1504 32),(R (R Z5288 u109 109) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2291 u124 124),Z5852,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u111 Z3247 111),Z7179,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4932 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R (R Z5504 u91 91) u120 120),Z1729,Z1729⟩,⟨Z2602,Z6210,Z2602,Z2602⟩,⟨Z3550,(R Z7433 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,(R Z7807 u64 64),(R u68 Z171 68)⟩,⟨Z1117,(R (R Z5048 u79 79) u124 124),Z1117,Z1117⟩,⟨Z1978,Z5687,Z1978,Z1978⟩,⟨(R u117 Z2786 117),(R Z6670 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4314 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1326 90),Z5172,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2183 u110 110),(R (R Z5783 u120 120) u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z6945 u64 64),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4633 u109 109) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1556 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2360 46),Z5954,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3339,(R Z7247 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z922,(R (R Z4965 u79 79) u91 91),Z922,Z922⟩,⟨Z1771,Z5542,Z1771,Z1771⟩,⟨Z2649,Z6294,Z2649,Z2649⟩,⟨Z3614,Z7462,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7488 u64 64),(R u1 Z12 1)⟩,⟨Z941,(R (R Z4971 u79 79) u109 109),Z941,Z941⟩,⟨Z1790,(R Z5548 u124 124),Z1790,Z1790⟩,⟨Z2665,Z6314,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z3858,(R Z7842 u64 64),(R u1 Z186 1)⟩,⟨Z1123,(R (R Z5053 u79 79) u120 120),Z1123,Z1123⟩,⟨(R u111 Z2005 111),Z5692,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2807 53),Z6732,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4338 u91 91) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1331 90),(R Z5180 u124 124),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2188 u110 110),Z5788,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3002 57),(R Z6981 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4652,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 Z1561 32),(R (R Z5446 u91 91) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2365 46),Z5974,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3355,(R Z7264 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7643,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5001 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z5569 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6418,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1162,(R (R Z5094 u91 91) u109 109),Z1162,Z1162⟩,⟨Z2033,Z5719,Z2033,Z2033⟩,⟨Z2871,Z6777,Z2871,Z2871⟩⟩,⟨⟨Z515,Z4414,Z515,Z515⟩,⟨Z1367,Z5223,Z1367,Z1367⟩,⟨(R u111 Z2226 111),(R Z5814 u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R Z3077 u64 64),Z7062,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z711,(R Z4700 u124 124),Z711,Z711⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5471 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u46 Z2469 46),Z6066,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3424,(R Z7331 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R Z7681 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5019 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),Z5654,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z6494,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4082 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1191 32),Z5128,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2080 u120 120),Z5755,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2929 57),Z6829,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4530,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,(R Z5260 u109 109),Z1481,Z1481⟩,⟨Z2264,(R (R Z5836 u109 109) u124 124),Z2264,Z2264⟩,⟨(R Z3209 u110 110),Z7120,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4914 u79 79),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5492 u91 91),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z7390,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R Z7753 u64 64),(R u68 Z160 68)⟩,⟨Z1101,(R Z5037 u79 79),Z1101,Z1101⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨(R u53 Z2754 53),Z6602,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4185,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1250 57),Z5158,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2147 46),Z5772,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2946,Z6906,Z2946,Z2946⟩⟩,⟨⟨Z615,Z4587,Z615,Z615⟩,⟨(R u32 Z1515 32),Z5296,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2349 46),(R Z5859 u120 120),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3293,Z7190,Z3293,Z3293⟩⟩,⟨⟨Z877,(R (R Z4954 u79 79) u91 91),Z877,Z877⟩,⟨Z1743,Z5522,Z1743,Z1743⟩,⟨Z2610,Z6234,Z2610,Z2610⟩,⟨Z3579,Z7439,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R Z7538 u64 64),(R u1 Z16 1)⟩,⟨(R Z964 u91 91),(R (R Z4975 u79 79) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1814,(R Z5555 u120 120),Z1814,Z1814⟩,⟨Z2670,Z6330,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,Z5059,Z1128,Z1128⟩,⟨Z2010,Z5696,Z2010,Z2010⟩,⟨(R u53 Z2817 53),Z6738,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4358 u91 91) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1337 90),(R (R Z5187 u120 120) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2198,(R Z5794 u109 109),Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7008 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4678 u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1565,(R Z5452 u91 91),Z1565,Z1565⟩,⟨(R u111 Z2432 111),Z5990,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3375,(R Z7286 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7647,Z35⟩,⟨(R u68 Z1002 68),(R Z5005 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z5576,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6446 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,(R Z5101 u91 91),Z1172,Z1172⟩,⟨Z2044,(R Z5725 u109 109),Z2044,Z2044⟩,⟨Z2882,Z6783,Z2882,Z2882⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4478,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1413 32),(R Z5227 u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u111 Z2233 111),(R Z5821 u109 109),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7071,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z719,(R Z4714 u120 120),Z719,Z719⟩,⟨(R u32 Z1608 32),(R (R Z5477 u91 91) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2487 111),Z6094,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3430,Z7344,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,Z7695,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5024 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z5661,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6526,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4096 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1202 32),Z5132,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z6847 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4558 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,Z5275,Z1496,Z1496⟩,⟨Z2269,Z5841,Z2269,Z2269⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7144 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4920 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5497 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6170,Z2576,Z2576⟩,⟨Z3506,(R Z7422 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,Z7770,(R u68 Z164 68)⟩,⟨Z1105,(R Z5041 u79 79),Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z5679,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2758 53),(R Z6626 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4214,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5164,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2164,(R Z5776 u124 124),Z2164,Z2164⟩,⟨(R u57 Z2951 57),Z6917,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4600,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u90 Z1533 90),(R Z5310 u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u46 Z2353 46),(R Z5864 u120 120),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7200,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4958 u79 79) u91 91) u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1755,(R Z5528 u120 120),Z1755,Z1755⟩,⟨Z2634,Z6254,Z2634,Z2634⟩,⟨Z3589,Z7447,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7596 u64 64),(R u65 Z21 65)⟩,⟨Z970,(R Z4991 u79 79),Z970,Z970⟩,⟨Z1818,(R Z5560 u109 109),Z1818,Z1818⟩,⟨Z2677,Z6350,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,Z5066,Z1137,Z1137⟩,⟨(R u111 Z2014 111),(R (R Z5702 u120 120) u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2821 53),(R Z6747 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z464 u26 26),Z4374,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1346,(R Z5191 u124 124),Z1346,Z1346⟩,⟨(R Z2212 u47 47),Z5802,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),(R Z7030 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4683 u124 124),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1569,(R (R Z5456 u91 91) u109 109),Z1569,Z1569⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z6006,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨Z3386,Z7297,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,Z7654,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5010 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z5580,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2723 53),Z6462,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z291,Z3930,Z291,Z291⟩,⟨Z1178,Z5108,Z1178,Z1178⟩,⟨Z2054,(R (R Z5729 u109 109) u124 124),Z2054,Z2054⟩,⟨(R u57 Z2916 57),Z6788,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4492,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,(R Z5231 u120 120),Z1450,Z1450⟩,⟨Z2242,(R Z5826 u109 109),Z2242,Z2242⟩,⟨Z3158,Z7077,Z3158,Z3158⟩⟩,⟨⟨(R Z730 u47 47),(R Z4726 u124 124),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1614 32),(R (R Z5483 u91 91) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2497,Z6106,Z2497,Z2497⟩,⟨Z3465,(R Z7361 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3780,Z7703,(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R (R Z5029 u79 79) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z6542,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4122,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),Z5136,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2117 121),(R (R Z5764 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2938 121),(R Z6868 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4567,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5281 u120 120),Z1500,Z1500⟩,⟨Z2279,(R Z5849 u120 120),Z2279,Z2279⟩,⟨Z3244,(R Z7166 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4928 u79 79),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1703 65),(R Z5501 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6198,Z2599,Z2599⟩,⟨Z3534,Z7428,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R Z7786 u64 64),(R u68 Z168 68)⟩,⟨Z1114,(R Z5045 u79 79),Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R (R Z5684 u109 109) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2763 53),(R Z6650 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4242 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1320 90),(R (R Z5169 u109 109) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2177,(R Z5780 u124 124),Z2177,Z2177⟩,⟨(R u121 Z2978 121),Z6935,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4613,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1553,(R (R Z5423 u91 91) u109 109),Z1553,Z1553⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z5869 u120 120) u124 124),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3327,Z7229,Z3327,Z3327⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z4962 u79 79) u91 91) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1763,Z5532,Z1763,Z1763⟩,⟨Z2646,Z6274,Z2646,Z2646⟩,⟨Z3595,Z7456,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,Z7637,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4995 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z5564 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,(R Z6398 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z243 14),Z3876,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1155,(R Z5088 u91 91),Z1155,Z1155⟩,⟨(R u111 Z2023 111),(R Z5706 u124 124),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2845 117),Z6767,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,Z4394,Z493,Z493⟩,⟨Z1358,(R (R Z5214 u91 91) u109 109),Z1358,Z1358⟩,⟨(R u111 Z2221 111),Z5809,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3072,Z7053,Z3072,Z3072⟩⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨Z1573,(R Z5466 u91 91),Z1573,Z1573⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z6034,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨Z3417,Z7302,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5014 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R Z5584 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6486,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,(R Z3963 u124 124),Z304,Z304⟩,⟨Z1182,(R Z5112 u124 124),Z1182,Z1182⟩,⟨Z2067,(R (R Z5747 u120 120) u124 124),Z2067,Z2067⟩,⟨(R u57 Z2921 57),Z6819,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4503 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z5248,Z1473,Z1473⟩,⟨Z2248,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2248,Z2248⟩,⟨(R Z3205 u110 110),Z7109,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4907 u79 79),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1623 32),(R (R Z5487 u91 91) u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2506 u110 110),Z6126,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3491,(R Z7376 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R Z7732 u64 64),(R u4 Z155 4)⟩,⟨Z1088,(R (R (R Z5033 u79 79) u109 109) u124 124),Z1088,Z1088⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R Z6568 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4150,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5151,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2131 u109 109),Z5768,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2942 121),(R Z6900 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R Z4579 u124 124),Z599,Z599⟩,⟨(R u14 Z1508 14),(R (R Z5289 u109 109) u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2292 u124 124),(R Z5853 u120 120),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u111 Z3254 111),Z7182,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4933 u79 79) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R (R Z5505 u91 91) u120 120),Z1734,Z1734⟩,⟨Z2605,Z6214,Z2605,Z2605⟩,⟨Z3574,Z7434,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,Z7810,(R u68 Z172 68)⟩,⟨Z1118,(R Z5049 u79 79),Z1118,Z1118⟩,⟨Z1984,Z5688,Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6682,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1327 90),(R Z5174 u120 120),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2184 u110 110),(R Z5784 u120 120),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 (R u90 Z2982 90) 121),(R Z6958 u64 64),(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4634 u109 109) u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1557 32),(R Z5429 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5958,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3341,Z7255,Z3341,Z3341⟩⟩,⟨⟨Z926,(R Z4967 u79 79),Z926,Z926⟩,⟨Z1782,(R Z5543 u109 109),Z1782,Z1782⟩,⟨Z2658,Z6298,Z2658,Z2658⟩,⟨Z3615,(R Z7467 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29398 ok29398)
