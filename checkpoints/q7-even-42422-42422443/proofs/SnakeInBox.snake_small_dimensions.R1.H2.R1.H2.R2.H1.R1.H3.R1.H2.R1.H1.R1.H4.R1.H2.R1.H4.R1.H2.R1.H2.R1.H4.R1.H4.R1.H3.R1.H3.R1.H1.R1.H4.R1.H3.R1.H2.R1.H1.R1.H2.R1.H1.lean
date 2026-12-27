import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23555 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16644087928) (lf 90117) (lf 90117)) (node (lf 11745435815) (lf 1008923970718318644) (lf 11745435815) (lf 11745435815)) (node (lf 1062962225558880396) (lf 103364025614356) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13577312605488510992464)) (node (node (lf 1646745) (lf 918836587491065914) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1022398488803180558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441649815) (lf 8560118009296671146032) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164280)) (node (node (lf 1812127763) (lf 112160789856286) (lf 1812127763) (lf 1812127763)) (node (lf 135251876954262) (lf 124805576261668) (lf 135251876954262) (lf 135251876954262)) (lf 123709890961569) (lf 3211553)) (node (node (lf 2214846491) (lf 131956428636256) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 87970325725196) (lf 15369609413) (lf 15369609413)) (lf 9150634525732254580904) (lf 3359083))) (node (node (node (lf 1204363) (lf 1008893184392282117) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 9371981919621785370682) (lf 7046832169) (lf 7046832169)) (node (lf 130855776895118) (lf 10066837526) (lf 130855776895118) (lf 130855776895118)) (lf 2007267)) (node (node (lf 1155085) (lf 1026932874152804428) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 1022418280415428628) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711885015) (lf 103366441533496) (lf 16711885015) (lf 16711885015)) (lf 2072701)) (node (node (lf 83572884127876) (lf 136350985551916) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638710399003) (lf 1044959919931719728) (lf 34638710399003) (lf 34638710399003)) (lf 107598678076771388835266596) (lf 3375413)) (node (node (lf 4228112399) (lf 139654620758136) (lf 4228112399) (lf 4228112399)) (node (lf 8486430125394151096454) (lf 81373390077966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958059) (lf 3424633))) (node (node (node (lf 1105927) (lf 1026915281966759980) (lf 1105927) (lf 1105927)) (node (lf 3959775267) (lf 9150621001731984375886) (lf 3959775267) (lf 3959775267)) (node (lf 712787) (lf 101165807632416) (lf 712787) (lf 712787)) (lf 8121131109)) (node (node (lf 96217938927759) (lf 1008923973201428566) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686383) (lf 124804636737558) (lf 16174686383) (lf 16174686383)) (node (lf 15101305037) (lf 14764703806) (lf 15101305037) (lf 15101305037)) (lf 17114808566)) (node (node (lf 3825410071) (lf 112162668904506) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 16845865020) (lf 16980091067) (lf 16980091067)) (lf 131407143297191) (lf 3547567)) (node (node (lf 10625756950164884619280) (lf 8265105202209998159902) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638012103) (lf 91268994875406) (lf 15638012103) (lf 15638012103)) (lf 7315497005) (lf 95666437472263))) (node (node (node (lf 598041) (lf 1135002772535476270) (lf 598041) (lf 598041)) (node (lf 90673421184014633310388236) (lf 9372063007504822370404) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16443285653) (lf 846766894060372004) (lf 16443285653) (lf 16443285653)) (lf 8523800663)) (node (node (lf 2214731789) (lf 1117018060839911524) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 15234973722) (lf 33538930286613) (lf 33538930286613)) (lf 647199) (lf 3211535)) (node (node (lf 14563942553) (lf 123159127523406) (lf 14563942553) (lf 14563942553)) (node (lf 12349472928) (lf 1859664) (lf 12349472928) (lf 12349472928)) (lf 66528037642313) (lf 3211609)) (node (node (lf 55528894341157) (lf 8265105209906579554348) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688581) (lf 127552879132686) (lf 51132458688581) (lf 51132458688581)) (lf 7449927759) (lf 12483338298)))) (node (node (node (node (lf 155655) (lf 16912449543) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 1080989262411497524) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 120956211920916) (lf 1695823) (lf 1695823)) (lf 1085498367919587504)) (node (node (lf 1006739467) (lf 1026922978548154426) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994347) (lf 1022418280012775438) (lf 34637904994347) (lf 34637904994347)) (node (lf 1108004270019068102) (lf 11811668016) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136905641238745)) (node (node (lf 14161191059) (lf 125354929586206) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423310975000) (lf 15235055652) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 15101264032) (lf 3178789)) (node (node (lf 34636831121423) (lf 126459138850916) (lf 34636831121423) (lf 34636831121423)) (node (lf 56630687948871) (lf 792710505600253964) (lf 56630687948871) (lf 56630687948871)) (lf 892971) (lf 3285391))) (node (node (node (lf 1597587) (lf 1035914784640122910) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 8412679180088710447180) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 720660606935629850) (lf 62127843434573) (lf 62127843434573)) (lf 2023651)) (node (node (lf 112709673787531) (lf 1135019265209892940) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 124804502519828) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 127555697705016) (lf 16711950553) (lf 16711950553)) (lf 1711436585126035516)) (node (node (lf 10256777027746147745798) (lf 113261375242286) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399648923) (lf 1022425979412856888) (lf 103916399648923) (lf 103916399648923)) (lf 9003074085041039229124) (lf 3227961)) (node (node (lf 87421577519247) (lf 8412490003615593103390) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 82472901722126) (lf 1646665) (lf 1646665)) (lf 2056363) (lf 3219847))) (node (node (node (lf 581639) (lf 1135001673023848492) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 8855446079352376918102) (lf 11745452195) (lf 11745452195)) (node (lf 14430134467) (lf 10738073632) (lf 14430134467) (lf 14430134467)) (lf 7852564533)) (node (node (lf 113810124955787) (lf 1080981567239487574) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 15234940950) (lf 16174686381) (lf 16174686381)) (node (lf 138553499295948) (lf 13153992772) (lf 138553499295948) (lf 138553499295948)) (lf 3383707)) (node (node (lf 5972893717) (lf 136351925076026) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705583) (lf 2056254) (lf 69823216705583) (lf 69823216705583)) (lf 9076843046387410583718) (lf 3162439)) (node (node (lf 123705863954577) (lf 9371954882630858309662) (lf 123705863954577) (lf 123705863954577)) (node (lf 1044953874296258756) (lf 828740402130911246) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16175177901) (lf 10603446277))) (node (node (node (lf 1187975) (lf 113258623778868) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 9372063008604333998182) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070428668052) (lf 107763145932836) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16712130775)) (node (node (lf 5436088337) (lf 1144039658604183652) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 124805307826208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8523472927) (lf 3178773)) (node (node (lf 102815008776339) (lf 136353267253326) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 15235481688) (lf 13624713411) (lf 13624713411)) (lf 136904835916005) (lf 3318163)) (node (node (lf 125905692565667) (lf 9298185928430976794668) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 82473304375316) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343) (lf 14362386518)))) (node (node (node (node (lf 548875) (lf 17046757502) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 1117019159478976564) (lf 2751782949) (lf 2751782949)) (node (lf 5436465167) (lf 84672461881366) (lf 5436465167) (lf 5436465167)) (lf 132506990739632)) (node (node (lf 10403029131) (lf 1080966174076698682) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 1044959917650018318) (lf 34637770711055) (lf 34637770711055)) (node (lf 1108004270018969750) (lf 8560181059691454447664) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1121531563521933496)) (node (node (lf 12013756563) (lf 138549069316126) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 1022425978204897318) (lf 1515689) (lf 1515689)) (lf 1876195) (lf 3309863)) (node (node (lf 34636696870935) (lf 131956831289446) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217821735768226848774) (lf 9395748876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1958125) (lf 3457393))) (node (node (node (lf 106501) (lf 1144001175697211422) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 9150611993433217990732) (lf 15637749925) (lf 15637749925)) (node (lf 62127843418185) (lf 103364428267546) (lf 62127843418185) (lf 62127843418185)) (lf 2056403)) (node (node (lf 918828891648401540) (lf 1008919575154917454) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672361) (lf 15234924564) (lf 62125695672361) (lf 62125695672361)) (node (lf 9150593986187843141784) (lf 107764756545596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1139548161054703804)) (node (node (lf 14429659287) (lf 12482723892) (lf 14429659287) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 1044959920468590648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9003074083391570215076) (lf 3359035)) (node (node (lf 87971601793166) (lf 8486340030305348829214) (lf 87971601793166) (lf 87971601793166)) (node (lf 7047028807) (lf 6493974567954688507918) (lf 7047028807) (lf 7047028807)) (lf 7584194661) (lf 3441021))) (node (node (node (lf 1630343) (lf 918829990421299246) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 8486529217773582450784) (lf 12550758539) (lf 12550758539)) (node (lf 14564352149) (lf 91270471270436) (lf 14564352149) (lf 14564352149)) (lf 16980549861)) (node (node (lf 7600770206283894702214) (lf 1026943869269082208) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 1022408385213284378) (lf 1466419) (lf 1466419)) (node (lf 794655) (lf 13288210502) (lf 794655) (lf 794655)) (lf 3260681)) (node (node (lf 10268893333) (lf 117661435084876) (lf 10268893333) (lf 10268893333)) (node (lf 1432213954964602910) (lf 1022435875957178438) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 66527500755045) (lf 3342663)) (node (node (lf 1008894837821472912) (lf 9150666011339979096094) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 647243) (lf 103363622961166) (lf 647243) (lf 647243)) (lf 16980484301) (lf 11543830572))) (node (node (node (lf 1187973) (lf 125351036878855) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 1022407284762116108) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106587207) (lf 6789194543922755797030) (lf 48934106587207) (lf 48934106587207)) (lf 2089207)) (node (node (lf 11879456911) (lf 1117019160351539302) (lf 11879456911) (lf 11879456911)) (node (lf 16577405079) (lf 16845635616) (lf 16577405079) (lf 16577405079)) (lf 6510321697) (lf 3293461)) (node (node (lf 102265185853586) (lf 125358687682646) (lf 102265185853586) (lf 102265185853586)) (node (lf 1613893) (lf 16846127196) (lf 1613893) (lf 1613893)) (lf 136905372803301) (lf 3457381)) (node (node (lf 1026913085091496068) (lf 9372080991117006307372) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713566560397) (lf 8560027921910960783380) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439) (lf 15033475168)))) (node (node (node (node (lf 1335429) (lf 927828393583034398) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 8486430117691059191866) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 90170020102166) (lf 131405532684431) (lf 131405532684431)) (lf 974899)) (node (node (lf 11476787339) (lf 927853682350473292) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 1022401787740766228) (lf 97318524477583) (lf 97318524477583)) (node (lf 103972048137830297584074776) (lf 118759067680816) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1121530463204868280)) (node (node (lf 1243006692703223812) (lf 117659287601196) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622825) (lf 1044959919260631078) (lf 16711622825) (lf 16711622825)) (lf 1876069) (lf 3457325)) (node (node (lf 4228112411) (lf 136355548954736) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 9395896332) (lf 127007486173379) (lf 127007486173379)) (lf 1941675) (lf 3473779))) (node (node (node (lf 1155205) (lf 837764097616855084) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 9372026965513663807564) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 127553684439066) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1728691)) (node (node (lf 81605370651179753903570950) (lf 1026933973798649934) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702701) (lf 1022407285433204758) (lf 11879702701) (lf 11879702701)) (node (lf 6510321741) (lf 120958896275516) (lf 6510321741) (lf 6510321741)) (lf 8523800639)) (node (node (lf 7895918115861830975622) (lf 16107044916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 124807186874428) (lf 68723570860085) (lf 68723570860085)) (lf 108203214782563847118798886) (lf 3522875)) (node (node (lf 1297054836638023696) (lf 8265069173412979130398) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7047094345) (lf 8560027918612425900046) (lf 7047094345) (lf 7047094345)) (lf 8389501029) (lf 3383707))) (node (node (node (lf 204817) (lf 1026916381478387758) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 9372026976508780085344) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443449541) (lf 96768029491236) (lf 16443449541) (lf 16443449541)) (lf 8523817079)) (node (node (lf 1140973581) (lf 1035953267547095140) (lf 1140973581) (lf 1140973581)) (node (lf 1466515) (lf 1022425977399590938) (lf 1466515) (lf 1466515)) (node (lf 712783) (lf 14764703824) (lf 712783) (lf 712783)) (lf 3244301)) (node (node (lf 10805780629) (lf 136353133035596) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 124809065988176) (lf 12416589985) (lf 12416589985)) (lf 66527500754985) (lf 3244369)) (node (node (lf 12013838499) (lf 9371783753541599313964) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 108861181181966) (lf 13893198019) (lf 13893198019)) (lf 7584211047) (lf 1089588))) (node (node (node (lf 1253521) (lf 136348368306228) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 1022435872064864268) (lf 130304812884109) (lf 130304812884109)) (node (lf 48934106488855) (lf 101166210285606) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 792721505079378060) (lf 94568603549726) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135252279705766) (lf 1022420480512458788) (lf 135252279705766) (lf 135252279705766)) (lf 53332555800657) (lf 3277079)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 81373255860236) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 136905372803241) (lf 3424615)) (node (node (lf 56628003282983) (lf 1026922976333217844) (lf 56628003282983) (lf 56628003282983)) (node (lf 130305886822541) (lf 8117396136133673811988) (lf 130305886822541) (lf 130305886822541)) (lf 17114718383) (lf 15301927012))))) (node (node (node (node (node (lf 155653) (lf 16643981319) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 1144031961552699444) (lf 15503532199) (lf 15503532199)) (node (lf 1062970472097464460) (lf 9932619796) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13577312605488510992432)) (node (node (lf 1646761) (lf 927843786745823290) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1022399588314824718) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804250415255) (lf 101166881374256) (lf 135804250415255) (lf 135804250415255)) (lf 13872496543863466033208)) (node (node (lf 10134659219) (lf 113260301500446) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1022435873675477028) (lf 1515577) (lf 1515577)) (lf 15101296856) (lf 3244321)) (node (node (lf 18144022421519) (lf 136354475212896) (lf 18144022421519) (lf 18144022421519)) (node (lf 8412634141899923931268) (lf 738667308863750156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9150666052579047833768) (lf 3391851))) (node (node (node (lf 1335435) (lf 1008893186875850782) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 9372080998813587701818) (lf 7046897705) (lf 7046897705)) (node (lf 130855776862350) (lf 10066984982) (lf 130855776862350) (lf 130855776862350)) (lf 2007251)) (node (node (lf 9887652990688889487364) (lf 1035940073407561804) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071953480082866318) (lf 1022420479438716948) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564384921) (lf 12348538936) (lf 14564384921) (lf 14564384921)) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051498) (lf 15235153968) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 130307766132933) (lf 3424565)) (node (node (lf 88521357615255) (lf 139654889193596) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486466154191170060422) (lf 5682272792713718054926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859787) (lf 3449251))) (node (node (node (lf 122887) (lf 1035922481221517356) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 9298276019115222040654) (lf 11745468587) (lf 11745468587)) (node (lf 1761491) (lf 103364830920736) (lf 1761491) (lf 1761491)) (lf 8121131061)) (node (node (lf 113810124972175) (lf 1008923973335646294) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 1022435872735952918) (lf 11879686313) (lf 11879686313)) (node (lf 16980386013) (lf 15570108478) (lf 16980386013) (lf 16980386013)) (lf 17114808558)) (node (node (lf 5972893719) (lf 117660227125306) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 124809065988158) (lf 16980091053) (lf 16980091053)) (lf 135805189808295) (lf 3195205)) (node (node (lf 1297089471455625232) (lf 9371909846634584522782) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 792711605111881742) (lf 14564270277) (lf 14564270277)) (lf 16175177957) (lf 125353386082309))) (node (node (node (lf 598057) (lf 1144009971790233646) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651596) (lf 9372081021903331885156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098999269854691524) (lf 103365099356196) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 7986798679)) (node (node (lf 3288473613) (lf 1117018059967332359) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 16845586458) (lf 31339638464533) (lf 31339638464533)) (lf 1040415) (lf 3244303)) (node (node (lf 14564139161) (lf 125358150811726) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 2056272) (lf 103366442483872) (lf 103366442483872)) (lf 66528037642281) (lf 3227993)) (node (node (lf 88253503491431971867082756) (lf 8412679162496524402732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 5903633724897170210836) (lf 42336231399437) (lf 42336231399437)) (lf 8523735119) (lf 12483354682)))) (node (node (node (node (lf 548871) (lf 16912539772) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 1117018059967332404) (lf 15503581351) (lf 15503581351)) (node (lf 44535523139655) (lf 127553281785876) (lf 44535523139655) (lf 44535523139655)) (lf 1085498367919587504)) (node (node (lf 1812045835) (lf 1026922978682372154) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 1022425976594284558) (lf 34637904994343) (lf 34637904994343)) (node (lf 972895731106496662) (lf 882802289357127728) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905641107641)) (node (node (lf 10403111059) (lf 126454441230366) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 16845668388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 123709823844512) (lf 3260709)) (node (node (lf 2214846479) (lf 131956697071716) (lf 2214846479) (lf 2214846479)) (node (lf 98530627489893313900199942) (lf 8560081960708442816524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909355) (lf 3375473))) (node (node (node (lf 1597603) (lf 1080950780913909790) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 8855401037858544992332) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192783) (lf 87971265249306) (lf 62128917192783) (lf 62128917192783)) (lf 2023635)) (node (node (lf 774698310208405636) (lf 1144026464464650316) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 1022435872601735188) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272217) (lf 882808885621538876) (lf 15101272217) (lf 15101272217)) (lf 14020088509751603462204)) (node (node (lf 10256777031044749778950) (lf 117659421818926) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1126003273486450858) (lf 124806918438968) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 9003074085041039229092) (lf 3277113)) (node (node (lf 720663361889681550) (lf 9297933719155262193694) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4899528773) (lf 5903651735997144842254) (lf 4899528773) (lf 4899528773)) (lf 1663147) (lf 3375485))) (node (node (node (lf 1171591) (lf 1144008872278605868) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 9371954913417183887446) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 118757993938976) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 113811198697611) (lf 1117010364258517078) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686377) (lf 16845553686) (lf 16174686377) (lf 16174686377)) (node (lf 794711) (lf 120959433146436) (lf 794711) (lf 794711)) (lf 3178761)) (node (node (lf 3825475609) (lf 138550948364346) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705567) (lf 15235317828) (lf 69823216705567) (lf 69823216705567)) (lf 9076870067985174806694) (lf 3211591)) (node (node (lf 15100813471) (lf 8486529181489698734110) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 8560117990604973473806) (lf 1663051) (lf 1663051)) (lf 16980484325) (lf 10603446279))) (node (node (node (lf 1253511) (lf 113258757996596) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 9372081023002843512934) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269451923604) (lf 11006509092) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2040055)) (node (node (lf 5436219409) (lf 1144039658738401380) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 1022435873407041568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1843297) (lf 3195157)) (node (node (lf 102815008776331) (lf 138552290541646) (lf 102815008776331) (lf 102815008776331)) (node (lf 13624729795) (lf 16846094424) (lf 13624729795) (lf 13624729795)) (lf 128108608659625) (lf 3375461)) (node (node (lf 125905692598437) (lf 9371972904725949218860) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132727140365) (lf 6789122476433113088020) (lf 51132727140365) (lf 51132727140365)) (lf 17114734831) (lf 14362001415)))) (node (node (node (node (lf 548883) (lf 774706006252159006) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 1144040757645852724) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 6789122477532624715798) (lf 5302214727) (lf 5302214727)) (lf 974965)) (node (node (lf 11476770955) (lf 1116994971095728186) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 15234875406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108003719927611542) (lf 108863462883376) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1121531563521802424)) (node (node (lf 14161240211) (lf 139648580960286) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 124805710479398) (lf 1515673) (lf 1515673)) (lf 1892579) (lf 3375405)) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (node (lf 118211393167559) (lf 882782498147827724) (lf 118211393167559) (lf 118211393167559)) (lf 1941731) (lf 3482023))) (node (node (node (lf 172037) (lf 1144001175831429150) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 9371972922318135263308) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192781) (lf 10335272986) (lf 62128917192781) (lf 62128917192781)) (lf 2056371)) (node (node (lf 1171471) (lf 1008919575289135182) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 16845537300) (lf 62125695672337) (lf 62125695672337)) (node (lf 761883) (lf 108864268189756) (lf 761883) (lf 761883)) (lf 1139548161054572732)) (node (node (lf 10671546515) (lf 14362001460) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 15235219512) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892455) (lf 3391803)) (node (node (lf 87971601760398) (lf 9297996769550045495326) (lf 87971601760398) (lf 87971601760398)) (node (lf 5436416069) (lf 720654009865863182) (lf 5436416069) (lf 5436416069)) (lf 8389533805) (lf 3473789))) (node (node (node (lf 204807) (lf 927837189676056622) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 8855464099248444571744) (lf 1417261) (lf 1417261)) (node (lf 14832836805) (lf 6789194542823244169252) (lf 14832836805) (lf 14832836805)) (lf 2072821)) (node (node (lf 7600842263877932630150) (lf 1026943869403299936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 1022413882771505178) (lf 3959857203) (lf 3959857203)) (node (lf 8523620439) (lf 120959567364166) (lf 8523620439) (lf 8523620439)) (lf 3293449)) (node (node (lf 10805780631) (lf 123158993305676) (lf 10805780631) (lf 10805780631)) (node (lf 12685090993) (lf 1022438074980466758) (lf 12685090993) (lf 12685090993)) (lf 57731273498665) (lf 3457357)) (node (node (lf 2617548835) (lf 9372026940224896368670) (lf 2617548835) (lf 2617548835)) (node (lf 13893214411) (lf 1044913185855356942) (lf 13893214411) (lf 13893214411)) (lf 16980484269) (lf 11678031918))) (node (node (node (lf 1253509) (lf 125353386082356) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 1022418279878557708) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973401671) (lf 8560081975002093977638) (lf 5973401671) (lf 5973401671)) (lf 16577781975)) (node (node (lf 10805715085) (lf 1117019159478976519) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 1022408385884373028) (lf 12013854871) (lf 12013854871)) (lf 6510288977) (lf 3162391)) (node (node (lf 102265185853578) (lf 126458199326806) (lf 102265185853578) (lf 102265185853578)) (node (lf 55530505183301) (lf 15571116136) (lf 55530505183301) (lf 55530505183301)) (lf 132506789388489) (lf 3539301)) (node (node (lf 1026915284114751620) (lf 9371864819434403758126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 90169885884436) (lf 121509793849485) (lf 121509793849485)) (lf 16040911055) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 927828393717252126) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 8265105217603160948794) (lf 3825541157) (lf 3825541157)) (node (lf 130855776895174) (lf 96767089967126) (lf 130855776895174) (lf 130855776895174)) (lf 13651122103079349665842)) (node (node (lf 13624270987) (lf 963882479369502796) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 1022405086275698708) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691900407449987383320) (lf 120958090969136) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2072827)) (node (node (lf 10182836929063844724740) (lf 123156845821996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 1022418282294476848) (lf 16711622809) (lf 16711622809)) (lf 57731139018789) (lf 3522861)) (node (node (lf 34636696838159) (lf 138554572243056) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023044291) (lf 120955675049996) (lf 127008023044291) (lf 127008023044291)) (lf 1958115) (lf 3252619))) (node (node (node (lf 1220741) (lf 918828890909671468) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 8265105228598277226574) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461298454544) (lf 90170691190816) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9224480056518695862450)) (node (node (lf 81605370723237347941498886) (lf 1117005966212005966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 1022418280549646358) (lf 132503030849709) (lf 132503030849709)) (node (lf 8389402717) (lf 127555966140476) (lf 8389402717) (lf 8389402717)) (lf 1720444884563640382)) (node (node (lf 1253401) (lf 16643981364) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 1022435875286089788) (lf 68723570860077) (lf 68723570860077)) (lf 108203214782563297027211302) (lf 3162431)) (node (node (lf 10625756950164884619280) (lf 8486430102297896402974) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047159881) (lf 90169483231246) (lf 7047159881) (lf 7047159881)) (lf 7315693613) (lf 3408255))) (node (node (node (lf 335889) (lf 1035923580733145134) (lf 335889) (lf 335889)) (node (lf 59926672416781) (lf 9150621013826612281444) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564237461) (lf 828752495550857252) (lf 14564237461) (lf 14564237461)) (lf 8121147495)) (node (node (lf 2214731791) (lf 1035953267681312868) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 124804905173018) (lf 12550824099) (lf 12550824099)) (node (lf 1040471) (lf 15570108496) (lf 1040471) (lf 1040471)) (lf 3260685)) (node (node (lf 12416393365) (lf 138552156323916) (lf 12416393365) (lf 12416393365)) (node (lf 12617973936) (lf 124809334456400) (lf 12617973936) (lf 12617973936)) (lf 66528037642341) (lf 3260753)) (node (node (lf 8338730055520019054755) (lf 7600977387255553949740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893197963) (lf 9530114062) (lf 13893197963) (lf 13893197963)) (lf 8523751535) (lf 425991))) (node (node (node (lf 1384593) (lf 136347495333895) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 1044959917515800588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839052823) (lf 103365233573926) (lf 5839052823) (lf 5839052823)) (lf 66528306077785)) (node (node (lf 1204243) (lf 95668115193886) (lf 1204243) (lf 1204243)) (node (lf 135252279705750) (lf 124805576114212) (lf 135252279705750) (lf 135252279705750)) (lf 53332555800609) (lf 3293463)) (node (node (lf 18144022454295) (lf 139652339056726) (lf 18144022454295) (lf 18144022454295)) (node (lf 13758931139) (lf 82472767504396) (lf 13758931139) (lf 13758931139)) (lf 9150666052579048063176) (lf 3457383)) (node (node (lf 10846892702916925472774) (lf 1144016568389681204) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306960629901) (lf 101165002326036) (lf 130306960629901) (lf 130306960629901)) (lf 16040714415) (lf 15436144742))))) (node (node (node (node (node (lf 548869) (lf 16644104312) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 1144037459110920244) (lf 11745419427) (lf 11745419427)) (node (lf 8707854107422429315212) (lf 107762072190996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510795824)) (node (node (lf 7379454317793767374980) (lf 963872583764852794) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1022401787338113038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211661586583) (lf 8560136023695180660784) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456473)) (node (node (lf 10403094675) (lf 117658348077086) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 1022438072698765348) (lf 66524279119913) (lf 66524279119913)) (lf 123709823844512) (lf 3277089)) (node (node (lf 34636831121431) (lf 138553498501216) (lf 34636831121431) (lf 34636831121431)) (node (lf 1630279) (lf 90169349013516) (lf 1630279) (lf 1630279)) (lf 9150666052578913616040) (lf 3457387))) (node (node (node (lf 1597579) (lf 1008893184392282119) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 8412643151291691417676) (lf 11342766245) (lf 11342766245)) (node (lf 1071970524325265550) (lf 120956346138646) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2007219)) (node (node (lf 9887797105876965343236) (lf 1080976069681348684) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071953480082833550) (lf 1130511268542185492) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 136903762043033) (lf 1044936275599687736) (lf 136903762043033) (lf 136903762043033)) (lf 1711436585663037500)) (node (node (lf 10256524826167014998022) (lf 139649520484396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11584825526706189451290) (lf 16845766704) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 128108474179749) (lf 3473717)) (node (node (lf 88521357615247) (lf 774706000816341022) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466157489772093574) (lf 5903633721598635327502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1859755) (lf 3473785))) (node (node (node (lf 188423) (lf 1080958477495304236) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 9372062995410194464846) (lf 11611234467) (lf 11611234467)) (node (lf 1728707) (lf 10737926176) (lf 1728707) (lf 1728707)) (lf 8389566565)) (node (node (lf 113811198713999) (lf 1026938371710943318) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030833321) (lf 1022438071759241238) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103322218701) (lf 8560181070686570725444) (lf 139103322218701) (lf 139103322218701)) (lf 140204511772910)) (node (node (lf 2214797333) (lf 123157785346106) (lf 2214797333) (lf 2214797333)) (node (lf 138551150198956) (lf 127558583386174) (lf 138551150198956) (lf 138551150198956)) (lf 9076870068535266394310) (lf 3227973)) (node (node (lf 10805829785) (lf 8486511167091189219358) (lf 10805829785) (lf 10805829785)) (node (lf 15638012101) (lf 8560081961807954444302) (lf 15638012101) (lf 15638012101)) (lf 16980517101) (lf 126452897726469))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337268) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 9372026979807314968678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679371776148) (lf 1044925280483262500) (lf 990910679371776148) (lf 990910679371776148)) (lf 17114800375)) (node (node (lf 5435957261) (lf 1135032459349426276) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 1022420480244023328) (lf 33538661720085) (lf 33538661720085)) (lf 8523538511) (lf 3260687)) (node (node (lf 1269787) (lf 126457662455886) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1022438076188426328) (lf 4765294659) (lf 4765294659)) (lf 108807751456828358694338600) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 9371909854331165917228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458688525) (lf 6789077440436839301140) (lf 51132458688525) (lf 51132458688525)) (lf 8523735087) (lf 13825064965)))) (node (node (node (node (lf 155659) (lf 17046741118) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 1135032458745249844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 5903651740395191353366) (lf 5436465223) (lf 5436465223)) (lf 132507124990128)) (node (node (lf 1812062219) (lf 1035930177802911802) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 124804099866638) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108004270019068054) (lf 8560172052492199690288) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 136904835801273)) (node (node (lf 12013723795) (lf 131951999451166) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262794264) (lf 1022413883576811558) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 827491) (lf 3309861)) (node (node (lf 4228128799) (lf 136354743648356) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 96766418878476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811051) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 1116979577932939294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 8486529206778466173004) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434513) (lf 96767358402586) (lf 62127843434513) (lf 62127843434513)) (lf 2023603)) (node (node (lf 918813498284261508) (lf 963883578881130574) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688745) (lf 1022438071625023508) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711885001) (lf 1044938474622795836) (lf 16711885001) (lf 16711885001)) (lf 139104127525053)) (node (node (lf 10256777031044682629126) (lf 123156980039726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126003273486450842) (lf 1022435875017654328) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8707908163813707907236) (lf 3309881)) (node (node (lf 720663361889681550) (lf 837756396002246686) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5436416071) (lf 693632412101591054) (lf 5436416071) (lf 5436416071)) (lf 9224444023323630321834) (lf 3391869))) (node (node (node (lf 1237127) (lf 95666437521454) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 9371972927815693402198) (lf 11745452171) (lf 11745452171)) (node (lf 14832836819) (lf 120957017227296) (lf 14832836819) (lf 14832836819)) (lf 16712114405)) (node (node (lf 113811198828687) (lf 1144031962022789206) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 1022405086678351898) (lf 16174686353) (lf 16174686353)) (node (lf 794703) (lf 127556503011396) (lf 794703) (lf 794703)) (lf 3211529)) (node (node (lf 5972959257) (lf 139650460008506) (lf 5972959257) (lf 5972959257)) (node (lf 69823216607263) (lf 16845930564) (lf 69823216607263) (lf 69823216607263)) (lf 1908841) (lf 3227975)) (node (node (lf 15100813465) (lf 9150611968144450551838) (lf 15100813465) (lf 15100813465)) (node (lf 5302231115) (lf 101164599672846) (lf 5302231115) (lf 5302231115)) (lf 15906676941) (lf 10604306462))) (node (node (node (lf 1384583) (lf 117656670355508) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 9372063014101892137072) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269854576788) (lf 120957285662756) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 17114783975)) (node (node (lf 9731956877) (lf 1080990363332509798) (lf 9731956877) (lf 9731956877)) (node (lf 12416606359) (lf 1044959918857977888) (lf 12416606359) (lf 12416606359)) (lf 6510321753) (lf 3227925)) (node (node (lf 837756402512576650) (lf 139651802185806) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161600707) (lf 1044959922884509788) (lf 14161600707) (lf 14161600707)) (lf 136905372803303) (lf 3391845)) (node (node (lf 774711505958748292) (lf 9150620983040286703660) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 51132458639373) (lf 87970862596116) (lf 51132458639373) (lf 51132458639373)) (lf 16175194319) (lf 14362402902)))) (node (node (node (node (lf 1138821) (lf 86870344499230) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1117024657037197364) (lf 3825541159) (lf 3825541159)) (node (lf 5302181903) (lf 720658407912374294) (lf 5302181903) (lf 5302181903)) (lf 958515)) (node (node (lf 13624254603) (lf 1135009369605242938) (lf 13624254603) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 16845488142) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1777753) (lf 1044931877553176624) (lf 1777753) (lf 1777753)) (lf 9187586568371679461560)) (node (node (lf 7748434236364146507923) (lf 11543150636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 1022435873809694758) (lf 2039993) (lf 2039993)) (lf 1859779) (lf 3391789)) (node (node (lf 34636696870927) (lf 138553901154406) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023060679) (lf 8560172032700990390284) (lf 127008023060679) (lf 127008023060679)) (lf 2056429) (lf 3359091))) (node (node (node (lf 303109) (lf 783720902088310828) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 8855473095452583051340) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192777) (lf 10335420442) (lf 62128917192777) (lf 62128917192777)) (lf 1859795)) (node (node (lf 43433863667727) (lf 1026933971449659397) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 1022401787874983958) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241804315) (lf 12617121852) (lf 6241804315) (lf 6241804315)) (lf 1139548160517701820)) (node (node (lf 14429642899) (lf 15033172020) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 16845832248) (lf 1548349) (lf 1548349)) (lf 57731273252903) (lf 3440955)) (node (node (lf 87421510402190) (lf 7600977379558972555294) (lf 87421510402190) (lf 87421510402190)) (node (lf 7047028805) (lf 720654011073822734) (lf 7047028805) (lf 7047028805)) (lf 7584194637) (lf 3539325))) (node (node (node (lf 335879) (lf 963865986695086126) (lf 335879) (lf 335879)) (node (lf 33538393350181) (lf 8855473106447699329120) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443482329) (lf 792723698531827748) (lf 16443482329) (lf 16443482329)) (lf 2007269)) (node (node (lf 7600842271574581174406) (lf 1080987064797626464) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1532083) (lf 1022418280818081818) (lf 1532083) (lf 1532083)) (node (lf 8523620431) (lf 127556637229126) (lf 8523620431) (lf 8523620431)) (lf 3326217)) (node (node (lf 12416393367) (lf 125358016593996) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 1044959921408114758) (lf 12685090977) (lf 12685090977)) (lf 66528037642343) (lf 3178833)) (node (node (lf 11208532131) (lf 1026915279751774252) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 9529966606) (lf 13758980291) (lf 13758980291)) (lf 15906480301) (lf 11678048302))) (node (node (node (lf 1384581) (lf 126452897726516) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1022425976460066828) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973401623) (lf 96768163708966) (lf 5973401623) (lf 5973401623)) (lf 2023655)) (node (node (lf 11879456909) (lf 1144046255673950320) (lf 11879456909) (lf 11879456909)) (node (lf 16577257623) (lf 1022413883442593828) (lf 16577257623) (lf 16577257623)) (lf 6510288929) (lf 3211543)) (node (node (lf 102264984453258) (lf 131955757547606) (lf 102264984453258) (lf 102264984453258)) (node (lf 11953832472922519257092) (lf 16846225512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132506789388457) (lf 3359079)) (node (node (lf 1026915284316102788) (lf 8855364992568851546158) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 130306960629957) (lf 96766955749396) (lf 130306960629957) (lf 130306960629957)) (lf 16040911023) (lf 15033491552)))) (node (node (node (node (lf 1138823) (lf 963857190602063902) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 8486466146488078221370) (lf 7046766629) (lf 7046766629)) (node (lf 113813011087502) (lf 101165136543766) (lf 113813011087502) (lf 113813011087502)) (lf 2023669)) (node (node (lf 11476885643) (lf 1008918475643289676) (lf 11476885643) (lf 11476885643)) (node (lf 792729753094504590) (lf 1022407285298987028) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15101272279) (lf 127555160834096) (lf 15101272279) (lf 15101272279)) (lf 2089211)) (node (node (lf 1243022086067363844) (lf 126455380754476) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1531963) (lf 1022425978875985968) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280644) (lf 3457327)) (node (node (lf 2080563215) (lf 139654083887216) (lf 2080563215) (lf 2080563215)) (node (lf 127008023109831) (lf 127552744914956) (lf 127008023109831) (lf 127008023109831)) (lf 2056431) (lf 3375481))) (node (node (node (lf 1351813) (lf 927836090164428844) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 9371909873022863589454) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461164236816) (lf 792721500716531744) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2007157)) (node (node (lf 81605370723245044522893318) (lf 1144027563976278094) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702697) (lf 1022420479572934678) (lf 11879702697) (lf 11879702697)) (node (lf 8389369933) (lf 655422) (lf 8389369933) (lf 8389369933)) (lf 140204511772910)) (node (node (lf 1677910037) (lf 16912449588) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1044959920737026108) (lf 68723570810925) (lf 68723570810925)) (lf 131407277777063) (lf 3309887)) (node (node (lf 1297089471455674392) (lf 9150512888952648220702) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13490512069) (lf 7305658328797149446158) (lf 13490512069) (lf 13490512069)) (lf 8389501005) (lf 3441023))) (node (node (node (lf 598033) (lf 1080959577006932014) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 9371981942711529554020) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449493) (lf 8560118002699601379364) (lf 16443449493) (lf 16443449493)) (lf 8121147479)) (node (node (lf 3288473615) (lf 1080989263820882020) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1022435873004388378) (lf 12550824083) (lf 12550824083)) (node (lf 712735) (lf 120960775323736) (lf 712735) (lf 712735)) (lf 3326221)) (node (node (lf 14563877013) (lf 139651667968076) (lf 14563877013) (lf 14563877013)) (node (lf 12617973920) (lf 127558583386192) (lf 12617973920) (lf 12617973920)) (lf 62129454227529) (lf 3342673)) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 118756785979406) (lf 1679437) (lf 1679437)) (lf 7584210991) (lf 1105972))) (node (node (node (lf 1646737) (lf 138547391594548) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 15234859020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311441748119) (lf 11140579366) (lf 119311441748119) (lf 119311441748119)) (lf 66527500640313)) (node (node (lf 1543675923) (lf 10603626526) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 1022424878559035428) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 53332555735073) (lf 3326231)) (node (node (lf 18144022454287) (lf 125359358771296) (lf 18144022454287) (lf 18144022454287)) (node (lf 125907840311491) (lf 6493974566855176880140) (lf 125907840311491) (lf 125907840311491)) (lf 9150666052579048063144) (lf 3211625)) (node (node (lf 10847144904496058220550) (lf 1144026463994478644) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062970472097464516) (lf 846758097967349780) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1974385) (lf 16107217008))))) (node (node (node (node (node (lf 90119) (lf 16912523388) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 1035953265466703924) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062970472097415308) (lf 9932767252) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507124990184)) (node (node (lf 1138699) (lf 1008908580038639674) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1022407284896333838) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 103365904662576) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 12013707411) (lf 123155906297886) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 1044959919126413348) (lf 66524279119897) (lf 66524279119897)) (lf 15101296800) (lf 3326241)) (node (node (lf 2214846487) (lf 139653010145376) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 7231916387398939181068) (lf 56630151028807) (lf 56630151028807)) (lf 909421) (lf 3539307))) (node (node (node (lf 1335443) (lf 1026907585385365534) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 9150512914241415659596) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 127553416003606) (lf 53331750412365) (lf 53331750412365)) (lf 2056439)) (node (node (lf 81000834017446539126980612) (lf 1117004866700378188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 1022425976996937748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101272265) (lf 120958627840056) (lf 15101272265) (lf 15101272265)) (lf 1711436585662906428)) (node (node (lf 84023517438318590189256710) (lf 102266258800686) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 1022420481854636088) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 130307497435301) (lf 3211577)) (node (node (lf 88521357582479) (lf 6862963501421172195358) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486466157489704943750) (lf 675618013592076302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056395) (lf 3187075))) (node (node (node (lf 319495) (lf 1116987274514333740) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 8412724221582542372950) (lf 12550774955) (lf 12550774955)) (node (lf 1728659) (lf 107762877497376) (lf 1728659) (lf 1728659)) (lf 8389566517)) (node (node (lf 96217938911371) (lf 1035945570965700694) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 1044959918186889238) (lf 11879686289) (lf 11879686289)) (node (lf 16980353229) (lf 1044942872669454404) (lf 16980353229) (lf 16980353229)) (lf 3416479)) (node (node (lf 3825410069) (lf 131953878499386) (lf 3825410069) (lf 3825410069)) (node (lf 34638576082975) (lf 1859646) (lf 34638576082975) (lf 34638576082975)) (lf 9076870068535266394278) (lf 3342661)) (node (node (lf 10805829777) (lf 9298167906335885885470) (lf 10805829777) (lf 10805829777)) (node (lf 15638143177) (lf 96766553096206) (lf 15638143177) (lf 15638143177)) (lf 16175177933) (lf 138547391594503))) (node (node (node (lf 1106053) (lf 112159112134708) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 9298276032309361573990) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269854691476) (lf 11006361636) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16712130791)) (node (node (lf 3288604689) (lf 1135032459483644004) (lf 3288604689) (lf 3288604689)) (node (lf 64325524299797) (lf 1022425977802244128) (lf 64325524299797) (lf 64325524299797)) (lf 8523538463) (lf 3326223)) (node (node (lf 3959676955) (lf 131955220676686) (lf 3959676955) (lf 3959676955)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (lf 132506789404901) (lf 3342681)) (node (node (lf 88255274414891845003001860) (lf 8412724198492798189612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140421) (lf 675621312126959636) (lf 51132727140421) (lf 51132727140421)) (lf 7449731119) (lf 13825531982)))) (node (node (node (node (lf 286731) (lf 17046683655) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 1080990361923141684) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 693636810148102166) (lf 44535523106831) (lf 44535523106831)) (lf 132507124957360)) (node (node (lf 9597722763) (lf 1035930177937129530) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1022435872199081998) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076770979996205891734) (lf 107763951239216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1121531563521933528)) (node (node (lf 14161207443) (lf 136350046027806) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 1022420480646676518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 843875) (lf 3162407)) (node (node (lf 17044242358287) (lf 139653278580836) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217821732469624815622) (lf 103363488743436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13355938164704931299370) (lf 3441009))) (node (node (node (lf 1089541) (lf 1134993976442454046) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 8855464088253328293964) (lf 12416524453) (lf 12416524453)) (node (lf 53331750395977) (lf 828746999200677914) (lf 53331750395977) (lf 53331750395977)) (lf 2056419)) (node (node (lf 918828891447050372) (lf 963883579015348302) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688721) (lf 1044959918052671508) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711884953) (lf 12616974396) (lf 16711884953) (lf 16711884953)) (lf 1139548161054703836)) (node (node (lf 10671562903) (lf 139649654702126) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486385306) (lf 1022438074040942648) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 9003056068993060733092) (lf 3326265)) (node (node (lf 87971601793174) (lf 1134993975837884446) (lf 87971601793174) (lf 87971601793174)) (node (lf 5973286983) (lf 84671925010446) (lf 5973286983) (lf 5973286983)) (lf 1941613) (lf 3416479))) (node (node (node (lf 1368199) (lf 837765197128482862) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 9150666042126304673878) (lf 12550758563) (lf 12550758563)) (node (lf 14564352197) (lf 127554087092256) (lf 14564352197) (lf 14564352197)) (lf 2040053)) (node (node (lf 6420178585566483398790) (lf 1026943867054456837) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8855234388183685070992) (lf 1022407285701640218) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1040481) (lf 1044943972181082182) (lf 1040481) (lf 1040481)) (lf 3227913)) (node (node (lf 5973155865) (lf 113263388508236) (lf 5973155865) (lf 5973155865)) (node (lf 1432179320012783646) (lf 124807857963078) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 62129454243941) (lf 3260743)) (node (node (lf 15100813457) (lf 9150620975343705309214) (lf 15100813457) (lf 15100813457)) (node (lf 630859) (lf 8560136005003482988558) (lf 630859) (lf 630859)) (lf 15906676909) (lf 11543814188))) (node (node (node (lf 1646727) (lf 125353251864628) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 1022405085738827788) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 127554355527716) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 10805715087) (lf 1117019159478976517) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 15235022880) (lf 12416508055) (lf 12416508055)) (lf 6510321745) (lf 3277077)) (node (node (lf 86871821664394) (lf 123159664394326) (lf 86871821664394) (lf 86871821664394)) (node (lf 8338874188302428700867) (lf 15235514460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132506789404873) (lf 3424613)) (node (node (lf 8412490009117514285188) (lf 9371981911925203976236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 738671706910261268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194287) (lf 15033171973)))) (node (node (node (node (lf 1204357) (lf 837756401035460638) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1144052852273938484) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 87970996813846) (lf 113813078204559) (lf 113813078204559)) (lf 974947)) (node (node (lf 10403045515) (lf 1144016568860000314) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1022399588717477908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12691792317210438467608) (lf 11811815472) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1121531562716496056)) (node (node (lf 1220629) (lf 102266124582956) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 1022438072832983078) (lf 16711622825) (lf 16711622825)) (lf 1859747) (lf 3440941)) (node (node (lf 2080595983) (lf 139653412798566) (lf 2080595983) (lf 2080595983)) (node (lf 118211393151171) (lf 107761535320076) (lf 118211393151171) (lf 118211393151171)) (lf 1941707) (lf 3424627))) (node (node (node (lf 565253) (lf 94566925893676) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 9150621000632472748108) (lf 15637881001) (lf 15637881001)) (node (lf 101553310987325458780586000) (lf 120956614574106) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1859763)) (node (node (lf 81604190059559036492267526) (lf 1026933973664432206) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11216124826914795094032) (lf 1022405086409916438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 118759872987196) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 14429708439) (lf 15301640244) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 1022425979681292348) (lf 33539064504365) (lf 33539064504365)) (lf 108203214782563847118798918) (lf 3473723)) (node (node (lf 1318945) (lf 8265060166213724373022) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 87970459942926) (lf 5973352521) (lf 5973352521)) (lf 7584194605) (lf 3359103))) (node (node (node (lf 598023) (lf 1008901982968873006) (lf 598023) (lf 598023)) (node (lf 26941055082509) (lf 9298194964217533874272) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832836757) (lf 8560081973902582349860) (lf 14832836757) (lf 14832836757)) (lf 2023543)) (node (node (lf 1187857) (lf 1144037459580928096) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 137999044558874) (lf 1466531) (lf 1466531)) (node (lf 8523620383) (lf 14496235600) (lf 8523620383) (lf 8523620383)) (lf 3195149)) (node (node (lf 14563877015) (lf 126457528238156) (lf 14563877015) (lf 14563877015)) (node (lf 12685025441) (lf 16845946950) (lf 12685025441) (lf 12685025441)) (lf 62129454243913) (lf 3211601)) (node (node (lf 11476967587) (lf 1144008871808237612) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 107761669537806) (lf 13758980235) (lf 13758980235)) (lf 9298240007367613317292) (lf 425989))) (node (node (node (lf 1646725) (lf 131950321729588) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 124803965648908) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426915254343) (lf 8560118003799113007142) (lf 65426915254343) (lf 65426915254343)) (lf 2023639)) (node (node (lf 11879587985) (lf 1135043454465704056) (lf 11879587985) (lf 11879587985)) (node (lf 101167016493206) (lf 1022418281489170468) (lf 101167016493206) (lf 101167016493206)) (lf 6510223393) (lf 3227927)) (node (node (lf 837756402512576650) (lf 136353804124246) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681079912863791333380) (lf 78074720927756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803273) (lf 3408231)) (node (node (lf 1368103) (lf 9150620984139798331438) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 828743699457835028) (lf 121509793800333) (lf 121509793800333)) (lf 17114718415) (lf 15301910628)))) (node (node (node (node (lf 1204359) (lf 963857190736281630) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 8486511182484352008250) (lf 3825606697) (lf 3825606697)) (node (lf 1071970524325265550) (lf 103364159832086) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2056437)) (node (node (lf 13624369291) (lf 1026932871938015237) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082866342) (lf 1022408384810631188) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14564384969) (lf 846777889176649784) (lf 14564384969) (lf 14564384969)) (lf 2056379)) (node (node (lf 10268876947) (lf 131952938975276) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399027) (lf 124806381568048) (lf 34638710399027) (lf 34638710399027)) (lf 107598678076773038304280612) (lf 3309873)) (node (node (lf 4228112407) (lf 138555109113976) (lf 4228112407) (lf 4228112407)) (node (lf 7896134315035445444742) (lf 8559955861018387841038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958091) (lf 3408249))) (node (node (node (lf 1613957) (lf 963864887183458348) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 9371954909019137376334) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 96767761055776) (lf 1728595) (lf 1728595)) (lf 8389599349)) (node (node (lf 113809185431691) (lf 1144027564110495822) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702673) (lf 1022425977131155478) (lf 11879702673) (lf 11879702673)) (node (lf 68725987057741) (lf 14496235582) (lf 68725987057741) (lf 68725987057741)) (lf 140204511772910)) (node (node (lf 2214797335) (lf 17046683700) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 15235252284) (lf 12685107373) (lf 12685107373)) (lf 128108608413863) (lf 3350935)) (node (node (lf 1297089471455674384) (lf 9298086841542593069086) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564270279) (lf 8560036925811680657422) (lf 14564270279) (lf 14564270279)) (lf 8389500973) (lf 3473791))) (node (node (node (lf 335897) (lf 1116988374025961518) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 9372026978707803340900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832672917) (lf 101166076067876) (lf 14832672917) (lf 14832672917)) (lf 8523800679)) (node (node (lf 5435957263) (lf 1117018059967332357) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1044959918455324698) (lf 33538930286629) (lf 33538930286629)) (node (lf 1040463) (lf 127558113624156) (lf 1040463) (lf 1040463)) (lf 3162383)) (node (node (lf 12416458905) (lf 117661569302606) (lf 12416458905) (lf 12416458905)) (node (lf 12617908384) (lf 811088) (lf 12617908384) (lf 12617908384)) (lf 66527500738601) (lf 3178841)) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 120955809267726) (lf 44535388921869) (lf 44535388921869)) (lf 8523735143) (lf 12482723845))) (node (node (node (lf 1384601) (lf 139646903238708) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 16845471756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804250415303) (lf 127554489745446) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466164312)) (node (node (lf 1812111379) (lf 102265185058846) (lf 1812111379) (lf 1812111379)) (node (lf 135252279607446) (lf 1022425978070679588) (lf 135252279607446) (lf 135252279607446)) (lf 53332287299617) (lf 3178785)) (node (node (lf 34636831121435) (lf 126458870415456) (lf 34636831121435) (lf 34636831121435)) (node (lf 13758963909) (lf 720652911562194956) (lf 13758963909) (lf 13758963909)) (lf 8855486620552901755048) (lf 3342697)) (node (node (lf 11342766243) (lf 1035941170838618164) (lf 11342766243) (lf 11342766243)) (node (lf 990904631520952460) (lf 8560136008302017871892) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129454063665) (lf 16107233392))))))
set_option maxRecDepth 524288 in
private def p23555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126430f862710e6222c2bc859d0c1a0c6c51f8dc50ada14642fe867916c62bc407487630d1a2cd40a582cd010a12940ab815d15962acc022803305fa2d5c1d682c903ea2c2c10d872a9a2f1dbc3d187b085fb0e8c01582c10c66189c10682fc8ec72d8c30f86271b8a2bc4074867916d60edc0a684ff08761d643cd87630935126630f862710e6222c2bc859d0c1a28fc6e2856d0bfa19e42048b6315e203a46e5869316d6053427f8499074a371c0788d1689332d8c5b583b7081218c4313846f09321d8c3cd8759087a346c6e3848f01e237360aa80849a370f741d08d45004a2d341f48d1b14fd372e5b18dcb094a021407884111529372e5b18409074a10345ab4dc9890206ca6e2c9d511ce1a4a6e1c75f0de71e9c37948e782be239a51fc59d0b4e012c028841f147e1a346e18dc51b8f2d8c5ab840f15293716318804d00a2189c24788af16d611e45ab4dc3809a2b2a6e0c1bb141b283437b47618ec21bae3d486ea9b7f275c4ecc33913b134fe38181c2947f013c02686270c660bf251ec0fd024d28ee51d84cb099a133c51e4a3b947628fc26c8a4a9477136c26f8a3a8daf34fc36b4dbd809a013c18047978f461e5c30d4db38f361d8a6d8c6ff0dbf1e9c36f4a0d8f361c0a4fcc3150d2527a63d486d693ab0584473c0f70109234e026804f05f922e619d8339106d222e30f8627062a1a4218dc59d063615c4303431b863621ce2ce85770c0d0c6e469831b1172222c473869f16820b34439488b8b3a1832439c8730632222419c886e90e7222c19c887291a70c6c45c86270c3e1a442bb88d291cf23944738d9491a72d044ea8937066e0ce446989e893ab167434f8dbd0c19234e2ce82c90c190c6e45c86270d3e187c469857116820c6c3498b3502c2057455982e1141a27e41b1833b05922752469c6270c3e1a3c0b186909173189c30f83150d26234c45c816115e122e6469861f0c4e0c5434885770af236c457885a70b3a18345b18db301ee0214694804b16ae107c54a840f1171234e18a8db111a636fc313861f0d2612a425084db148d36fe27b8b6291d71b5c3d486f491d312bc34948d38c4e187c18a8693095e1a746d8861f0c4e0c54348857711d623a42ce8d950c19234646888d3010936f644588891b2936ee24d86d180ca1b443b24db59b6a1b3a6dcc3b7029a13fc24d843d1b6f1d8c6dac79b0eb136ce5b185a7007e00e42008b4d14fe0fa44504db18c4e167430f85710c120d4c3484daf82c602120b9c4a1091905c60b9802102e1365616682cb010911b615d85ef05451196232862308d91afe34e866d0be21afa6a5c69b1a95357e6ca86be8f03163c3008d5f0f011ce63a087389b5b0ae414f477b8f261dea6d5c7b70e6236a635d86190645369e68987aa9b4b180c154829e9b47092c3a946b18b8a1ac26d0c3d307f9367e1e280849b3b1c146cdc6d100c9366638187298f361ca2396c7690e59365e29f85809b2b18b419546b389861aca6c9c5ef0c191ace1a086b28f0b1e142c746bd8bd61af2359c69f0ca61aca3d6c66f0d791b1e36387ac9b230b546ac46c98d921eac3524d8f87ae16b26c6c0cd0841362e1c083fc9b13110c2464d878c4a18e42334d8580fa02040e84d83873a33826c0c5ed0c0d33ae34f8cea9aff09440b5875299cb1a7c6724d7d888a111c01643338d3e0cca6bdc137035d15f634f857c9af31a7c33786c09aef1a7c3624d758cee04dc1804491826e122e248862b091535ce1ed83d9005935c632f85df0d7514ee287853a9adf144c2f9839d0ce6152a6b6c5130a2e08326b5c6c90f02163a6b4c58f0f561ee43c04d67848e33d21ebc3d707aa00b26b2c54f0a71358e28a851700591d4e34f82d506651ad63c98752898b13142e886b49ac31eb43d7878c9abf1ee43c54d4d8a26165c6a64d5d8a2219442e5852a9ab7033412582a29a6314442e78d309ab319dc09b82fa9aaf35243db4d5585f6354e31c84928ef31e8c3bc47838f06163a6a8c5a10b3a0caa6a7c2c904f9353632a852a9a97130c32986ae9a931ee43d5471d8f261c72395c30d00ca1cac368c7890da1351e16c863b021e0bea6a2c3670741350e01e822503aa07c2055c03904e602aa6a0c6eb1a7f1ea43804d3d81c206e269dc109020e18ea69cc677027134de01d82d90241338633a8ce09a6b00ec0ad80849a6701441b583d3073d09160278243048a0832698c69f048e16b2000c01100020dd2697c04f04520212696c105024134ae082815b024134a602883c10109349e62785ff1891349613b8d23807202aa690c35919111d263d387489a3f1a743328d1d8bf21afa68dc0f50159346634d85cb0ca21ac218cc3191a2f0c6c0424d158bf61092689c7b90e61344616b831103fe0be2687c1a90601343609b81b49a17133c5324d098ca63422290c50d0c9216ec2904d0985aa1a7c1a086b10b320caa683c1370919341628885289a071bdc3cd86e29a0319dc31d4cff82ce0c9a67ec2d50c7533ee34d86b299f314441c0853099ef191c2df833d0d4933d634f82d5065533ce327869299e31eec399c7af0e6533be169832299db1a6c3584ceb85aa092c195452183c21482674c54d0d01339e36f87a70ea9339616a832c8f071ebc3c146c38d3a1b0a671c7b90f6d338628985f50416152a2bec6710d8915ee2bd80830af9) (q (ReplayFast.packedGroup 6 0x7423cdc5910b321e6a6a8c61d0c4a35443624e3d80fa0e0a71dc443091138e62e785309c6f17ec2d64e35848e0caa719c5b90c8a1a8a718c24f04a235f26f8c39d083515a62b48df09c5f1d043ac4d579aae1a92716c1d903d938ae1b3839e9c5305ec6104e27821634e239fc3750e7e0192712c5cb0ca21aba3cec75b0f3938262e58e089c47025c0674e218c96341c1e386929c3f193c25686929c3b1b1c3cf4e1b846e15fa70cc6410aa21a0270bc4c308cd1c7e38f86d29c2b056c0904e1384960caa6f8c5cd1be1384669d8120856f1b4c38f82b69c1f13042854e0d844608543cc4e0b82521bcc3654e098ca234126c5c3d30b9a13046c54e078b9a362a702c09701a1380e1e9841a9c030afc15e80849bff17e43614dfd897e37ee2de86a29bef173432a8df1870234126f2c3411a31377e2e58d4a8ba317446764db98bee1eb26afc5d1098e1aba68dcbb7030a2ea2683c64b0d2128f611a857e85870b1c1618084864f08fc19348e7846a160a3dcc6650bee1b123d7c0f101a91ea611d8784883b167c20e47a786ce0e8a390c6490e411e8e0258df68f4303a46dc479b8d3a357a3ccc50f1be11e5633b8d068f27011451e46cf8a1e1b3a3c8c5c91bc91e262e48dde8f0f08cc473477585aa346a28ec50d0a3914de287853683cb00d40f241e7806a079a0f1c03503c50dde01b837686eb00dc1ba40a78062029a051c0310145029601880a4825301140944127808a049a096c045025904ae022812a824b0114092411b8066046a05bc043016d02ee02180ba8173010c05c40bd808602f20fec04703f907ee02381fa823b00cc08e4379806e0de208cc03302310e36024838c871f01241c7438b80920e2a1c8c049072114e628785388e2b1ebc38a476d8f5e1db236ac7b90da91d6e3dc87748e171e2438546db8f121b6a372c7890dc91d3e3c4875a8e9b1e243a747458f361d1237bc79b0ded1bb63cd86ec8e831e6c3a6471b8e821c6a3c2c7930f091dfe3c987908edf1e8c3d047238f461c8a3a3c7a30edd1cfe39f87468ed31cfc3bf47678e7e1d9a3aec73f0eb91d4639f87508e7b1da439e471f8ed21c7a388c7690e211c363b4870c8e871ea43a1473b8f4e1cea387c7a70e1d186e3cc861a8dab1e5430d458f8f0e163a032c6d500c91b4e36980648d9b1b3403246cb8d9601926b2c5d90a1e359228fc50d0a3d0dae028836a9157144c4554df98b8e36aa6ebc5c71bad11b6121846c8d631a6c35846bd8d3a1af23d6c69d0f5934e60268d38815703d40554d4580a235126adc5fb1ab5131634d84c49a5700ec6954d2d807634b268ec69d1a390836027820c874701441d143a780a20e9a1d0c05107410e7e028839e874b01441d246c18d3a1b02362c69d0d8907be01e81ee815f00e405740ad807202b20edc51703b50dbe28a836e824300ec09040d38096034a2a5c5130a9504e6026813881ab012c06a40cf8096033a068c04b01a102c601c80b08a571444295452f8a2214ba2a4c5130a91151e28985468a8b144c2a241ed807a07b20fac03d03e907c601e81f083e700f40f94383807e0e0a195c69f06550cb634f832c865f1a7c19743318d3e0cc2296c5110a5914c628885308d5f1a6c3574d6d809e35b212ac25904aa2e126fbc0cf0132026e04d85ac9beb0e8c28a836d0c7537ce224844b005937c62ef853886d70dac1d04def8c4218a43474ded8b76078412f4de385aa35d2474c64f11d137765ea828d18f9376e334848d0c461a4a34cc6690c9e128434946978d2e187434c4dd182ae05543494d938bda28fe1e98420862f19ac2bc83170d2114a600e801f02dd019e03382fd8582364a033c2fd100e28fc01f85291bce3774033884d10de219443f85b90c8a371e11f8244912f19ac68d42458692378a033c2fd100e28fc6f38067062a094c1a28dda80cf00e401e80671b8e20d2033cddd147e00e4033801b007a01d403b8dd1112e0d241a3884b106219ac18a82c904fe2c2c6a485a10b5609140e582ff026e069c1d18deb884a28ea44bcddd007200f403a8839112e0b2413f866b062a0d346a4824506c2205c17f81cb026e221c26988849bd3072c1b04de7807200f419a8de51172219419e88389bcb0b241424de38bca32aa6ecc03b007e37626e8ca3f1ba2191c01f8529106a20e44208cef0b721b223dbc7b90f6e35c251fc06700ea006451f47218a1a1dac390851f05d2153418186909bc319142dc86a49bab144c6ea4ddf8592091c13f4a3f8cd60b5468d820d0ada28fa6eec6650d791c663c987189bb700ec01e8c6318020b8c6504dd9895211926ebc039007e101a677c23f19dd37562b686671155374e6a481f705520a4a6d5c5ed0c1935262b685e90c1132b60f08c5899571a946a48daa8e6332b428d8caa8d931b243984dd1807200f46e3c2c91b8e09fa6e7c2c116151dc617487258ee21e4c3924dcb8ede1e8c38b4dc78b4218326dac2111631346e18a82f896170c541b04a3f8c9e21ca455c5e90a8d22762f782c10c1121ce18a866b0d2114a6288864d0ae214a241ec4df10791d8e3c9877085fb0bf401d8039007e1a7431885a70c3e100443987631156222e267889c8ec700e401f876290e712a4234476396c62d341f48a7e8d9f177c29b44a58f361b3c03244998eba06ec39f8706863710ec6da806485fb) (ReplayFast.packedGroup 6 0xbd429f85410a861184029868f021e1a42029ca93152a011c5e0804917b20bd42a184610a7e12140298bdd05e6080c22c8d050a5e173c79b4053890a14640238bc105de2f340248bd905ea14fc5f0853300a6015c02a867d0aca1da4397830c890b011c5e082ef179a2a4c54a804917b20bd42a18461021a14fc5f08d43177612145ee867d10f63ce41718121174112160238bc11a862eec5498a9500922f6417a854308c214fc5f082f30c761164228848488c301245ec804717820bd429f8be10a862a5454986250caa0bbc6a18bcd177611845ee845908ba12165eb848717410bd60238bc100922f640268a9515260bd417982ef179a21c424084850d322f7432a8d431c3e2eec2308be090e32f340238bc100922f643d38bd71bea193c32a8d431776387c5f084610a362f74438845d1e79387e1158f3e9beb01245ec87a7179a011c5e08a951bea020c1df83c11c3e2f7475a8f439a863cdc7a0c5cf1a093ad65f08bd7177614bc75a4f3f87821602230c6550c9e3ad433e8bd710f6118479ec2e317413cee08181209b2f08ac6cb4eb58cfa146c471448785c6146c4384485890a121c31d41c18e06070269ccd391d693ce60a8815517420b8c5e64f3783aa07b26afc6531abd3cd607a8d2286570b5433a82fa849f0b6c127832a9e6705640904f318a6208c46824eed8c823bb2797c5c701e6100a796c0ef1c453cae026804b03693ca60e58f27893a1422792c4431a013c8e23483f708cd184632986b08c1f18442c8860e8bd7171c303457d8bd615f26bcc153027135de6bc892b0f2a24bc79184d91aed3c8e3ca8671125d3c863518e1d0cfd3c7e33786c09af31e546bc892e9e3b14dc33f8385092a12222fbc5f70d851d6e3ad87aa9e371ecc3bf86009aef24a42fb8d768f2b133c496879509b624aa3cac443093a1e5278cc39d0ce612223cac4db1256138c3ca88fa9a7f129469f4cfd8cd633f278bc55b0cfd3c562b6887299fb1a7c67e47bd8f7a1dbc33f4cf98caa33e2789c247067e33d2788c79f0a3d3c3e33b82fa9e1b1e7c33f4f0b8d021dbc3c74f098b8a352a783c5e90c0d1af633886bc9e0b17ac3d6461b8f0a186a745ce8b0d75111e23184650c56111c70a86929e0718ac222868f1e030f141c14eff847a0c8a77ec54d0552180a77dc6750c7533ee3298cfa9df3072c2834ef784fa0a0c16380ac9deb0dec1b74ee99dd21efa779c76d0f193a7674e87bc9de3156c28f879f0d013bbe22184b09ddb156c28e479f8eda1e7a775c54f0a393ba63bf86029dcf191c19c86a49a170e0423546899a162952342c6890d0a18ea772c29103f539f606d817d0371078e17181e29a670e8c1cf8d331cf9043e346868705de151a086c10f021a18ea771c08f01da348c0568ea5019e0f4c2fd8eca9dc31d443734edf8bea0a7a76ec02301de069c10280ce880f16442cf840087ff101c2cb83fe87f70fec1f985ac893303a424c84369db7046c1848ed98e5a1bc214dc29b1d953b5e2e7852a9dab03a43818759037610dc0bc84091d493b4e0708031008a03f4768c6cd0dd604620fac0270046068c0b6406393d21d0c053837904a614640fa405f80c6017c37587430232004c1ba4ec1878a171c7604ecf8b9a171c18544238ea21bf220ec41d08453b362c8859f08053b2e2ea8e549d93058425843778a9e0dda763c68d0b053b161d884a49d8719c43604d538cee04dc6a98d748c5b19d42fa820b0a8d0bfe10d8035008a05046cd42f785fe18b417b430b846e0f1c346858483fb074c02c805b0e221cb438681fd061615440f34459889e116431d41118222024419481749d83148c1c14ebf822218ea75ec5f30cea151a75dc0fd02313ae629285849d6f0bc4176863a9d6b0bcc31d4eb38db60462758c0ff02311c3e04880ac8e1307f438787089d5f022405c80a51d5b27a43704eab823639fc0934ea985b200b2753c08901753a5e74b86e29d4b023c07680d09b53338c6898da89d471aec678ccf106453a8611681f09d3f12f44a946f7830604fc74c81010dc61bdc0934d9f807e367a18dc3b709fe03a418d4aa5806600dc5524e9d8ede1a0274dc0dd01b630f274cc08d01712ec607480df17613a5e37b81249d2b179411f8caa9d270edc5ae4b1596a22c5429a8b669d2337cc2464e8f8c721232746c11500591e9e1de87a69d171dbc3de4e8983a6078a0f7c26f03dd293655782e5160d291e52684cf148d3a1e01f80390801340634f82d51a010cbe123832e9d0b03cc0584e8381de0352740c5f30412152a73fc6eb0de939f62f985ac9cf702440b74e79812e05ba73bc0ed016139d60c78bb29ce718fc35346db8db61bba199c24b06650c0610583009ce3042c09c4e6f8ba633b2736c5d31cd70d0c6764e698682166467a4e678be619cc1ce85449ccb0f1c2c24e6383c2192428f4e51867233ba71ac66b1ca1354619f8e348f370d046a8879b19d9398618a864b0d251e5e32d87969cbf03dc0e84e5d85ae083267fc347047e33fa72dc3150d31396612182809caf090c1514e55848616b2729c1670649394632789f89c9f0ca431d4e4d87a637c62f98df08f53191c2df87a89c97199436047a9867a1aaa2f3c5e70f513926128832e9c8f191c35346d58daa1eaa6cecd9d0371391625286e29c8716ac1404e4181e6100271fc07b00fe))) (q (ReplayFast.packedGroup 6 0x1cd6169823d06461cdc39a87190e4619240f08ded05d20aa480cc30306b53e5e0a28f969ed305147b44fa9827e3ec27cfc0e51f513db61d58f9e9e0701247b6444f889e3c0a76dc1471db50c6e0a6831a9f1f063c7c74dc1820237027ecc0df1fb13bee6b68efaa02f13c47e04fd5827e3f52769c13f1da539f60a58e7c86eb0eec1ba4ffd828e3ff27bdc1471ef53f6e06f8fda9f23037c7c84f9581be3e527c5c0df1f153cf60a68f3ca02b051408c4eaf81b23aba0f1c21b03c53b1e11b8ec69d3f12ec74f4e198cb638627e8c2311fa140061e090008a4b08c42924eb984623ae2744c2111d113bb62d88eec964f164c5934e818cea3a02753c0d91d4d07be11681ee9d37037c74d4bb181d62ec2706c65f1c1915a632685688f33197c3cc4793827a1e4a367c65f0d9d1dd63358774924f35dc493500981da40227c1c08f1f05014e0218052963303b458c4e2b877a38aa6a2c3bd1a89404e2fd80cd054d161e2c385891d45404632688729b5f08cc6d7500f845a07b2806c2350b09402e32a852e9fa30f147e85009811e3a942fd80cea00f06a480285fb1c4540160d48e04a00701140a184a4a00314fc1d045258a4a07c21bac14f0cfa126a005c0370e8a129400583749fd703d47f54fff8b4216ac2124ffd85c604727fdc17d1ecd027e04f809d0b5902a6054802c9ff317b41e985c70b593fde07887a29f1f3e3c0808e96854b1b7c37980b9001a049214ec2a50b420a727fac50f0bb235aa02ac243057201541404ff385720d6a7f2cfe507f93bae2d88eea9fe303bc7024fef8c4a0bea7f6c0f31fd702446914fe98b8e08d46cf83fc9fcf16cc7734fe58baa348c1ff4a3781fa28da7d5c3b306ca10347d54ebb827a3aea7d4cfa5081a3ea20f9c25303e53afe1cf8f9b0745044e0898ebe9fc70fac7f0c0891fc133e62e68cf89fc303640524fbf86ca3efa7efc0370766366a6facdf501493f761df80849fb702347c84fd9832a3e427ebc0491a7d3f560bd81ba850b0b8c7ba427b84f616641424fd382c23dfa77dc027041a0b6477d4fd18a4a16027e7c1a51dc53f361e083a29f9707b47a081f09f930fdc0564fc781e602b27e2c0f31a453f0e04580a49f8305140c38fb09f531d643ab874113d23ea47dfc3ad0715370609f817b1b82049a7dec14104463eee092830d1edf1cb437d4a37827a3dbc51b4fb981b20fa42088eae9ce3068c7384fb78112036405c4d99837236641864fb5877e0e7a7d9c70103853ec607e8f689f5f023c07680ac9f5b06a47c44fab88f60e2a419c4370eb21d543a286df06ea004405c4831906620c40424fa980220292762c0491d89005e00b801f01093e9e00a801d01093e961d6840d086d3b6676c811c9f470fb4052436986d20e0a7d0c00d014934ee090864f1a753e7e02483650e7d3e7611b85809f3717cc2a34f99828a3ac2049c093012a16b27cbc03303861c0438186eb094a002408c4f958822062c05c4f93852202da79bc2251e6d3e4620780b89f1f063c74c4ed180663b427c6c1a71dc53e2e04483e9014d33ee2618cfa9f13055c7384f8792063e1626f89129f0703b46914f818886124a7bfc03901e602123a5c3ab06ca0e2c1ba87430e953df631f86a49b03170c6c04f7b81fe0b8c08d4eb9878a3ae27bcc6d31eef1cb41844761829204643b084969eeb086c1844f73841a008c0674f718886128432784689edf39fc08c4f6d8e9a366c002838a9ed7039c0e04f698376350408c4f67811a02da47dc91311fe0d2447d4f6588f22b1a3b6c76d0eed3d8e04b8d628da31b444be46f781b61bda7afcadd09fe2b6a593c5a51ebd2a8e5518af7164e0b945504f6181b62a32735c5d30c4239aa7afc2831d420a027aec6350c420dc423449ff8a6a27fa6dac13d146f03f40924a0b8a9e28da504c5110a26281e5038a0b0aaa2822579caf31b6a2c1a7adc14d028a2aaa7acc0ed011e033a6cbcd9703713d5e01e803905053a8628885171d4128562638382942328545084aa39eae2a8c16f8a9c9eaf0b841718af895e7087410b8af295fb00dc01a8afc9eab03840748a7694ab29544c1495592ae15444aa4f53803a01a40564f518ed22b7a7a7cb5d09fe2d9a7a6c54104f92c6604780d2961b2c34590821316312c36110821716193d2e27b84f516b13d2655584ff15513d1e37c81269e8b1e1439b83249e7f2dcc3b4c5110a261da279ec13f028a2b0c70f8aaa9e77049c50dcdc3092d1da63b48a1b131315542ad8988942b153c50a4f3981b2366a75acd2d00d6121a70fc1511e7537d636b81ba9b2f1bfc37981248a83144428b854094ab1444289897f0aa225f2529ca5314a2156c52a4a538aa215545294bdd95aa2b3c1718a9897af04fc0934bcd8092011455f4ba1815a00840904b6996e62da433e8b32943714442898991932215444c54999933213fc27e8b6493332d6c27d8b5893271f643ee808491a71f4c3ea808490f72da45b084ff15dd21c6314863711a5121e01d84868ed31444289872f931a26642a789928e3f1444289806f00da15fa368c97f0a9e26020e0c4a503810ad638f82b48a87350c14f4541845e07c2243c1050122358a242c08100fe15fa230c5db0cb21aea17ac4db099e286a087c3c11b2d014e02280531751015e368849680ab16442cc82a280a701240238bd91782) (q (ReplayFast.packedGroup 6 0x154436750bd8bca42f288bc5ed083544561a48ee8a2270994071825e9eef3ddc37d4fbf872e106a7d2c66112ed3c861ce90df1be23a0409a8d729c5f16ac20b82a68e631cc46304d539f7e38bc7d249cf8a9e273a679c13721bd288632d85b30aaa3c8250fc4a919e528761df83a2856f0adc10f82210d0126c62c886c482ef042c04b817682bf28740af84e31361057e0af8a1d9d86288250cc3150cd61a4a447c12f06260bea0afc15f09b62872446c3430d6114ae2508e6082bf057c78f8a2082bf137c0af41ff8caa14aa0afca190bee288409b888d111e057c6a98d75072e0b6416b8a1e82bf17dc51081370cee2234447815f045207fc6ac863905b2124c1cb8a1f805a03240d981cb099e287a0afc88f111a42dc09b8677041a008c01382d71f0219dc09b82fb111e22341c9815f0366030c189808482bf19dc09b82fb02be02140778175036942de09b86770bf6033468681b3216e444c1028201222a3a44248848d013a0e4c31c82a30f0e0bea88ac161010a0efc20e51139aa635d48098397049a3aa285bc0cd0bf603dc85b51119d9a114c2034173888605ca887c023004e05d205bc089016d3fae1398feaa21b192c3574fd5878600fc02580f11b5d3d9e0c180db1faa36c47b3510b82b234b2869c7a9067a078486987b09c6f092c71b5029a052345c71951098b8e1832883c0fd1da1428e2dd90a2a1931444864437d8b9a0df27ecc08d1fb1428632f90a0a20b171c8434e558d36395283cc5a520f1398e2dd8e629d8f0f1c7634e618cd6398213ec2b904f9440e03d85848ee316ec73181e10ee144062e386088f3f16ec2a88e630f3e386287fd08f01e206ca87ec5c70c0e3fa4306507f8b9641fa87dc55b131d43e61b8854d1c113aae07e8eaaa1ef08fc19150df8ce6437a87acd170d4543ce1b383829e8319547a04ce999d2399a878c4330b6a1812877c5db0c0143b60708d9c879b178c1e64f3b82863cea875c5c91b553c5e3208f16944b10ac2198a24a1af1a6c86b50e9878611aa820c2432081439e24e8502923f247c19b893884fb090c13e50e5819a0ae42fd8e56a1c7090c2f782bb053d4386221849d0916123430e86731a8a11a278cc443093a3c6286fc39d092543762e382fc84cf099c13885aca1b7172417e50d98aaa1b3a2c3c5871aad435e2fd8e5484c308ec1558260a1ab0c8c6d386aa9e1b17a478650d38e460ba2743c5c71d0d4346824854aa19f16cc35150cd80f20b3a856c39706dd42260af81d08357013402581aa849342b423041bf86860d7a0dec1bd00b206fa103c249040d3c362e190889ddb156c7868eeca0ab08f41e6c3cd20a9432e2aa8536a0cb19442989065206937e61648df8813f027c0ba50c98a2615ec5b950c78b620aac7318dcb9b9637b22a2c6750a8943160488fc6a1870b4c17550c185520c0c1b050bf86921182392c1e11cc61c9417550bd869a1aea85dc2d30cb23a8e1a485e5047e3a8a85cc0cd0bf642de6c685ab05453bce15585dd0ab63bcc30150b5864a42ce689876aa16307dc3ce50af849a0a9a856c7bb0e663bfa855c1b706c142a6506812aa14f168414050a58b9209fa833c50f20cd428e2a88e62a143177c29d4245867608f42df82449383136c4e0509f99d6093c106509d847e0c92528c55b14a11b5616986d51dcd426e12182b9208942662d88784a12f0d1c80d509581ee40ae11382ce9d530b5c754436b89260efc1b5475385ae40d20a8c15120550946057903304a21d4a849c5e50d7522ae33a88aaa123176c2d98d56a11f06cc0d7809701a5029e04480d9014d40962f79024a11b143c1e89066a1172f440ce8c1ea113159c305508787a61002842c1f720d9420e04f905e9cab174c7358e54a103172c298507f807e00f4298507d8a1e17841e88784889704d42258114a0f7159c31647978a1e1e5a83cc62905aa1d4c0b58dbd02d2358a77ec6ed0eb115162f98544840f081c77e50778c9a40d283ac3b9094941ce3338544a0e3013c028854aa0a71764829506f83aa0832836c5d90aaa196c29c506b9b6206ea6fac08b01c237d27fac5550cb61a020edc2d703b51e2e7fa878aa0d3196c29b50678bc235aa1bec02b06fa40d2832cf3705ae35d2831c7591f4941860748dc0a0bf044c0ba505d8b6e07842ad8ef10a3e18643b8505b894a3b5282cc5970b560a0a82bc03d007209ea1efc3df0c0941562e08784a0a715543014ef18b623bc2828c0f50161413e2c8859f07f941362ee8602a09701943ae8436a09301441cd802c9de73bcc7314e05853e0a742fd8e04a08f055c09c504584163b7a180c6750601410e2aa8a5ca0830a047d78e56a07f013402581b2a07b081414e503b9e62160c6825039841a0bda3cec65b0bb2155429c879d0d0140de2e7826d0a5614c41e288e6a06b14c479881ec9b1b17ec6c65033812202ba818c2c90b921832817cc6704ba2e42816c20b0cea18b417c854d06061a0277ec5f5053e3bf42a3502b820604e20edc249040a076a814c5b90c8a147a813c55b1d3b3a742304ee98bb616c4230855b1dd136962fa862d041615346d24dd39ba63752812c2430b9216b2811cce10c5a0f041cf50218b2218743624f0b9e16180a39ac3370e69407e19e823b055633dc6f6901d8e361ed26abcd570d75406e7738da71ca13bfe16983371dfd) (ReplayFast.packedGroup 6 0x18d431084629ac303bc0e84d4f8a2e145401c90f69a6b089c14c8d6c967b1c0c3948285828e0a1259dc6eb1f312cde07481ba961f09dc7c149ed8c5218844f6869095fb15442a789d095f3060c5424ae582f605f45414a6b8c06358489249f78c521444289862113ee1a42531c93f13460ce44a64a4d8b26352a522c535169d288e2048d44942f08cc2d186350b261884201846701ea34d21ddca1707760ee45ac4a179d262d9a29acb5d0a6a2c4a4fdcb731696146c584479f846e18a428885130c42386c6e28f2486371884522831b0d621e7c53549f18e3609924ecce6321663bfa4ebc3c70c1308d430a43318b4614442c98515142a100c1c1431b94d60cc411b8a450bfa166c2d285110b26144c18a85811ec615041e083c715fa1e7c4f88cf50c12276457c8b3916762cdc02482fd0c1a29741ac8b0f15ca0844206831a8f3f166c2c9879e8c1329ac50b8541148a169428889f119ea288a198ca6b1b7a291419889d70c12293459e49d794d636f452285a513ae182459e8cf513b1275e5358a450b4a164c16486091e990cc65358a45066218262cd859306a61822198ca6b1b7a29142d286370a222cf42a08b0713ae3ad419889f113b2298c50b49d993b236fa4f8c5a50b26353a4ecc33d067627ea4ebcdbd14d615045838b3d0b4a164c53d828304ba27c44eb8cf513b129362a08a4d142d3d8e2888513046e3d8a791cf2307053d8e1e285809c3b38743404e1984560832535ca451c323d8a511ca6b14453d8e7928a449c3318a431b8e189e4b166c2c9860c9c330b2c1608d6d05f1385e5a984fd169d378e289851509020e8a6dec54d148a36462cd85930c0d35fe260838294d7298c4f8833715f1298e53181e113e129166bf8a4514d618dc6c4c9ed112d35fe5228d018c4221ca522ca45133929ae4ce8315148b29148644a69a1ea1472533c6290c6e0bea532c0ed01090ba6169833905d129865848b2304ae29f252fcb0916660b8c5584a5d845635b252bc5130a2a4472522c513148a156c2a78a68948b1444289904314c1290e2ff8b22948318a431b829905f128f61e184669427003480a49f78d260f1c51e49ef82163d8a4f6c6290a22144c310857b04561a4c4cac3c70afd24764928f131299218e28888628f4b08ec863479f86a618323cec443093a194c70b46a79342263c2a889968d13265c4d08555133918660708491828a06e2114cd7f05aa364489783a11bc608a4104867705aa36f46f9813702d2412424942299bc63644114909f06821e9434484911b22378c114909f066a0e8483c830303ee3c4c1a9879f1e52218c78f86190976261a30ccf1f0d4e1ec43b7879d14ba284c4f786a70f621dbc78f905d21a6299430c89ec8f3b3c7c32d879d1c3227b452f479f9b223c7c78987a50d1212441d09079060627c450b8a6b0f3e298c431c4430caa34023d2c68909220b546f18d910452427c43183a1026e19dc221888f06aa3c7c3d28a45091a124c0d980c3149d1e9626691328d130e8483c863d1e4912466c883030cee04dc344865f09221e946c4449190c626544e8868905aa378c6c88229213e0cd41d086771b7a04dc4478355123a06cc06180850726127c248491d923a137c521491d83ee04dc33b9125123a1eca4cacde31b2208a484f8863074241e433b8137088634042468655093e3e741a9860e8f4b1a246f181f70cee04dc3d2891d8ef642841c28f808d1326543448de31b2208a484f833510c60c0c7898353123a1ec43b791350cb227b248ec6a50b7e24724f6c6810a9a183a344c6b70d1236446f18229213e0b5419a886307420c0c0fb86771b7a04dc789835513da27dc2678f2914ad27de32c912522621ec24f6c5db026e299c4f691250f66290438e90b7036627dc059823b223d44d626791339e52260a898c76f1b131a0c24a8d888d133ca43444a4189be29026adcc4d09ee336266ecc4d19ba13fc66c4ce9992e31ac12b8b9890c70c546c843a1821e33ac6c88353026e0b540878301003601dc6ad83a10cee3e02087c0191bc6364411483031ada083435f8f13062a043c426886310be20d4674912110c133a632c864319ee137c3d888530ede33a2087cf130f9e36446f182291ada01cc0388077021e423c8908806a11f0cf44c9410f9b220c5400c8de30452083409b86772262188c32a908f021e124a847c071002a399c069908f06aa0d646578bd1051e321a898cde31b2208a46b68f24a25f04dc1968355035d15e62bb8579010944b65ed841519a1288631f8a20a24f19dc2218fdc8cdb17b4028804b07a6107a2f8c5f10cda41c284cc3bf083541ce2b690729493136c2678a489fbb013402884929b4317546d04a6d8cee0b5c31d4a4f80a23f724e8d09913a2133c53649d1a24e293c27189d0949f293c4c1512b867608f41a491298bca184a893cec314d9293e84c8a6d1e52136c52750d584660b3a6fdc4bd1bf5426635b86710d8229b26b4c2d30c8e4352678c50d213132ae28685b91ad23782364c6c90649185628985110b01184e65586130c2a33c2309c6bb0c2632aa892c5b30d49448e25e86aa9b5b090c6d651218ca63c9288fc2ab052936b62fc8daca1ef02440164e89835e025c0d94da79b4e43da384c1d30e123a2288ec3c107413c7632d8f1c9fe306947f84e1d9c3a3df288dc3852233)))) (q (q (ReplayFast.packedGroup 6 0x6dc31486350152160421e8adb2166121c2478ac108f2142c4614581875e01240a6806d041e08c411a848715a62b3c01a8f6b00ae05e4237847902a22ad2054c71f01762d2c7918999015110f628885130c2a15fc33c85fd0f4102a60b283af009202ec0a685110a2a2d2c1e2838307ba00fc2898517087a160430a857f0cf217f4573804d020602a46cf4581841e08c45758b00887b0ebc02480bb029a144428a8b4b078a0e0c1ee851315d217f421e87a10eb21d7433c8db30e0e16047e884970376083c237847902f212940a8803515712ba61d78049029a1444289857f0af6083c118867909361d7c3b28db30dbe366c76a88b3006a2a1a38fc5110a2a2d2c1e283831e4602ec4cc81b70e3e121c5748adc95d700d469f4ae989662d92459c17d1fb51c7e5ac804b00a21c7c3368a8f16a2103c28588b295cf1e8456d8b4f1d3e2b02566c47900ad2ade024804716212a6e5ae83eb14f529be0a6814b1659297601a803114e11c1602180bb1696144c0be8a5d03760a1c37f87050dbe3a642048d4514ca366c01a8b011fb62bfa532c20f1ada2bca52ec17d20d63fea526c0e91ec1290e5408aa7155228f62078498942300cc01a8a9c941f2b7c5ae8ac720c228265b38f6516a925a656e8adf0cfa2b523f2c51314121f9457e855b141d258e0808f3a92530fdc7d74439809600fc2d185110b2614541e1845302c60e0c5328402817702ec21c8aee8f3f144428a83c51afd1a3e5218b7288732d2c21c845308b61b7401f859b0b46164c28985170a2a100c3cf849d0f4e106c549804b011e3a94347802c8f3f03cc0b085170a2a2a4c025808f005a0744347c6350c6e069c0d2811488732d2c34784390a2214541e28383007e18a42898621218e1a4c70d879f0cda1f9a3f2c513142228223aaca5313051aae1de8d7e8d1f102401f85a30c6a18dc2c985170a2a1a3c22d84530dba100c549804b1d4a023c0d381a51d191a3e31485110a2618843478439218e1a4c70d83591e4910e62cd859308711a3e28984091a8a0f143478b5d081a2d52331c6071e7d02ee33180ba8d1f18a43108d910d1e1da2331c513169610246a29042851b36443b440bb969602ec146913315cd0cc62cd85a308410a360598b4b0b36168c28990f70166166c2d18511083e258c2d1859b0166107c2888b4b0cc60f1401f86290a261f9c14685810f3e23a45a583c50a22144c2bf87e70a2a0e0c2a685a31b3e3dfc7978331096e1aaa146c0b30b36169411a822b163a2c44150828d1251198e059859b0b4644bc20f8b550b3614442c9851312ca198c4b144398c0e37bc79f40bb81662d2c2cd85a30a22144c1c2843915d202ec20f8b5d12ca258c2a78d9112cd1d3e09e910681770e1405d80d90a2214541e283830166166c2d1874e8177144428a83c507060f741c280b30b36168c05d81791d5e1d3e20f8a7707ee43d43f38f7f046a08ac3f28b1f051a2c4a05dc38501661d3c3aa80bb01121f9205dc0b3070a1d543a785110a2a0f141c183dd01761b844f480a50fcb144428a83c50706166c2d185a5083e29dc1fb87e721ea24a45268f7e8eab0f1401f8dc48e9f0f1401f828714ba2c4c1468dc5163d1aae534896a887310e42d183850b3602cc20f8b4b16de18a42cd863508a61224362905d12bd154e19d86aa88730e141d68b4b0eaa154c21c46dd8c6a144428a8621147a0e0a2a9c4b70b460e142cd80b3083e2d2c28885930a2614544b189650aa6100c1c1894f078a0fac53d86638a9e181c4b34553969612dc2d183850b3602cc20f83ad01be010c07985530dba198c25b84bb2269198e87a87e706fe3dfc10783dd0fca144c4b2851112c618d43108961086e1d6425286631532119c0a384a915aa25a47b1855115bd198e22d866315b91b764a780b1097a39ac4b5466387ba0dfc21b8f7f0eb2083c8018e1f1569154e07985a3070a166c059841f0fce12dc31a86211fda42cc243870f1cd625ac233851112c619145a584b721ea1f9c28989650c52166c2d18635092a124c4af84bb0cc6258425490fd12d23bb44b344398b46166c059841f01be010c28885130a2a2b3436e90b3156e258c4b287e7090e353c54d80fb027a29bc1e1838307ba3aec76886ef041e154c3a78aed087217f42bf4a6f896e434a36ec4b701be168c28885930a2a100c537838301120fac05283c30dba2bac3ae84f9086d1d563aa84bb096e168c1c2859b0166107c89a4a4d84560a823aac5a3070a166c059841f0eaa12f44b58a4d12c11d561d680df086e1d5436f8fd9168d44d62c986210d5e25aa899c0b3225d2da65b489d122632dcc5218b60a25f166c2d1851321ed447e23c8f3aa23b256c5b750f58a221454040807f00f2058487a8382a1ef10846a250f58c6a18841bf846702b2005c09050d38c4218d423350c78b3614442c985130af618243064a698c8a16e45344e7182a639c271ec5110a2a02441fb8e3d1f9142ce026810b1a9d42860b081d0a0f303cc0e84dc581ee18a431082350c12371403581d106b2287a791c6350a22145431083c51e45417626d831aa093068c0e85043882210545a74ead9d5a028a74fc4791b813a4e3148635009a014424740cb81960a8a529c5110a26294a6dec5931b792556288851312a936fe27e895292b73a7c4c284b912b536f631086ae88c7) (q (ReplayFast.packedGroup 6 0x2b6454286e308de11e47c88ab502f204e221dc14d0a222a9c54c8a81081e22cc37186e71b6612943ae8497093600d445a843b08ee19ec778455986ea02ec0a6855f155200cc02b4535817629347d78f54800b2d2c05480bb072202a45a583bb02aa07cc00285350ab2117c553455988be103455445358776056c0f983750176053401984a50e06070c05d42c5806a00c41624375956e0bbc5e64005817605345a5803f0a220dd429a855f086e1d643ae86ed1b66126c2ac800508be2a9c0198f9900ca2b640218bcd13de2a2a002c7411d8a00141c68551119e130444f455f88e62d3a29acb4b01760e4606b8a4d1eaa023c7e44375829a125c3af874906ea03a40738a4d169e2c7c1c88d350a690dd624b8765087a3c0c5a741f3969602a405d85110a2614546a283bd0f4e10241c1846f07ba0fdc26084871eaa053424b843d0ece29dc01887f300c9055605d814d16961444289851516ba3d3c07481551a8a0ef43d38409070611bc1ee843c82ab02ec0a68b4b01523d3c0f98a7b16ba03a41dd8b55009200c42528703037605e436686eb02b6117c02b8aaf08de282480a815501f604e20f9cb55009202ec5a580a916ba03a47a7814d0776117c557803306e9056e5a580a9077602ec288851514de157c0f9815b16ce2d7453d8f4f01d2117c1fb8aaf070600cc1de8b5500920dd602b86cd14121bac8598f9915bd056e5a580a90abe07cc05d8a6f0776144428a845f02b62cb45958a73154213fc07483f700660e0c1de8b290092015c36684790dd62aec7cc90b315a9056e5a580a908be056c2af81f30c52188434a80bb14de0eec30a80a91696117c05d86ab16b22aac53c80e91c7a0dd43668b3b1ebd1aae0548b4b08be02ec33e86ab09fe3d2453b83f71c7a3ebc7af8a4d0e0b03fc76846ab81522d2c22f80bb06ea260c0748a4d09823ebc53b415b8c52188434a859b0a22164c289803314222aac750867d0c16056a30acb4b0152157c0f986290c421a542cd85110b26144c02186150cfa238c479860715f9185653c8929151d0dd605480bb16961b3403286eb0ece0dd45558a791f3238f456e455f8abe0884111821d16363a8457b455f9662087c10d8b211d422c1a0f9c487017603845a580a9077607cc22f8f97155d07ce5a580a903e6121c05d80e1006218a4310869514de0eec2af8fd7165107ce24380bb0c52188434a8a6f169602a41dd81f30c2a117c5554615817603840188b4b0a22145433e89830d56117c6dd8049154d07ce24380bb01c200c431486210d2a29bc5a580a90776157c0f9867d100634fa0f9c1f316a1157e2888515077a0e0c2608a54890f3d2c05d41f3844602ec07080310a22145c0248ec50d9a1b6437590151ffa003458181f301450dfe5a5845f0151056e4778afd11bd047e0c581ba815302a405d81b70b46164c201811f02b62d9453c83eb0a1636fa0adc0bb023e2d2c28885150b2602a42d1840307060ea44cc814d02b6125c6d98703017603a40e1415b8176053408f8b4b0a2214542c980a90b46100c1c183bd078a0ea404186dd1332144c237815b16da2d545048a9b02a2255c0bc83890931056e2c985a3080618a4310815b04460874162837f0d2a2cbc1f5895512b10dfe2a08af315fe11e41778ab8858b29c42a08a7282b70b14288851702b607c452e42c59c3e2f320adc14d01d2164c2d184031332366c3b2849b02b611e470f8ac882b72d4c53a83eb12a9047e5a585110a2a164c05485a308060e0c1de83c5075202ec4cc8b5914ee2d745a7814d00620384024811f08e6015a08fc223043a2cac2a08b00815302ec5a5803f0c6a188405480d701d2039c5268b1f0096023c6b1815b08ce2d74025803f011e358c7d786290c42047c1bf82c5142e1a543b4415b9e4608d408f8d9e815318d431080a908cd04ee0be8a3c815302a405d813b2166121c7a983dd02b5156602085110abe15442ac87c300c9157e02085110a26236c3e2855f00c9056e7498051009e144428987fb0ff21fb458a8a45141215442a787a0827704ec5a580a9077602ec4cc87070a823cf470f8121058a185433c815b0e0a2b7a0adc3bb0176056c38f8db309362b0c5818045006a0874252471f8e0606ec0bd8ae515823ebc1ee8ed48e0b144c56e8acf156a00d410e804500ae11bc23c87a715b1056e5a583bb017600fc28b851516ce056c0a6804d02061c14016808f15211c1e05d86290152188434a813b1696266470f8121058a185630a8f50858b008401f859b0b4a14442c985170c160b1405581ef1e6a0dfc77b46158ed2056a162c021003e166c2c9860b1e6a03d4162808482b702ec5a58513158e283c6e0846f0f4d04ee5a580a9077602ec4cc803f0c6a144428b85150c42020403f806b02760e0c233811f07ba385475a81f1005a023c0ad8adf0e0a2a420adc6290c421a541dd80bb0ed217f40ad8705151a2a3c544867d0f41056e56e8adb12d21e82054cb4b0c520f1479180a900fe056c47486148b03192439240a98a2214545a583c507060f7479180bb1332144c38f814d015201446a287a7090e1024237843d16b612cc56d443d876e10dc6db8496815302ec38f814d0a2214545a583c507060f744cc80a9169e0edc21e820f045608c45888aff008e2baa054c71f0a2214545a583c507060f7479180bb1332) (ReplayFast.packedGroup 6 0x144027804b0bf63ffc153437f9062136c40e437581e240aa199c22b078214fc2bf4309877a43ca162c16905ba0cca146c03100863ce20fec22705ed056e0bd813f1b2d055650681b88277114422e863a82470b8c5ff411d89b6250a054c00506e218840544115800a0dc423140bb88ea04040c98f3a80bb05640e840599eba0012009c05900ba004a054c63508d5004e009812680cb0d941c540138df21d341c5400580262d2c002845316dd004e05d84f1002501866cd86f91b6901064f486eb0519004e0098b4b000a114c22d86dd0b46164c20180650152018408a8b5d1642010410f8b3080c3164c054806516960014229845b0dba168c201811d02460454020c06100920eb40204123802600145a5859b0b4a144c28b820f161a10e4151820c808302ec02081450e0a1d3c56f90b3158d045608a859b0b26004c054860b0ed101860208b4b000a114c1e180bb16da2d546f18060823b04542cd8593002602a4305876916b904565b080050b2612a42cd80130152182c3478980815300145a580a90d1a3d8a054c065169600141e185110a2604742bd857f0942083c11887a7015202ec020814503863e5c38083ad0dd60452054c04116562c0459e80a8823b004c792411580822bfc7fe8b288153019405d8041028a070a032c013017603a40738b1e80272d2c002845308b61b742d185930026100a030d017158d016e0708f990db63f0a020cb4b000a116c5584013802602ec27b8b608027004c7f580f50a2e14440f78b4b000a116c1e180bb007e18d431b804101d229345548b0115b6012c0478d351faa3e646b18b1316561bc408a82e302ae021411a81fd16b901060098feb16960014229845b0dba0f7405d804115522a6402d8a8102fa019437386df0eba1bfc0dd8061086e44cc2078aa680cb02ec0be8b4b000a116c28988b31d32288c553405b8a2e14440f78b4b000a116c0208a9d1552004c7f58a1108a61b741ee83c3017600fc31a86370096023c69a8fd51ac62a7c5508115008e08440a58de3154e0eb482d404181ea2d2c00280bb007e0104025808f1faa358c07d8f6902f22904067404180263fac07a85170a2207bc5a58005078602ec01f80411b5e016c03280a9156a145c28881ef1696001422d80f5007e0f0c6d780131fd62f7456d859b0b46144c0ab8de3010a107c11a822715a22b6456f840f13fd02a607f817d1ed1019605d8145169600141e18a89150a2a345438a830436378c5458049075a1c1202dc0bb0246016a020c0bb028a013402880650082016e07e8f6915ca2be2020cb4b000a114c22d86dd07ba02ec55f8a83156a0eb409d401381ea145c28881ef169600141e180bb007e166c2d1801300b63f546d78a4d009a014420f804100ca02a455f8a8315722af420782e510d502a67e080ba80cb02ec5268a8d1582060c7d440418b46166c028841f009e010402680bb149a05145a5800508a6144c70b806516022ce45468ac105ca060c7558875071221aa032cb4b000a114c05d84fd075a2c145628b1704221d3a02dc0bb00b613dc05d8013028a145c28881ef1696001422d8aa3023a1bc43968b2b1eea2c0202dcb4b000a004c05d81450a2e14440f7845b15460474378872d00ca016c0748309165501965a58005002602ec0a285170a2207bc22d8aa3023a1bac7d940139696001422d85170a2207bc50880f508a60f0c05d803f155a2aa427e80e9002601340ab8de31b5e02145538aa1041e01241d6814b1a7d004e5a5800508b62a5c53380bb027e2d2c002845b1552114c55684fd01ea1b741ee83c3007e3f546d78a8100a2060c55383ad148500165a580a9000a0f1428880bb036e21ec28a8a150f3e153425b897d14d22612002c15b000a01942a0801280cb0dfc002815b169602a41dd80bb0a221454032821d02aa0fdc1c183bd058a0bbc2a08a9d16022bec55c8aff09fe03f40c2911e858b144428b8b0d03de2bca0aac00502b605541bf800500ca08740ad820f04420dd402d82ef05890dd62a08af4858b144c28b820d050e02ec69a8541153a29c457d8ab9150e061405b81f39a0636d20aac54115e501961bf800502b602a405d8f4f155e150402d80bb16962bcc5328b07050e08641778b4516422b1c0c28d351b6a2a4437c8f670dca2b7c05b8e3d14f5004e5b3821d160500165a580a908be001455580bb1eb6056c0098375169602a45ac80e907761c1456e80651c7a29e2032c00501762d2c1dd8f5b15562d64074815b00260dd43828add00662d9c5a88ec50e06121c01f8ed303762b0c02689ef151e06245a14013890e02ec5a580a9000a2d64074815b06060eec28885130a2a35141de84090706117c26083dd07ee3d6c21b82c50eb21fcc2524005969602a405d83910176001427f815b16960eec0f98375029a144428a815500661b3403289e90dd61d4421d838300fa157c3828f5f00261c3c53b4013969e4054769801315820e3c1778a4488772d2c05480bb09fe0f741fb8a77051b284c0524155817600145a580a908be3d22043c6cd13d23f0a002c15b077607cc0aa80bb000a0f7429a808706ea053418182c51b7619e4146408781522d2c1dd815b03e61454288800507ba117c29a85590706020403e837502aa02ec0a683030b36168c71e8faf015a107c0108087087600cc38284a500ae))) (q (ReplayFast.packedGroup 6 0x1ecc3d5877f1a2618143d082ab110a3c4c41f43e1886616cc00b803d007e1efc3dd877f0d8e180430287250d52153415483352016415c42c82ab10810dce13287f0856f099400d85fd00e601c403a807706e60f8433d86550b0a1b741f282b713050f9625f843319b10f8601d803f06ff09947b8871e86e709944458039007e0ffa15bc55b11a1099613283730de20adc1b986f104ca130423c437384ca193c32a83730982115445386a311410dce1328451056f00e401f83ff08f1099613282b70c7a37ea15bc26509b61bc46fd864710d9099615b82650caa0f3c3d58ce30f661dfc00d85b30bb6005c039807100ea01dc46987f7100233c42ad84610512180a132c6f104c90ade01d803f1ee2099626d87e88037006c3fe4245867a16f428681e1048a148413287a90f661c641b9878484cb0f841f689f10b1d091619e85bd0ed61dcc3a38d6b0e361ec413283e50f51006e315843b002e00ec01f801b109a20d442c8cf70f661d8c731854d09be136c42988551ee2399c42f90a310b5006e21d87cf08761aec122803b007e006c3e18cf70f56338c15b86590cc223847b888c4856f42f441383a106fd006e039807100ea01dc847801b047617942024245803616f415b86951072091444446959172371a122c50d0bca16f411d8707048a1ecc43287630e321e1419e81e10a420dce1f18264856f006c2de8017005e1f04426883510b2213c34a833d19ee078411e82d30f661ec43b187190e461dbc2908e6304be444c17482eb06e6088c0a382b70e5510ee2e4801b0b7a10ec2f186bb0f8a0c746f38e948f8b00e401e87c5066a1e423e2c6bb0bc6179421d85c9003616f43508d570cb219843e2806711951f1601d8039007a00fc3c48f7111251aee32286470f851a5600b803b007e1964330885f1ee221522f1c0170fa510ee00d801708760d243e9443b802e00e401e843b0f12213a21dc62b0bc6172401c803d0bca1a541648de704fe08e4202c3cf1955006e00b8039007a10ec202801b10a2219c41d87c506921aea3e2c62b114216e400b8851007200f480d86bb8f12220200dc039007e441441e8039007e441400d87c506921a5435d47c5802e1fb234ac039007a1e222f1c017007200f442c83490bc5006e00d85b9007200fc882807300e201d403b862b0f8a22dc26a88d08bc71e24444401b807200fc8828477007200f4323801b0bc61eec36386a5066a4164743401b807200fc882803b0cb2198432f86951ee2006c03b839f118e17a483944058876229443b8845007a33e446e85b90a1a1012123c2471ead200e11f91288fdb137c429479f8676184a35dc4df11051a5601c803f114e441434a443b8d761d9c00b843b10ba1e7c4e882450f5619644488ce3217a20ac373c3a10dcd10ee315843b0f8a229c45086a3093a11e221dc43b11151f162608dd68ecf18fc32388788d771aec32286470ece1f0e315886e8d7700ec01f86bb1ee219ac18a88c9143e134c46a46bb8d42005c00c807500ce171c428864f048a3c54440820d0ee9178e00b8039007e424c35d88510bc6441442947a186923942202c01710ba179401c803f1e261754448823f0692394419c8d690e6e12dc3c283cb08091e7e67b88768ecf2374452864d0ecd1e7609b82f68ed321241dd88408ecf00f401f85cd0a611d9612590448a6b00f401f85348ebb1ea468b85208e9f130c6ec474983ee3752392c6451bf91c7e26d84cf11811c1e67b86a506762192378c03b007e110c24e84688dcf136c46446a38c8200ec01f8465096e130c45484db0b721a8c44d84df0f66110c44c877b08d23c6430e88a32236122236ec039007e2e7466683e919b51b6e0f090288d57155446c469589be22ea21dc039007e441421d468f8c7e0b941718e1c8cf701cc01d803f00ee1194777846a802f01cc038807500ee005a315c03d007e19542e185308c2b064c5d24587807600fc30e862b08d5157e31c84688ab330a473a8c148a6b193471c44e98866325a273c0cd1ffe404a272c25d106d126e44483bb11290e8e04480d91d5a02da1c8c4db107d0e262fd8ce1041638bc6c6437f89b6231200bc37f07220e240428017074511e626d889a8747033400d847904160e8c20e44878a1a35ac3898dec88f3404c2d58d8c802f0dfc1c880cd071202147d3801708f234321c8c37f0712021401d8487072204dc870843a87230e240428dff0721121e1c480851bfe0e441c480851bfe22f41bf8f29099a235a23cc3a102e911de26f886888c718b4105868d05ed10ee26784df116110e673183371b950e461c884db09b222f21c8c8cd09be22b21bfc389010a37fc1bf84e310190dfe21c8dff0712021400b8fa706fe20c426784df1046206421d8391102d114601d803f093a119221dcd83105220bc33b803b007e3dc424e8443105a11a42448655070a2054413911906721d6c6f044399bfe0e24042837f087620c42678439104510ee6ff8389010a0dfc27184d10872235a1bfc37f09c6137446644398712021401d879c8777194483f439182de368a1c7c34b05a60ce42c343899bfe012c0288389072222fc1c78d14872337fc1c4804f00960134270839110610e3e027804b0b56167c1534389809e012c0268389224e0e3c1c8c29d05ee0d640d9438f871e207c272881a871f139c27488ae8713) (q (ReplayFast.packedGroup 6 0x6845db451f831a062c5ea44e5867a24fa25fc6c70e660b4c7738589064505ce338813702e5126e69b813a890f30940c78bde88f31e2c3004477829a052c34144519c0610748048ecc8877036c0c086e90dd61b7c3808e99099a047a202c0151d5235d21f1c0151a8e363a1ddc08f1f8d0e8623d8dc0810f00c4043439182f6049a1c5c6e50e9a02e4008838a86e70ecc01b80e902961b32174c03101b21b2a12cc07d00f6160a091c2f71cba0bea05ec0e11f8501de1d983b9198901d61868f6f025501c619b823d05a6078432485bb0f661ec43d587630e321c8c689852104be444c17482eb064a0ed410f81470e09019e012802902e900fe2e9827b0502075c0f8403d802a02146d782350d2100ee0a48475033a125c6e18792801f0a44772800f017900e600a804d1b99006e2f4856f0c0d006601b83e907661cfa00bc07117c1005600d83a100ce005c01d803d06e61afc03b801900720054430885b0b660f8c42f865b18161a3c6374019807a00fc29790210a59005603b801900ea005c00d86bf041a01c400a407780361afc0918019007e01d403b857f0b060e441dd407199860a4463f403980361afc1b9812300720f8c478854f11c1005600a8071002e09640698bd3003201d400b801b0d7e083400a807104b2034c1d0803b007a2efc5dc8b9f05160b941718bc5179e0d4c5e543e39c96006a1ddc665136241da1c8c03d007e01d403b85350b9e160c296437382461ff212dc5ab080109662fb801a848f16cc84b41238d7a006a039cc87171a097462c403980721aaa033c01b00ce1fc42658f1f0fd1006e00d880c80cf1d3c1dd87f7002e01cc038807500ee234c400801b1e12019c47a865319f6156c736833510fe1e94425410f8ba6352a033cd4b0986161c4d840398ab61544476402f8b8a183200dc067005e0adc00d8800805f1f3c2f1802f021e048c0338039047616ec0f083e30809048e43b82ab106d043e3ec8071005e005c03a82cf003600ec01e810f108e31645fa82e3062a320a087c02f00ce00e4038801700ea0b3c01e8cac80730eec3fb401b80ce048c1a0801b0ba6091a00dc01b00ce048c1a08075005e01dc1dd86790b0a19642f185e5002e01c4167810f0fee00e401e86410b62156c62b8f0b1716321416f84e4821f01c4017801700ea0b3c03383bb0bc600f446e8877108a07840878c55069a20aa00dc06702460d0403a802f00ee0eec33c85850bc600e401e803f05520dcc00d88dd10ee21140f0810f10560d3439882591705043e01786e68037019c154837302460d0403a802f00ee0eec33c85850bc6006c00b82ab0ed220dc12d834d1026043c1c8425b8ab6190432c803d007e409c39882df18c9048e03a802f00ee019c1dd86790b0a19642f1801b007600f412d812305520aac1b98769107220dc320855b06920f8474e82df05c22fc212dc02f0ff9048e03383bb04b60d0c3fb8075005e01dc03383bb0cf2161432c85e30bca00ec32085b10ab63ba43018f0b06921e3c43287470246147a12dc02f0bc6006c00b807100ea0b3c12d8769222a20e212dc075005e01dc03383bb0cf216142f1801b04b6126c43783490491096e01e855b1dd2315c1a481e110c900be01780678036201a017c02f00ce178c00d803907c6096c12b8b8f068211440f0843b093511462f1803910ca10ee1a48b9084b7019c01783e30bc608ec01c803d170a318c12d8341080a21941a48c66880b00f463183410776178c2f287f70fc210141a482d31b520f8432586570e4110162f187e1217620021f1c039007a0952017c067005e0e8419b87e100ce00bc1d083350bc6005c0388039002a00f420283e319ca40bc1a6843b05ca31645c283591876051469e86ff0de636d460c82ef18a20a445dd81a9019d10ee01d8039007a2fcc12e8b78880b00ec01e82df05c22fca1f1c03b007a317c1728bfa874301cc038807500ee264a017c01b074200bc31588e487c30b4c751402f80360e8443e87c70bc6019c11d803b007200bc01e81e11bda1c5c3a385211cc60ed41f08c5917e62e141a9835718be319c61d814704460d3487643e1807a318a1d0c6110bc61794033823b0776006c1a083a110de126c1a48eff05a61cdc751871d0cb2197c14988e10e9223621d0c5e30bca019c11d8341007200f401f85bb07c20e843ec81e1090e2e141f18c6887c3019c2f185e50476171401c803f220a11dc2dd8039007e121c1e584008743178c11d85e510ce22046f683491b521c4a033c01b00ce184401c803d0f2221221bfc5c50c9633b2033c01b06fe21242e483a100ce23da1d0c01b007200f41d0878911290e8632c83350bc6006c75182d310f90dfe1a185c5066a178c2f28837068220e41a4823f05a633bc75187370cb2197c38e88471ba6210a1b9c34320ad048e16f8122856f192c7364289867209961a4880280370a243d58ce304ca006c00b803b007e133c42b84db09c623044118f710742260c85f8886851300fc01d828900360adc25b8e33219e18fc1bf803d114e33e4470428986e6101414487b30ece37f2144c01b00720dcc2198405173200fc66483e3007a31ac5af85db056e12dc1f085b3002e1dfc3c286010c0a153428d900b11c221641448460880b0dcc00d85db056e12dc26984330b66005c01d803f1ee221544368647219e) (ReplayFast.packedGroup 6 0x2e9a223c447032e1852223cbab033a30321f7c3ad081a14821e2c3c507de2e6c1f38b9687df0fa41f58cca878b33245cc83ed19b10e365e3840f1925095e208840d17b1095610d821f18b1001e1d9800680e701cc12a825686ef1f8c19d880a86d7155478e43338b6a1dfc35a83ef21f2180218bc243061b14442e785ac85e70dac35d42d9847a1e7a038c7b30ec601c473142b78b7e44aa158c3650e821d141bb838c8237050407e82e1023500061f383b301ca10dc3ac87570e8a27a40008fa284d309a40ebc1d703d907661db8962825f008409980ce813f01fc8664019862e027c26184a9078a006434b83550a15027e04f852b1d86118a04fc52b025e0adc325869b1cc219ac18a88730fda12bc256801903b20ccc15882b7062e357c33583150c9621cc0ec854d1cc212b425787ed068204bc34d86ad089a111c1688e4b013e0bdc16c86a91616069c14e42d98a560c5c19a812f056e0b6418687d285b328e44f989df13fa1e94519409f85b218dc11582f30afe14f404f87e8888f0c54335844685630c543358e61025e192c34d8485089a0ac4223c89713da18ea158c2b7062e19ac18a864b10e6076472582d1088e15341a0812f0c7224944ce894d131e170415846398a5624d42658932890b19ac325887300320adc18a81d91cc212b425787ed0a5604bc34d83338d5e16442c985970d8634ec2358639112e0ccc11580850fe237aa223c3150cd614ac15b81d9090a1adc22387d8890b1adc32588730a9a19ac295812f0b8212143e98a490fee136c52344858a560c5c1a082f48103020409087c088cf136c4b74447899e132c4f243c58c96130c25484468033357c097864b0ffa3c0400c8029062a0f1426184a9143e119c333848502410f167258d5f0ffa0f141b483090a5628ec20d85910d3244323e3c0f10109118e23187c713921374525454b8b22152a3fec6991c491fde16982b08fe303bc07883608fdb013402782f68fd33cac0da81af01de02123f0c04f045602123ecc4db13c11f4e26784db14011f1e27189c08e4f138c7c3472189b61c4e26f895e8d0b10cc21389668a3726044a9842912c10c5e325831710e5097612e851b0f890c5e389864b19da164468c812f046a0c5c2bf866720e21f1a18bc713056e04bc18b85bb80fa020c167456d985a30d42ff8c3888c7134426784cb13850e8e12e83a286ff13dc27a8cd6862f3464097864b1cc219ac18a88731c4215b40268462861b1a141bf812f056e192c335831510e615340ec8e5b061a16ec2db8a2e861b0c3426d8a2a861b0ac426d8316856308f419b867903c210e439085810a6a0ac46898147064a0c3439386eb1d611f1e18a856c8d0b1f1c4a041d98a2238942e5864b0d361a4c683844d08a61a1483b81d90a611a662298e6086ff0adc4ee82b706fe13344ed437f899e1ee44ef43178d3228a2097c5c506fe192c34d8e610cd60c544398317078e0bf4091804d1ba204bc34a802f0b36351c250813888c70bdc231822b0afd04be33583151c42192c4398e6106fe0c5c00a8dcf1616048c166812f007900560e281c700291f3e6308c9f05c62ff23e2cec313d6138c26784db1352279c79489e28f370cd467d47978a9e398a238c65d0ef21dbc3cb853708e219fa16ec79b0f8a0c6c1a08cfb224228142658a0282d30b740b4832c8f8b37941a087c50f9d15b62b6835a8f9f3c4c1a08ceb0f36194c3588925131e26744d08d770b763bca3e3c3410f8b192c7348cec8b5736342d5868f040a404a3e1c54d03ee1e623a6c74d16151f06874846687bf16d43bf83df0f091e460728fc2897f0ce425f456d8c96341c349801106b90dfe1bf85c50cce15b46a483531a0d1e2e0a78f788e8f3b0c2678747132d1e26112906e8e8f1d1c3c3c4cf0ee713344b647478e8e1dc626584cf12f51da615584388ecf04ac3a7cd031f6d1d3644786948e931a5430647478cea17cc8388d6f04121c1435583db1be11c1633a85f320e21c12063c13719c2082c2fa830107361b9c06390ae8e7f071c0e280848e630aac826467b8242009c0f6436f8cf60dba366ccfd0d9a33d2384c6470e1109862db82608e5715c46c047258396142238fc6690c9a27e238dc68d06c51c5e2548e348e270c541ad4709806a00cc19c90c284c300c401a82608af3003400180df1c8a02e200ac0150af11c1e00a8a4e8e0b005479046f1802a4342373c0151d511b7600a8dae8d9b005471846bb802a3a42355c0151be51aa600a8e008587005416146a3802a1e1a34ac0151b291a3e00a8d7287af00541eb467b802a35f2332c0151a5d198600a8d28805b00540164085802a021218cc0150631195e34f81708c7b050c5664257971e095c631462b802a42da311cd1b0336062460b412582820492308c41109de067421b8ce71f6d00ee1db803a80830384020415b8202056a2c0c5bb0b01178e34f8e36887308f421c458f82a641222a9c5bf0aa5162628b8a6c84230844384452d8c8214b2032c3ab00c90dd614c83748893112485640b781b202da225c2d90895161e0d28f2c8adf172c83245358c921dc2297c6591d3914b632c9026889f00dc7b640198c46113a008c015078e08d44ea400b9f2a13dc6d8811e800f0fa400586d9014a001c00880188a43067409e80fd08f60e2c7a3403b89e600ea28fc51f188a))))) (q (q (q (ReplayFast.packedGroup 6 0x2206265897a88cf133c23343fd908219042ca85a707f921fe4c3892d130a2514144893490d7282c51847d399b230946698ccb081a1f4a42dc86b10b521f61e3903b0af521b61e388e6909b21ec4364257909a095c481487b84ae44b243cc0df01d62f1a43bc0e7105121d6260850690e72f1c0d08c8890db26fc4de8a211375038e07180e5192d1fa666683e917391a760a2814b17f51486436869d0aae14843f4469d8d3a10a466d441f86120da420f486f90023e5c427486d989e1484624486b84aa32a2418cc1b146e2fd22e7c5cf106121a6048832902d91fa63f48c4890cf17fc6644865967a31b22d6c5d504d616b236bc6d7017921864d789a5067626b242fc45b07fd217603988f880b72e746058c4f00b630e242dcca9193a336c66a8ccd184e0504075844e8f3f309c60d85ff18451b663cf86d8903f167c2c880f3103e3902091c31502452136624884d186921661f28487890e30da01ec0f500790f96488890107ca241a42bd037201608b433d4185830a30ac60b81911889215622e864090a72e345ce85ff1731048e6ff8122830b214c61981851821214e0bf8e28909f213c5fa4851920e12e4480484f981617fc603484d9052301a425ccd9193617fc66f48498b26443488e427384e64142423c42b19b113a607f805b09d23da2325c0f10079056e6248c2302b630d222ccd27187d113622c8455089a114c325863a88b302a422c484588021322421c3d31c0d096e2cc825a9083164c2d183fc903f114c766453d849e05a429e47f79e6e38b417c44298fee207c21489b88c4700dc018862290270eb41dc8c908433204c10c8c53043a320241fca21138920f62e7903a907708d43e34839926a261419c8944906f267c4a48339127520d64808433120d20c601181f08507164c2d28282901b165c72147d98b22429a397c55b0aaa28b2342c5fd0e5d146e3ec880c885717f428d86850856253a397c9890e5d116622c83fe8c83057470843e385ae0f8a2d8c23d1e8903462d886408137144c03d822b01a203542fa809a8c8319047888f16905f195476b482d9792329461781970aad20ae4d3833913550dbe1b7802c905312446a08f98904f051c76848238c8e449240ec14b1b311ff6024804700862ef2223c7fd103901de2238077199e0eac663480d901a2f8c0a08bea903f1fdc4db48138432204a311c623170d1ff607387fc903b1ff407580e316fd157602087008aaf20744e68555139501de1d68076888f15742b0855714b505ee0bd8446903b156c4e741238ce2048a21ac435086226da009c47b0202004a40dc5830af608c4840481981d20ee469f479f81ce1e7a36cc6d90f3d1f660a287d8902b04fc85481b88e8303fc7b446d981d61d0210cc2210432087c40b8c5c8c472e542ff8b928147010c0448031094a188c36c82ab014505f640a817c9027204c40bc20f1e8618e240ac3b307723232409c21b0446315a311c2e90dbe3a9a113c04f044e02120c1c62317aa31140c18c208a4317f429087598eb2260a406c147028a04f46094807964a2c8c31d480381d2325a3e3c04b0f8d05f664a83b5191505ee0bd817d031206145d148019002336c1d88cd090030ee41d68cd48ffb1ff407080e917111ff65be80e518791fde219842b13691fa65ed818318451f660a5813f17c91f4e23d874a8f83012c07680848f4b330427e8cbc8f3f3a6c5d88bc28eb3155452845218a42156c51247458b6618fc535430f843e0c3a2ebc5230bad0c3e0a38ed9061d026e126809b05411d0606e8bb48d6b01441de80848d471464184412981fa04a231ec0450c791a76613818317c1199e6058665184d0dce37583728c9b173c3268d0480c301843334699830e1996258846f0c671e4c30fce7f1d7516a61df848108c7055c25842a38c66189c17d406196c616a4151869d0c4e169c2ce861f09d613cc2318a3b16d605e420d84212132058422b845300a203bc0d38ec915662d345528085007a2b2c1d9820f164a011409e80eb00c10a8e5b1869b09d60a8c2d484c907ba11bc2798b6b0902114c5ab8b4d081a1d2a151c6b50c62189c7ee8b6309d6124c24683bf0b5214ac38382a30d4607f2151c4eb16c616a43188627091a14ac151833506b61ad43188627091a124c1888706854718c4313848d16c613ac2d4852b05462d222d4c4ef16e114ae2d385950d3613242298e4085472d8c27786310c4e123424986650d6a11bc2d4859d0b2a1c1c107874116e22b2c5a08ff108ae01141ab8a9505462acc3068b2501be104414789f5006604f407e852a8ccb169c2ce841b0726108435a86990c6619923a0cb7115962b8c5a0804502020d5c592835508a6115c0758b35169a2a940a083b31c151ad6318862702a6058424646998b4e167434c84208ccb03bc6ac86651ae91a662758d608ccf2d8c27b8af08c97164c2d1840080cb103c7ed8ee100c9109e07286cb094a1b7c36c8fb7084e029231cc6390c9608841098c768c9718e46388217190118e610a8223043e31ca30acc790426320a2e0c2e105ca316a2bfc22320e9156609e8f771b6914f6724802c8a5710d4705452193a210cc2158a26891f19cc247450b8ab62762242cce1204638ac015903488730b4c19b8439218214d20becc0f1852060c5d6417b82f606540bf8191174905ee2ac817d02f6) (q (ReplayFast.packedGroup 6 0x28fc2ae44d7909e1a6422c44bb900212ea158c801109e051401983dd09320fdc43384d7192e224464e8c9301d213dc158906289af0f7407384d719b6335427b840d1aa5135e1ee82210bfe3db466844999002213c0a2803310a6111c26b84bb192e224427b849889af336c66a84f71f3d12ee11085ff10623342235c6ff0e021bcc4f48fa1024d0ff642783fd01ce200a1fec79f08de21a444d43c59fbe0ed466d4155827e04040aa8126817b199c3c9843301790e463c988eb1f85095e0808390814f2084412409d9b921072047c6d71a7900e62fe80390a26144489884a10af500e62fe80390942135c12b83c7078a110c425808f0cae428471f82591cca19cc32a8855114211ac0898eb90a4605b404e827f0689023e2fe80390942135c12b83c7078a428412c8673014e0ff404740a78bfa135c250803904ae428471f8e6501de0f1c1e28443109621ac053895b0b521074423408f811e2152053c46f12b6029a1e2ce251c7e161212bc4d7007217f439080390942135c251844310be17f431384830b52152c444884307fa3a9436c887b04ae25844b584bb0789189e01c86f087fb117422d83fd0c4e19cc3a785cd0af5217e26b84a1007217f422184a310be120c2d4854b10de1c8443f486f87fe116c221886b06160d8242fc03909ae17f4378872188861c841b086731d8d1bc60c289070de2356a390c06706c2195418540c3907a030a26bc03909ae1c84425c0f321411c8644584d70072217a360c68516e9135e25087210b52120c01c884b21421b04077841d10f6240c4b684d712c1212e25087210b5200e44258459088e13c44c18907031a387c437856319851c8601c888b214203bc3cf884b0e42227e0ce819f17a9222e22c884b09e200e44458906912f399c35f855c9117061c3cf48899f5e10740d6454b8d36389432986af021a34e42a5857a90ff256c1e283e49087210c243485f90961164278885f021639ea42fc869120d209641281c082531bcc09444879cca121c2bd46f78dee2f8242ccdb9030a030a243c22b1add029e42c83dd090e217c5cd8c9b014e2f7a434c459030215b242fcc090f26309242dc6e705f5214626884e112c120f626884e3130d1d3e22d86410ce621f2398c90f12221c84510890a8e43241c378c8510976357c488411f81b6047a003c0e5000d002e074800a8a571404295466781c2370230cc5b70e610e4609f839085d3010c17441fd862207f2094c13d025111260ac907887b30f64224408781c2021a1c7c647071d16b633986f08abb244c48184d5120d12466448199185909ae1358af0878b31340c08c3684d706040c68ad68187244c2678906812718ec089886880cf22840b84041812616b201cc06700720d5470f8d2b035d00e603383550bfa019c24f84430072012c0b18041061608dc712886b010a030c0d6c95b108d010601c8f1f109611640208f8310be0cfc2788787019a21fa020c84f08b205e42238853105212442b68701035201041f5889681531a145ce8c4f1816157430c403980ce0d5436c80390362228c054844300ce17f408881ad06161954712886b011e18ea0d6c09102f2116442784910e021bac80a80fb045205d2047c95b16e100e636c8067093e03e46e481b30072083c11b8459109613c443740678bfa0f1424f84a10cce116c22e806701e61d3c04781a71f063ebc692826b1c720f74444888b0ce611fc390885a80cf199c22e845b078a128424f80670bfa2224339847f090606b404780ed1f063ebc6928279107a0f7443e885b8d0a216a444c66708ba116c1fe886512b62dc45b7864090cb1a6c6de8640835b120c0d6438387061e1a058cd5f068602c242fcd5f1f5d20c60248d9c8fa7227c6048865194d0f16333883108ba116c42f83c512b62dc45b7864108fe120c3e9485f8cce117434d86af1b7a16442cb86c30c8211fc20d87869063217c333c06702f2128c24f84a106c2199c418895b108e30241c18665034e3092418c6671e3e127c22183690f0d199e1b08f1f0942127c251844302f221ac3a781a70bfa22243c388310bfe437c2bd86668e9f04dc03381b486d3194c71286af08d60da42c88309083502f647580bc8707107424081b480cf019c0d2836080cf019c0888d5880cf1d3c34d86531abe389435785910b26165c1c1842500cd0e0e221847f0612190423540678e9e194c35785930d36019c320866f0f0d019e24f874f1c4a357c329844308d60e0c1a080668e9f128c69684a1102e102424f84a3088605e42fe846f1132068c86f874f12b621ac2bd88a58d0a199a40bcf1f0f0d1d3e5cd8c0917be30943a787928433205c10c48a3890606ca450c69f1c9d227e24881b902962fe2001c00317ad226e3c986f30dfe1242053c6f50df227a437280a7055602da44cc13703651e1e3c3898709be258244bcc07202e308a433cccd10ce323a40ec0e7043e207244ac0e91ed1224e2b68f99109d21de6248c0710ee30d2409c4fd166d126640984989123325c447c40d192516b62d68d2291170f4c7f24889980e28dc611456587721592435c6551a151c862c2857b00f608ac76f80d289b31c844bd84d912d91cbe397886a910f3a947ac8faf1f060f4c86b456b861215ac3d348859f5e36847c1482f8b22166414f41eb83d620ba43fc9850b6621fa441c467130e) (ReplayFast.packedGroup 6 0x9cc40b834106ae17f422b845301563824733809d01e202a4711805a8153019c1a185fd0072205c1ab834108ae02ac2298e09013a0dd402583d90192101202dc4a10d0a016c3f480a8813b399c25184a1093e107404e848102e205ec45240ab88a6194c22184a1093e21b4158900c81531a1466d40778096192a033c03906a60d5c24f84a30152019c03b804b0fe21aa4711895b0992313466c8cc1186e05fc41a40778992256c6268cc117be06241f24067815200e403b84a10946127c1ab835307ba019c02587f110760b0c3548e671bee3e0c711810d017a2162033c0770bfa128403388431cce02a401c8357092a147c3984067815200e403b84a10886127c1ab845308aa0f4c20485fd08de1074210851f1c9a120423f859110da40ec033855701cd02a601c80770942128c24f835706a617f404e80c910761f1c0558e67045a02a426480f912b6337c05f875908ba116c42b40a980ee00e424f84a306ae027441d8e67019202ac25083d32222106c24080a9035d01de03b84c9035901de24f803900ee012c06987af09461aa2069c03906a60d5c03b87f100960f7425084a30d52089c41d8b1901a643fc6fb9111012e120c2a380bd021b1a1402d40f99ab613bc2788c4880ef127c01c835700ee06cc78f81830ab901de01c8f1f06ae01dc01c8157009a0b0c241835703623fac1a2869f0652215422640e7984e313c37b8c38815337dc1ee81791a5a02a205fcb9b19823134070818d0fa502f6241845d0c8212846fb86c080c3065c5d9403980c244c42fe803900c2114c31085930a26128443e409385c63162030c03908a6110c2508455012601842fe8355017a428471f82591cca19cc11084c908aa4284295863b00d2212c229881f04b617341f140bd80c20f1c0498161038e1f841aa879c81633774145828f1781029e6418c1b0ab22fd204dc09b014e06440ca8ba8814f2ebc0cd8c1081372f54610818f1865024e04d84a100c200e42fe80a708aa114c05e80930ce60e0a049c0390bfa0184250809b014e115422980bd0886115c237809302f202c205ec70f206601ec13c82770a623992058c4551142114c04883dd022205d482f880701f6042c5528acb16c62bc45a680e717ae011409f83b30dea1be43a18d9b06f2083c28c8e64814f026c03085fd0e42029c03083c70072128422984550bfa02c440d84c88163029c01c8443094201842fe8673026e13242298455078e08842c2830b04060bda053c03908a6110c22a809b00c212842fe84c7070619cc4508407014e420c2ea8344814f16542d38400813717f403083c70072026c6bd84a1096e125422a8453014e3ebc058847f090619cc20e817b10362132058c5fd00c20f1c01c809b014e114c22184550942132405882212205029e01c85fd00c2026c2638361061633e443182770689026e01c84530946110c22a8d7b00c20f1c22b85fd04d6026c1858ec70ce608842258863014e02f41ce8d6f1d02013c3f0868f06de02fc07c40bd88de06142148112814f114c2038ecf19f20d14838840103d20f5a04dc26b0072114c251844308aa35ec03083c70942115c2fe846f021a029c339839104421a6c3568585090e026c0bd80bc814f111c1e385fd08de160c107815b030a146c22383c702fa086421a80a6872304342648038817b05f4214887701790e0e2bd85cd10f9043601c83dd04d6115c28d846f030a0432158c673044109ae01c84550886115c1588a7f15c62bc41358ab301c220a2110c69b0d5a0d0c3a9863a8433044c219810c82fb2fb43328c16817b306c6168b8d17ea02f464b4155811a002a086c447022604340dc86ff0e021bcc4f4815517d211ac5bc41558f2630443c88b7a8227111c6118c4902aa30d2049c091012504365f68b8118560e4460b40938cae044c0b740778a3e1572030c061026e0184250879f044200e2030c03908ae110c22a806102fa120c03b8faf1096043432b8092821b213c22c81450ada21a4449843b106a2f6a03bc03908ae213c250817d0b52120c22984a3088611540308219214238fc06b80ef0a560d5420e810d1a72162431c85490ffa3f2c805807700ce15b421580ff104e20b210cc8530072115c427817d0886115403084a1088e086432b82b19d6e0d8210cc459028a00cc2d4856d10d220d415884e882fb00e422b84530886115403084a102fa3ebc425845907fa40cc32b8f41012611fc339841d0a4105f601c84a100c21e7c22b84530946127c22a846f10a6188c022884f027a135c85080d701de0d5444f87930df21bcc37282190d9605f421a8bdb016e0a3c65e42b18976336a030c061026e00e41c184a100c216a422b848308fa11bc425845908aa019c43482b0870700e403084570942114c2d483dd08de101c3d683c502f20ed40d181a707050f1601c8453080e1eb406143b589321162030c79f094200e41e28061044305e424f84a308ae1994427406180720fdc25084b7092a11bc4258459030e01844c184c7138e225c41f406188b2061c09f804500c213dc7718c9719b6332436c8221076a00dc6cd86f90f26115c42743c58f3e0114250803908de214c018852302f2115424f84a308a6115c26b884f027a1e4c07188670df21bcc1e2835504310f161e286ca8a4700e43cf849f0946114c22b84070f5a135c85080ef113e))) (q (ReplayFast.packedGroup 6 0x242bc40af81ca184202cc3af0c7900462df82d8800b004402c800506e22102008c115000a166c2c980af0022181c14181ee8023004409c41ef8022432400885130a221cbc5178afd146904e62cd85110b26144c4eb821a822b01645b740af822a01662cd80590096168c02884251526410c3f34059861e02bc13f8059002218a42cd85a30c6a182436283c10912106c51d40af88ae04e42c9862119da09fc1ab80ae827307bc09c80af04fe3a841ab825c83df0dcc13f4139815e09fc288851703de0d5c18d859b0b26181c09c431b84fe0cc4008859b0b4a18bc4eb83fa85f71ac42bd427f80b20044314859b0b2609fc30586c522620c6c4e88b73099e294a057c05905f60dcc2cd85930c0e02ba1b9c01109310cc602c84c885f701642cd85930c1a02be00880af16c213dc577413996e6004400283710a22144c4fd8373140d01662cd80590022164c09c89d70cc504e62cd85930c1a04e213fc0110b3614442c98513043718342bd413980221444289857b1e7d016609c8e1f00b104e609c85090c5218dc1f38b2704360d6417d421b8b36004428885930a26183410d857b04fd04e61d38e1f08020e9c31a850902a618a41e48fc51f06008419881cb0272122452b830e8793166c00885110a2e13b4818835903de112a1d3c5090c6a18a4246840100b20f240e58159074d0f262608e84874f004400283710b3614442898515206215ec27682c305720f247ac8331074d13b62d285931e9a086a200c50907cf0d541ab821a861f00442cd85930cc5086e008859b0a22164c289860d0af62da2008c011043621c2141c3e716c1086e008806b003e086c1aa85410fba04841b9401189da086c314862105060c3c0088690861f13b414186290b3618dc2c986210d2218346c4428384360d64187421b862a21c427684af043618a431083150d2213b41e3851a84bb0a0c0028511167e2dcc53e825d16110dce59f8ab105ca2c22187c68d1e4a44c42a0800506e214444fd898a84ff148c13f421b9a02086c38d84ec8437086c002837110821464424421b89da115c18a86290c421a44276837304360c3c28c8019000a0dc42d185931fd62112187c4ed062a0c3c1b9c59b0a22164c2898ea1046218344ca421b862a13b420085130a2a128450e8521000a2bbc5b08b0915622b84599821b06e63dea200c315061f19e431486350c6e18844038ab11666297c187427f8b4a164c13f800506e2144420045218a4234d455b45238a2e09e2290c04900862a2a28dc69513ed146625484ed8c5218844fc440193f629843e242bd9d82183a110c4c90baa10020c4c2bd0c2905fe110818902fe2eba167c0f7059d13a63ec827b101a34c40f843f587ea175a195c2f706560832273d0310c1e17a47ce445988b232a20f6c02303d9135e375811a897701ec03f8ba08933275c02c43fb80b20fea245c0f32111121e593827b0516033c2e787a282d714f40b5802c8907110c7c08707091911f632c8e8b0d0511ae09b86770452443c215403f9a3200fa22ec033006e301222cc2e318dd113633b885a8897432452f87e4888f0b8c60c42978bca0a5a21dc0b1191231d41488bc6814f12846ed406599262f1c64780651859024e053809317e910d629f8e1880eb19f403a442d8cfa3ef2215c48b00a21aea1ffc3ff209e221451f4003808a1bfc38186f300061292214c677026e3a3c6ac440b8b822fbc16f8bf6880f0edc02b440188be1002202cd9b0df20492201c23d20cd024e0498c8287fb008c1c840958bda3e0c6c98094813b19d42a28f9b073202721f2c5bf0bcd09b62e3840283b7076c102826d1a1e0a721f1c55b0871098e2db82ab0476098a068c55b01a10f6676683ff0f4e380a1ebc63f0cfd0f1624a8508870f17642aa906d0a6e07dc1c284e68483196484941fb8a1e16cc31f85550cb644943a287b30f621dec3bf876f20da14dc3008ff50cfe084c1c3842d0816053c36987850e2208fc12081fa876b1ecc3bf877b0cbe14dc20690ee873b3b0c44143918b9a0e0432a90348707156c731437f996e11d460f43798796363200ac66b062a1a4c34b87ed0c4a15dc00a874c86df0b0485c43698aaa1d121a0c63f224a1ecc3d8877b0ede155436784730cfd0ca632386d48627256c64d430b81b23e3a15ec215043e31d2117c22f05ed0ac618481eb0d6909e611781ec844f089c13c428f8d3620343ec8e6b1caa1e8a145c3170486150a113c37f044d09e61bf8c4a84e715d42b9808484d7022c0468b7684330864430425b828605245f3422789e63122110cc2b176e0654622421990560cdc19e89b2841303f479d41e98c8e0b4c36441ad929624f419b89228323247c4a3418f8c3a3fba0c2c5b30b6e248a0c1c9a309ca24920bec93913360ce44a3415b84160bda089c34b069a249a088c31306220212086c33b067a24c2073ccdd09da13c462540d39212243c2a8890a817f165c2cf860c815f1d5486440959f0602bc04a8420817b171435740ab8bda00ba054c3c70c150276104802c80cf311427b8cbc80b717bc0608e56807300e402d85fd06a60d5c4fb85110a2617f457790c916c213dc3ac405b8072019c1a083570946127c40b85fd0152115c22980ab00b6382415e87c7013902a66af86530886127c35783690b22165c432847f0835016e03380391abe) (q (ReplayFast.packedGroup 6 0x74a0e4c231050a316204bc091193212740488c990a02325c0008c1b08ae2fd404b8bc71f5a13ac61f80e902361d046164097987e025c616800102db306c0f38360812f05140aa40918002306c24a8509012211bc2398c931c3e000460d8e71185a325c1db8b2517ea052407f8097171a10045e388790822065c085ce990dc61bb408c40978066000460d8e71185a325c0a980e30a2605e40e481a700a62f1c2088e991f721b8c64784a5041e1ad2048c0011836013424a8509192e07b470f810b1ce2068c0488b8d03c603bc04b9005200e161c0b684e104963b7470241e389d62f1c20881e283db000460d8e1f185a325c1db84eb01422fd20b7c563060a3c2a048c10b0122068c0b741e383c621cc7db41e397ea05241db815182a21b8a000c001192d064e22b8506800300040c9419d88be323a000c0010a0e115c2844193800230fc074813f023613ac082cfb117e900062758c97000230b408081050a0232640c98475076e3cea0a8cdb3092d041664d800100b312cc6164001992e00046478059178e21e40828151033a2fd428183ef19261274715419d820a00040ce8c8e82a304140008c8f02a22fd40cec45b0a0505460828c9b192e01645e38001191e2c9409e80fd03da2e3486283f107f2108420e85030b420ef41b3826c820b01645e38001191e325c275850108be32645fa819d08ea0edc1044059992e13ac59284991fe22e34204910b01c62fd409e80fd00b2324c1d68151020a326a0a8c3eb086e3bf408c4105992e016464983ad22162fd407e84eb0a02326423d8f3b00bf067c6444059834a161c077910b17ea03f409e8b2509322e340718ff10bf605440008c8f192e01142758367082e01641848ddf062e017c28081711932113423a8407057a0fd42938c9d043a316202fc0e3192e140c87381610e0e0464107856b0dde366c1dc8c9c80b3130487383d904fd00060828bf5027a325c0f184eb164a08dc02f8499171a038c0008c9b0a02016464c405f992e04145fa813d046e078c1d98037008a13ac43c84372096017c3ab423788123fc411ac411178d07b67598fe2820b325c0f183b309d604145e38879033a104441941e387ba0fa40e9d0c51719041608281a51cf100d601a8c9c837342ac64d811b036e34ac5fa81450372326427d81bd0e0636cc0f1846f092e0edc64b41b9964a06e407080db171a2f1c1fd81a903a506e60f6846f215634ac5fa8145023606e437f86f30f26306c85582ef193613c408d82ed1aea127448341eda156079c0e9cc1b03a642aa0f3c2ef1f5a322463a8bc703cb0a74148844083c714141ce41d39a562fd408d8db50c3e2fd20e1cc8705ca13a413c8c5882a32c9401883fb1719046e0c68c88814303fc3b040878236321c692827703d9016623a843c806b0f7411a8035191e0fb402c4035846a0f74050815108b600d464c40599f5e2e3201ac4fb046a08dc641814b0462316401a822b18ea011c1078faf171a038402c80870d46324a0a8c3dd046a08dc641814b046231641158c7503a62fd40508ffd03c61bac12987011cee2e3407084f10385028611a8237190608c462c870b0e1a1bbc050845b1ffa2fd2050c235046e320c0a5823118b200d41158c75008e083c64c8c97076e03a43694087846a08dc641814b046231641158c7503a6011c107807f03ca079c12982e31cee2fd45c68d2d185a083c050845b193233a41db83eb010d01661d780590382015c60d817908de0542298c1310cee128c24643e387c6130c28141f3839e073404240438112010c0708031027207020cdc19b03e63e4a295c4ab094e1a52291c49507ad097e2df840f203a097a25ac67705f1100e2f0850f07a216fc11e85b10806186c3d584b50aa514862ec8368813b1514028809c8a3718fc32c9090878319a43278443078114661a3834d1299145e19b90ba8a2b14342ad8780888311043ca892e88833c7c49584db1d8624ba207c5bf0d490f8e26186530d5e164436184c30ca61abc20785d30b5e357c6ef8f090952127424a86b3039611044d0899d124a263c4a683e3127d11061f384410662136c48c893312e20784068444193a225dc4908959131a252449d85db0a1a11041e7823d05a6192430d440f893a09fa1f3c17f12f619744d043d98d7e0f621a0ccf71a2e0e0a136c49d07cd06b632d834081eb13041e9826d09820f4c2e385ed0cda36ac2f580f51fd212ac0e68e0e821b04340d6438b81be103c1c545139d8609fa270c68f1f7e00b2242c14503810e261c48484837f0ae40df449b89c225b2002c0050935144600288548083001402044ed800a1b3224cc0051f9d113600285e284cf0014133444b800a3ada09dc005027510ae0029120884f00147fb4425800a409220dc0051ff110060028f8c87f7001477143e7800a34ca14dc00505350f260028eca8783001431d43a7924a1ea449f4373826a10aa198c4db12e90c6e271890a84ff09fc13a430f8b32168430342f389c6136c482410d821a245c19c891485b3250c19c893282d7093c0b5428389b625da0c5c65b031509fe27184dd12f509d648284db1225062e2ec90ca82ff19647d2406182fe062c0308c28831706040c58bac84bb17cc3c4421b84ea41420f7c7ed089907a619c81e8815f0fac057405b8576016a09cc043084d04567ee82f28013) (ReplayFast.packedGroup 6 0xee237839c806b0004012c1370739004e000813f02f213fc1db839d08de286c095400f8012059405981b08013019460d800302f2002464c8161001e30b40808013178e012c0778707010a325c64983c308f6323c7d587510dfa04b2009c00f00ca02cc0da400f801232640b080651836000c00081a5178e325c208800f17ea115c64d845b03a6323c1ce83b308de127c057874b171a324c0288f7e801f06945e38c97082221e40048c9900ca306c0018179027a03f41f78c9300a20efc7e98b8d1d2e3eda004c065183605e40048c2d192e11d427981d88013442c0d28bc700ca306c0078bf4800705e410781950606002464c814f0006004c0328c1b08ea024c03a807c801f00ec64b4003800630b403f8d2c801300240008b25001e2fd4288847f0739003e03f80010026019460d8195041e020c0bc80fd004a19e4332400382f200040018c3f00ca306c01a839d08de003c64c81d9192d003e0018c3f00ca00041ce800f02ca010c0044035800630fc032800f02ca002401a80411932010e23f81950606083c0bc8b25036a0d6c5878511012500d601a8c99008313cc64b4035800630fc0328c1b020200040ca820f010605e47648679004b306c0a08fba8007000c5e381950296055464b4003832a052c0db800f00060024181820f00f605e45928f830baa325c01a8025163210640208362806b03a400083f307e2326c64784fd006e0ecc3f981c0804b033400481950606020c59283c9053617d43ce83a4801f000c1ee819502f22e340078c3f0296023a007cb8d0116000c1ee819502f2019460d8101024a1bd44f480e30149000e004819502f2003c0298bc700b230fc06d814b041e01ec0418c97006a009400184091d321b8c36f84a50dfe00cc01b81e5033a2fd2012cc3f00862e32001cc97187e052c04680ad004a0e7c23780031836120464c822702a23e52001c0db0296000c73e4059801e2f1c0298009032a083c03f807b010605e40328c1b0282040402c8b8d1d0a02b40128c9710f200d4048839f08de049c37c8fdf05fe323c62c82310561024664b8879032a019460d8141178e10247c74059992e0364018819500ca306c0a08009041e05e4202803580020ecc1db8c8f19320c242298e250625003e0b28195041e05e47d78b8d192e00c4071800f187e019460d80450282040409286f91fbe366c02c8c8f076e326c2298c98801f002464b8195041e01fc03d806d02f213dc7d7814b00022e340718031192e37d40dd87f307d21c0c0e0857f191e10c464e830904e62602004c1791926003c0488c2d001230fc0ca80651836040401a86f90dca03845c683bb03ea2f1a070c091185a12cc64d8091185a00c40ca8c93001230fc0328c1b020200d437c814101c6012410782091b3500d60328c1b02f20492004c179041e06546498091185a00245c6803501c200c402481c9193a08c462c820901c200c40a581c11b3613d43778c991ef604e20e4c1950296012410781790762367201ac091032a052c6168c9302f2326c01a8bc70392325a01ac009171a03840188091032a052c6168c930092083c0bc84f11b3a37d41d88034839307946d88fda801306540a581b7001e324c10781791f5e325c5e381c9075a0e3400441c9801e324c0248195041e3ebc64b86d909760eb44138bf48123003c64981950392306c0a081e70122306c0bc90c5034a2e345e3841508f61d9a0f3c1c9001e324c03d870f171a079c61f81ed04130ebc1d58c9908a6323a0f3cb8d01c2306c23d8c1b02f22052009c195060642ac61f400f832a0c0c009800e83930654181801380ca0d82007c0131936324c60d800f187e024461684f110060e82007c19518360504649820f02f2079c5e38c8908f6105409586fb0df21c44372800f18ea08ac0e4838b192d07d67ed8c9683cf004c64d81a500b1004e6498049032a083c0bc8013171a00c40f38c3f00ca306c0a08c9701c60eb46cd81ed0df230b4080812483db06540328c1b0282083c0bc81a5178e036417484150549079e0098b8d07ba0654107814b192e03840188c9300920eb444784f72095004e1ee8c93032a0fdc64b8c8f002607b461f401399260d940ca817900ca306c0a0888f03ce21e40d28013185907b60a580e903cf083c22741e59026326a0e4cc9d0772325a0cac311190504e622b8bf480cb019464b407d84623272032c09717ea079c1aa8c83028e0794616803302a60134000807d03a205e40d38053178e21e42088e990dc61ca42bf8c9d039202146cf8661078e01946498473193101f604b8bf503ce0d546418147191207946168033000201f407780f3038e08d45e3826b171a0654757890712060f741f48433085e323c48681391b5617b412a8527083d079e0f28c2d190e32241908ce503ca00042488ec311fe253409b82f483cb00042c780ef178e079c64182ef1a42079463a41e782a6068c0009079171a163c0778bc7011208d407281e70dc621cc05c41e7812e2fd40a3830302a6068c0009079171a163c0778bc70112014c11a8e3f01ca389c01987290afe0a1464e8c5903ce321c43980b90dc227a43fb8253067e3e2c0fa8525191d079e19a9018820709ec3ec880d0515025e0818f32812306e461f4001812e141c0488c99093a000460d8097193639c402c41e3892a140a0e9c3dd07d6)))) (q (q (ReplayFast.packedGroup 6 0x2943d58ce31ae203342a680ad122202947618913016e11042f280c71216197c3d9877b11f6034429d81f70eea034c6c08f8681a302b448880a50f563b0c48980b70882179405888f90b7e08ec063890b0a1e35ac1e583850826445c48140cd819a02b448880a50f563b0c48980c70f6e242a066cec31226031c48580ad122202943d9877b0f3207dc05b86cf0cbe1ec43b788fb05aa1dd4487863f07ae1a042398303096a2412063c0ad122202c447c80a50f661d8c063854d0ace242473188fc818f22ac05880c70b863cdc0ff40c79d86244c05888f9016e110405689110bd208ec2f280a50f661c6448488fd067a09146f689010552440205bc0b712163b0c0618f871e3209fa05bc0ad122202943d9877b1d86244c16082fd0c1e1f0c41740b18162110405b90db121902de0588441015a244405287ab19c63b0c48980b71ae2426c48540b79d86244c2ed80ad122216cc0588441048602943d9877f1b4a242c0638909016e15342aa9011121d02de0568911014a1ecc3bf8ec31226176c0588441048616cc6d2890b05721dec05b8798818f02b448880a50f661dfc76189130bb602c422082430b66369448582b90d721dec6b2854f016f07dc1da829f0bf6240a058cec3122602b448880a50f563c4c47f8d130f4223f2056c0ad008101be670902d073201ba057c5d31cb2221c15040ad898600640568f09121902b648780ad1c4a2422056cec31226196447e810f11f207840f180d0814b02944838ec3099e244a052cec3014a2434056890101ea3e1a056cec3122637ec26f86450c7e240c484872b121d029605289091c6612dc056890b015e243c2548502815f12f448084b70c8a3b0c4898f8707fe11441b883851dd61db486c40ad897a240476189131f0e393417940a58e2e243c31f80a51bf6240c6c58900814b3b0c7c24017847e07a2004c0170011024e00b852a8123005c0f9408f802e031a046c0170e91022e00b816a810f005c39f4085802e044201ec017007901fe00b84ec80fb005c2d5407b802e18aa037c0170dcd01b600b86dc80d7005c3554069802e1aa2032c0170585013e00b8694805b005c016404d802e0212025c0170631007e3d28c44803b3c6c7be4017803e0074032801702ea012c026817b03561f3200bc06900de01ac0368065002e202c76180190fda264c181880510221f8c027804b06b20d5414e8d1908821fe41a487350a5a1f4427387fe80cb005c40580650f9a01ec16e4065809601340bc807d00ca05ea03ec017101601ac03486b303a1005e03e87cd002e138c408407d802e204403dd03f0396133c3fa407580020a74058844080cb05e42944017802e1af43ff401780ca20142f887fb0bb21a84027804b002e1f546d685f9053a0a9c3e882a904960ddc1b4401780da17c42fe806f00ca160c40287fb0aaa013c025801680cb17c4026806d0245017e2df82650881017632c87bd08c1016662281811865015622184530919014628785d9070e1ddc1bc8782808b087c1118602806b00d41ce40419d86030a01ac0191d86261c21589350ca62514736891b13061fd406187870c56145c22040139b4e1a92004c6771b4a082c67085f5040e09341cd85ad0dce04d418040038e4e126c7c340018002004c61f806500be306a000c013187e019460d80351932050c001800100822fd40ac844900ba2e340778c97178e0edc0048c8706aa320c8858121185a00a407d830b024a10b4204838d0df2327480081890519002619a80010006004c61f804117ea112401a8c99192e241c00484f91936004c61f8001000605642248e3f0cf6203401f82208083004c61f8001000638fc0328c1b0082321c0228b8d001223f41708c832112348406b80ef178e02240cd8c7503aa3cdc0e187d900aa1b0c47d40458082321c0018013187e00040328c1b0916320c07e812509ae1bd2020c013187e019460d80fd0066000c0008e3f006a32641aa8c83085a04943f68c9d0df61bd437c872d0dd60a1462c804100f2021c5c68c970006004c61f835500ca320c60d80fd1912049437d872d050a316437c86e50dea1bac39e8035193210b464e8033028601141db80e51b3606240ea8051178e3ac46168587050e0d3c18e817080a302247c880b719260a1c21a40418dca000c0098c3f0002361471f8065183600d464c8143008a07447bf8c9701ae03bc5c683b7178e366c0448f91016e0624649828703aa10d201ac013187e019460d80030002058401a8c9b0082320c0e88c9701de03cc5e38b8d08ae2fd407e81250df21b942088fb6808300040018013187e00d464d845717ea05840328c1b1b0a0c543324035806a13bc64b4035800600044834013992e046c0018001001f13dc483400984f62172001cc97000632640048c3f006a004c60d40038006002461f84f7192d000e64b8009187e00d460d813f02f203a40828009187e000c61684570371000e0ae8009187e00d460d813f02f2000c5c68df507d2116c6474003806a306c0078bc7001230fc00180ed0f821c1c1e18c93191e11ec7d5842304ad003e028846f001230fc0078c2d008206e422b8bf501b605e402c889b1835016609b80518082003c616800902da003c6168009187e06e4020845717ea010e0bc8a368083002461f8c99029a000427a811f0e0636cc64b83b7092e) (q (ReplayFast.packedGroup 6 0x32840a5881d190e193c0ab8097188601dc01e8cb517a22e3c044800a812b088c10b8094821703bc04b8c4302f206047c48c3081df025c6218cb509ee004c04b8f26805300a40778097196a14242068481196500a60778409012e042c2849047005232d47da840d1965042e08581a917a2104465a410b9c3e300461880ff012e05e407784eb1886225465a40ef81de0e72082c097188613dc65a40ef812e310c09b80ef196e13d448380fb831a32ba077c4811966103465a40a189e213d465c8457196d025e04b80a0812b025465040a181de04142378cb7196a0edc2798c0101f6028461840fb8346015c07d81a30b0e33ac0bb40fb81f62f42082c5131ce203bc0d380971862300407f8cb702922f440bc8cb501be104408540fd89e632d2077c0ef0a0232e407e8e71020312cc61840fd893a03ba07dc1a1195d03be1ce81370902015c850885101de1072076c0ef2141038e265805081c30efc346868705de112c1b68ebe800b0bc400240c381d232d204ac2ef18f501be1c0806f012a4412037cdf700de19541c080c30c6211a41e3859d0b9a3cc41e98583095e013484380ed0841030e03785cd0caa0e047988df719f2421c7c1826906fa0e4420d80231a4609647b88fcd083901e61d389a280df0e0467c85cd0caa3cc4843867b00f20ff4691405f93d21df201ac5012141004e061894500de00544c085b3006a20e402f8441002609944c340138186251402f8441126a0b4c0378647006a20e400a89810b660e7433780fb0025017e49a806f002a260406180351072038441187b30efe1dec071858b00be246c12185b31a3e36b44c181f720da36944bf40e181c616342c5805f123601bc49a8647018600d441c8945002a26042d9898710461ecc3d8909b0ef61dbc4bf865f071e0ca4483839d087e439409b80e10cee0dac24983b5130635142a6864d0da1038e02f891b00de24d406180351072251400a89810b66038c4c385db1046184c3d9834b2136241c1ce897f20fa0382071c0c3128a24d41698035107201bc00a898110461eac68980fd0645017e02f8ec3130d017e0618945047a01bc49a8035107200544c085b30bb633dc071805f0f56241c1ce808f01c242344bf40fd818600d441c867101f7030c4a28015130201bc3f787f31a3a11041a385dd120e0e742fb86bf02e625844bf81fb1305030e00a898100de3c4c48d80c3088203ec49a901f12fa218c26e896e818737fc0618882802b005435e8986802b005435b883c81f7241c02dc229073900561ce89070452241c00a8441128a1af44c3839d006a01bc33b8137011e03844bf89351072197c32382d30806246c871805b088614c41008482802b03ec4c1839d120e128400a40fb8d7a261c4a2834900de09043dd84bf126903d679484d881e703d407d85091d8603ca07dcec3093a136207acec30f0d03ce0e580028187030c03d878681cb07dc75e40e180f62582037c03513090146080805112ea0414028897500de038407287171bf203cc4b740e580a225d40378979128625dc86e8441069209043dd84bf1265038648c894312f20cec02f805112ea4374037c97900a225d44a1895101ea25c4286864501ca11040708919058201bc18a834506b501be160823d0676103c3d983cd12be1ec43b7897702fe03ec2ef8973208a093403740e180a225d44a880e5088203d4871846d040208147d781f101c103962de80e5128503d6028897501ea17942ef844120f625ca07ac5bd00a225d44a180f50a9a15c42b3897702fe25cc07e80e5088103f62de850f01f62464871893303ee3b9c3ad853881f718fc071833b081e015c3d9905506de257a07ac5c301ca227422040e5851224ca028c0e512de24cc4a18051088203d44bc879b07c200640bf40f580a211044a185b305b20992028c05101f625da028c5db0cb203d44a180fd1266190c028805706960e3c124852f12f2246418183431fe5014607a893301ca25bc07e89430cb2072c0878979037e246411e85b7087225c432885cb071225cc0288712821f24cc072896f128619647f387b10ede148c28440f581ea043c7898918821f24cc08789790cb2176c19e8cf70f661ec43bd876f01fa18fc3a283d70d020aa424a83030a12368c3b28e7112e6421417b410f81ca1acc4b741059e12119a080cec312f5022e0b4808a81fb15342aa862d12e503ee072871712dd03d6072896e81e713544af40e58d6e1dc2071c34b0021038615d82432149036e71382f881a7133c271890681a319dc71d40cd8ba6221c14740c78bf60ae482040b78bba08fc28a408d844a08ba02ec65f0692424c3df877f0ef616cc144863f0aaa062c836905300ba14bc0fc82af075e1e2a00dc01b0bd20232058c4b9079e10cc19940ad9d862572052ce35094212a41ce40579d86244c1798ec3122602dc48680ad1222029402b890b0bb602c447c85bf0f661dfc06380090881031e02b890b015a244476180b7121a02c447c80a50f661dfc30c854d1cce3e1a02bcec3122602dc48685db015a244405888f90b7e02943d8876f0f661dfc3bd87c90f96197c063890f0c7e3fd42aa818b20a60f5c706814f0c020acc1d7847309e6015a063c0c70942031c0568911016e243405280b111f21ecc3b188fd0f2e1c7c48440c79d8609d205bcec31226031c48580ad1222) (ReplayFast.packedGroup 6 0x153478386a6807f3b0c4ce40339abe02b2017c2d3070608f419b90b48053003c6bd402580323b0c4d083e3099e260a007c00f006a07140148083004a071c33b84828053071c042400f838e071400681cb004a0d5405380330686011478f84290f3a003c02e80291e6e1c1c1018d5d0f0e00bc055807708b100ce1aa8025014e11bc00681c5038e05e411484290f3a003c02e8045068a00a4383808d040607ac0178633088e3072017cc0b0c1e01da012c1cb004900ae22581b2804300bc02281cb00ae073c1aa800d000a2d240398087007e298c0158e1f1c2a442c04d802107f6040c067402b86aa01140398005062a00340e781cb0622021c01f88371692000404283a900ae0c0c60182e700ea040c03f8b910fb211040be8033087617941568bd505de11f405a825b005501d60e58057001a0fec0b88074807f0c4402b84c5019a00fc3878074810f33ec01b4073800a0c447898cf500e6075c03ccc0305ca319a017c1cb00ae0d540068005005e3c4c6758d090226060a017c005008a0c5402b83030a3211040178cfb021a05f4531883700f2426c121834b0c86021c858815e805f436c2f7802f006d01d604d82ef00e9021e14e9009053d01fe1aa87d9206101e612182810b2a040a03bc68513222742039cd2b1c2a041c1964071801a03e2027c4a3093e013a037c00d044d018e049850880c301840d88056804f0084013867706e5017633b8d548097017426080131d86220402e8ec3096e1304009804b00c6011449284e5098e01e403789a10f621c8c323869f07820b4416d8391131e1d740f0837105d6045c7b8406f8f661d8c265897b10c6263c851874680d7218c4c7406380ba131c76189a28097130400980e3098e012c02e89a300c636e44b5404b8096017426080131d861dca031c4c1099a004a025c04b00ba17dc4a6404b896e130402e804b00c6004c19d85f7134239cc26587b312f61d8c221870500de1a9c4c78e630089018e2fb89248097017402587b91249012e02e804b0f722532025c4b700ba012c03186450aa617dc40780710089018e2fb898e80bb1304029c4cf0025012e2b4806e808b01140098ec3127e136c27189331e52015a024c07b00ad011676184cf127d00de1a28036807b0f5477a403586b600341ae4033901a121a018c2d703b500ae06e80a2804701ac08a401b8c9e01fa006cec306ae001400680f706b20aa401a801b03fa063c15182f70056428402b8a190066026c14c80d51ee6033c01884410be60f6c04c810d0a32099c18682c9004600f2019c35906ae006c01a81fd005605c2011cca305be319a00dc179006a0d5c002835903fa063c17b802b0046346400c8ced0ba21ac473780311a86086c1ba8191050e056c00d868518de2f841d18b9c8057093c675832a804700d40fe808706b20bdc006801306ae00140248a6300460834269803300a1008e015802303de0112024c357000a0ae4086404589a6014201ac00d006a04dc4414043a1f6268201ac153001a397a019c443093e0e54247403186ae39b435882ce8037346417d40118c4a157a006c04506ae33ec7618717003600cc0e5835900ae110428c8011045a00d404887f707520b24137827100622d242c38e83084e097400640119d86006c01984410396015c28c804506ae0d640218010808b00cc0e683591c3e04840fe818f05460bdc0848efa80233b0c00d80330882072c02b851906ae33ec38b82a90fae24ec49e87db126224fc120823f0bca1efc0028c6700221c7408682930592084402e89388087102c3e7403d927224ec49f8ee9126d00de0868004803700cc0e681cb06ae0d646b382d5065a006c167909501b607f200dc35719ea166416a832d049e00cc0e681cb06b20b2c00d8037213e0be201bce270cea40e2018c057088214640028ca31722300c5ea8053106e05f4531803105c2051c06c84610bba24f47bc87bf0b661dfc0224035806607340e5835701ee0d6433b86750ce21e2417b8e271af233940978034801b015c2208519000a328c63e8c3318060854170800c806b015c22085191866065c5ea403386ae33ec15c8357006633ac086403386ae0012014c3c70fc1003e69b8f0e801b03fc76d4005801e32dc07e800f000a0dfc014800f196e001460f800d180204f424b81290ebd00a60078cb7076e32d2007c005183e0034600813d001e13ac0198c4301863ec40148033800a307c019819f195d00ce00781cb00ad003e0068c01000a307c0218cb5000a307c0198c43030e003a019c0ed196a00145e8908b01be104448384f709de310c65c816120f200d45c78e3f01ee02247db86e108a627a46588f8b07660fa40318072805303ec621400d996a00a422b8cb9001a0402014ccb709e632dc1db8005183e003405d8c30801b442c62180a10026064c005c5090025001600280970a1203bc1ce40058216041407780971886002c0028463018606f400681931801003638086eb0dfe1b7c085810501de00a404b8c431ed23e640068c3101723eb45e84005821604140ab809718862d041d483c3077e0f1c6588cb3196a32ec01b804901d202540e0814b028a32840028c00801712b4335810b020a03bc04b8c431682002c17782ed0d1a012c3458c7b1976035c070813b008e085c6598c01076200cc242400b8cd619e408580971886))) (q (q (ReplayFast.packedGroup 6 0x8a400140219e3e012c001801b89c6006a00fc0291241006622080190be6353421080b301ca0a5200dc22900ad003e00b82c500fa03ca005c02b0d49002600a808c8007002c02b808900ba011400783390c8e006c00482d30016015c0b380030882146419387390f6a007c271895d0086126a001c0170016127400d8443004e000a009c07512b9003e00d800b00ae138c02540098016015c004800d89c63b0c0254009808a003402e833910461eac67187b30efe002c02b8247088216cc00b8ec3001e0d2c2ed8d7100120c6a007c6770672208c3d887ab1a261dbc3d9877f0ef6091c22085b30c8e0b4c4d08e530472162c2218da506d6011a006c00d002e003c761802100750036006800f8082002e022801700ba002c02480711e3e04dc0d78e8908d612740378039001e0b4c19a8137035e0594220909d0e721ed4744846b093a004c07c8067096e0d24723804a801f00f40078677026e01ec04780c10062013c011808100c60214151400b80e2002c1af40278bf6009c33b8489091a0e4c1cb813100d20134016824d01950136034903d1a220314026402f8a9a00ba021c015008601da00fc5bd2245004600f8010810f0bf40084015802a0042041c0bf00210206054801080ff17f404f40798bfa16ea03bd109002101d686e801080db1af400840659e1a0042031c4250021014e8188010804b009400840519b560042027c5ef0021010e2f68010807f17a4008403d8b92004201bc5c3002100be3078010805718fc323893a801f003c44c4025802a37a200fc0150c1d00761d3804a80373c7c00b40119d8626742718ec3133a004402b82290661004600880571e52005a008c0111e3e0e72008c05313390036793801680173b0c002c0051ace005400680350016058c00280430b76006c11484b0801b004477c400b80220034005800d01cd00160088043001a005c7938013000a007400f4011808600d40068011002e3c9c002801d004a058c0324025801a3c9c0178012803b017401b84408023003434f808b088a004407882c7004a142422a802a8023022c2228233002a43546a8832f1a56007401f803d06f600440b18706803b003400e4043806a003415f82b90086013c0128509094e01b2027c08b02d2384c2228e150c4a361c040806c8087020c0024037869201da00ac00d002a018c0374015801a00dc00a82c919ca00140218074806f005400681af026e00da00ac079001a0d7404380371e0a0b042208045009e0b246958005002a01fc127900f00a20d3402b808b004a0d9c2324087806e013c006850880f300dc02780d0806f003400b857d006e14244414037802e00341ae82cb059a00dc1878cf480e3003c00b406f9d86220c0098071010e01bc01c8078810f0034164804f004a039a038c071010e128c032c49f00ca0092043c353085101e6069808713a5018676181cb04fd014603c8004807719a450f403389b6246200bc051002e00ea00ec0330a11005e00b8ec308de005416490eb09b1005e26d8ec3133a029402280910a9a1a2400e8ec309b6012c02e85b3048e005c02b8165039603cc03081af019204cc04e40919d86136c025805d008a3f9c3d8876f014a268423783e707ae125400e82470e4a015a00ec4db1d8601dc022804b014a268431f801504a6110484d8997003a1482046c03500420d7a044c4d10025017602e80130112072c2848ec3129a0174009849d02390226761805709c6253202ec4cf1d862532023c05d132d00762d9865b0aaa1764352801d0f661ec4075877b0e461dbc836906907ae3fd40238213075a053c15a87090fbd017e26d805880bb0c7432c85b30c7e017c044909104ca0d2c220805709be259403d805c80bf017c3d88fe70089017e02f851b01130ce4022405f8c7e1dbc7fa83030ef241b40fb8555063a176c1a582f700ae04dc0288471063e06b202ec4db00a100a62208ec30052017c02e82b7129208a4141405f9d862682014c9a100ae01741a6893b067a08ec2ee82ab0b6e33dc323901f0f66355c12f87190e3a1dfc30b865f03be098c14b86190c0a00a47f0805f0ac9021e2688a58806f0f1c0b1804c802b005401b4083802a043203fc015030501de00a8a6280eb005410c4073802a061202ec015133d016600a897880ab0054404404b802a268a024c0150689010e02c818d033230aa01fc015099100ce25584a700c900be65f84f5188900a611d871907be098a00ec5b30039009600a804b0991006607a8002802b00541f18052802b0b7407980250b96352c00980150026132c268804900a100567618019124a005422082ab0bba011416e894d066e08f4169803321e21e343998eff064a14640b280570052220200cc0250b960b74761894d008a0b4c00a803301e616d42fe8019068633ec00983cf099610cc0288443005e11042ee823f01621cdc67f805719e61a2423c8996805f0d0c01980f307ba031a012c2dd1d8625340128045002a00cc07985b50032263c01789250686174c67d8013079e10cc05b8441048609f415c90e50bf6350c057402f931e010c16983370a1600bc3b485810a6a03fc18381190dd21cec0b38350802b0b7401f8f09002a132c028801905ba3b0c2e28f09008a194c4468925002a02f4268805700ba04dc2b7867700a901764a68015131e132c028800f0872) (ReplayFast.packedGroup 4 0x400a8005096e12f44ae80130086004403b844112da1534041904f1c0e0dc44c785b90a3a1dac846823f04762472002c0a50a6600144928007131e1a9c36d8044800f0014492850f0002005401b801d0f6601444b683d107ca021c22040059e26000a000c00100420e72000c00f0042005c7618f130046000403f8079000e00d4002823300ae1f1c28f40078042005c0528f13001e0004154801f088217747618335008a190c003804b124a407c41185210e8a08ec4c787b3132e153412f871d03ba0062003c00f0882177401080171d8602941f38f1300e6007c00082a9008a00b401380230a1221d41288353005231045c083070062001c77c8453188d00c60118c490053008400b80a51e26003c0008023004e142401984410bba3b0c1f38073003e0aa4022802d092a05e43218335005218143c7878d0ede1b1c38a867f08ee002c13182610ac201548764029801e11042ee8021002e3b0c05283e71e2601cc00f8001055201140168023004e14241a9833509d63be4229845708ba1a74014402d8c8605ba014c02109b601643f588190e89009e01085128003003c01080171e260002011c02100c1003e0108ec3001e09fa000c44100423b0c00082ab00662492010c0a50046015c27180031e263b0c4928021008a26841a0806a8047)) (q (ReplayFast.packedGroup 2 0x40038017000a3c4c01940018002001435b800700120cd40e585bf014a002c3d8876f004a0c0c015817f001e25dc1e28682801f136c00240078006006c002c00100da001c0008005132e0054032898f001e2494022802f0db5003e01f8052800f00040028997007e005425e807712b9001605289a10c7e) (ReplayFast.packedGroup 1 0x6015c000800c8007000c000805b1d86012c794805e8003000400382f300090006003800508ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23555 : (runProg 6 (evenMask 217) (s23555,get4 s23555 0) p23555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h45 h47 h64 h78 h90 h91 h95 h96 h104 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s23555 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4038 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z948 91),(R Z5383 u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1973 u104 104),(R (R Z7136 u64 64) u128 128),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z172 68),Z4374,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,Z6030,Z1126,Z1126⟩,⟨Z2224,Z7641,Z2224,Z2224⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4739 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z6378 u104 104),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,Z2493,Z3470⟩,⟨⟨(R u47 Z709 47),(R (R Z4885 u14 14) u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u106 Z1755 106),(R (R Z6792 u64 64) u128 128),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2716,Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4093,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z5580,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z7264 u64 64) u95 95) u128 128),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u121 Z2932 121)⟩,⟨⟨Z228,Z4490,Z228,Z228⟩,⟨Z1178,Z6126,Z1178,Z1178⟩,⟨(R u106 Z2271 106),(R (R Z7696 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3158⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4765 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1450,Z6486,Z1450,Z1450⟩,Z2585,Z3563⟩,⟨⟨(R u47 Z725 47),(R (R Z4902 u14 14) u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1814,(R (R Z6900 u64 64) u128 128),Z1814,Z1814⟩,(R u117 Z2745 117),Z3860⟩⟩,⟨⟨⟨Z88,Z4166,Z88,Z88⟩,⟨(R u53 Z1041 53),Z5744,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z7443 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z2948 57)⟩,⟨⟨Z315,Z4594,Z315,Z315⟩,⟨(R u96 Z1217 96),(R Z6210 u104 104),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2385 106),(R (R (R Z7793 u64 64) u95 95) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z4814 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R (R Z6568 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2658,Z3620⟩,⟨⟨(R Z783 u32 32),Z5022,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1854 68),(R (R Z6970 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2763 53),Z3907⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4246,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1099,Z5861,Z1099,Z1099⟩,⟨(R u106 Z2182 106),(R Z7522 u95 95),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z345 4),Z4682,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R (R Z6290 u64 64) u128 128),Z1300,Z1300⟩,(R u47 (R u45 Z2416 45) 47),Z3384⟩,⟨⟨(R u68 Z590 68),(R (R Z4852 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R (R Z6670 u64 64) u104 104) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2683,Z3726⟩,⟨⟨Z882,Z5158,Z882,Z882⟩,⟨Z1929,(R (R Z7036 u64 64) u128 128),Z1929,Z1929⟩,(R u53 Z2818 53),(R (R Z3994 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4043 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R Z5404 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R (R Z7169 u64 64) u128 128),Z1977,Z1977⟩,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z176 1),Z4398,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1131,Z6058,Z1131,Z1131⟩,⟨(R Z2236 u111 111),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3092⟩,⟨⟨(R u65 Z422 65),(R (R Z4745 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z6398 u64 64) u128 128),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3488⟩,⟨⟨Z713,(R (R Z4889 u14 14) u78 78),Z713,Z713⟩,⟨Z1782,(R Z6823 u104 104),Z1782,Z1782⟩,(R u53 Z2725 53),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z5674,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,(R Z7298 u95 95),Z2033,Z2033⟩,(R u121 Z2936 121)⟩,⟨⟨Z258,Z4506,Z258,Z258⟩,⟨Z1182,(R Z6146 u104 104),Z1182,Z1182⟩,⟨(R u106 Z2280 106),(R (R Z7732 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z517 u27 27),(R (R Z4773 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1479,Z6506,Z1479,Z1479⟩,Z2607,Z3583⟩,⟨⟨Z742,Z4915,Z742,Z742⟩,⟨Z1818,(R (R Z6916 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2750 117),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4182,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z5798,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2123 121),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z322,Z4606,Z322,Z322⟩,⟨(R u96 Z1223 96),(R (R Z6230 u64 64) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z7807 u64 64) u104 104) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3341⟩,⟨⟨(R u4 Z561 4),(R (R Z4823 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1568,(R (R (R Z6600 u64 64) u95 95) u128 128),Z1568,Z1568⟩,Z2663,Z3642⟩,⟨⟨Z793,Z5041,Z793,Z793⟩,⟨(R Z1865 u104 104),(R Z6986 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u117 Z2783 117),(R (R Z3973 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4270 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,Z5867,Z1108,Z1108⟩,⟨(R u106 Z2186 106),(R (R Z7545 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z352 4),Z4690,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,(R Z6326 u104 104),Z1310,Z1310⟩,(R u47 Z2421 47),Z3412⟩,⟨⟨Z637,(R (R Z4856 u14 14) u78 78),Z637,Z637⟩,⟨(R u65 Z1692 65),(R (R Z6686 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2694,Z3756⟩,⟨⟨Z897,Z5181,Z897,Z897⟩,⟨Z1937,(R (R Z7052 u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2833 117),(R (R Z4014 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4048 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5409 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z1986 47),(R (R Z7187 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u65 Z206 65),Z4406,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,Z6094,Z1146,Z1146⟩,⟨(R Z2240 u111 111),Z7671,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4749 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6422,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3505⟩,⟨⟨Z717,(R (R Z4894 u14 14) u78 78),Z717,Z717⟩,⟨Z1790,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1790,Z1790⟩,(R u117 Z2737 117),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4118,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z5695,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2042,(R (R Z7361 u64 64) u128 128),Z2042,Z2042⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z280 u78 78),Z4526,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1195,(R (R Z6166 u64 64) u128 128),Z1195,Z1195⟩,⟨Z2293,(R (R Z7747 u64 64) u128 128),Z2293,Z2293⟩,(R Z3206 u128 128)⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4785 u14 14) u78 78) u90 90),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1498,Z6526,Z1498,Z1498⟩,Z2611,Z3589⟩,⟨⟨(R (R Z755 u95 95) u111 111),Z4974,(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u4 Z1828 4),Z6934,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2754 53),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4206,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5838,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2166 106),(R (R Z7500 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2977 121)⟩,⟨⟨Z329,Z4650,Z329,Z329⟩,⟨Z1235,Z6242,Z1235,Z1235⟩,⟨(R u47 (R u45 Z2405 45) 47),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u47 (R u45 Z2405 45) 47),(R u47 (R u45 Z2405 45) 47)⟩,Z3355⟩,⟨⟨(R u68 Z574 68),(R (R Z4840 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1578 u27 27) u32 32),Z6634,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,Z2668,Z3651⟩,⟨⟨(R Z806 u78 78),Z5051,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7000 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u117 Z2787 117),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4291 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,Z5974,Z1115,Z1115⟩,⟨Z2191,Z7567,Z2191,Z2191⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z366 68),Z4698,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1377 91),(R (R Z6348 u64 64) u128 128),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u47 Z2458 47),Z3418⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4870 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1712,(R (R Z6700 u64 64) u128 128),Z1712,Z1712⟩,Z2703,Z3780⟩,⟨⟨(R Z914 u90 90),Z5192,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1957,Z7093,Z1957,Z1957⟩,(R u117 Z2843 117),(R (R Z4022 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5537,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2022,(R (R Z7214 u64 64) u128 128),Z2022,Z2022⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z213 65),Z4470,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,Z6106,Z1161,Z1161⟩,⟨Z2267,(R (R Z7681 u64 64) u128 128),Z2267,Z2267⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4759 u14 14) u78 78),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1438 96),Z6442,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2560,Z3531⟩,⟨⟨(R u47 Z721 47),(R (R Z4898 u14 14) u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1803,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1803,Z1803⟩,(R u117 Z2741 117),Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4134,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5704,Z1023,Z1023⟩,⟨Z2053,(R (R Z7397 u64 64) u128 128),Z2053,Z2053⟩,(R u121 Z2944 121)⟩,⟨⟨Z303,Z4532,Z303,Z303⟩,⟨(R u96 Z1210 96),Z6178,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u45 Z2350 45),(R (R Z7765 u64 64) u128 128),(R u45 Z2350 45),(R u45 Z2350 45)⟩,(R u47 Z3230 47)⟩,⟨⟨Z541,(R (R (R Z4795 u14 14) u78 78) u90 90),Z541,Z541⟩,⟨Z1507,(R Z6546 u104 104),Z1507,Z1507⟩,Z2635,Z3596⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5005,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u4 Z1837 4),Z6957,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2758 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4230,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,Z5849,Z1090,Z1090⟩,⟨(R u106 Z2176 106),(R (R Z7511 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z335 4),Z4674,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6266,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u47 (R u45 Z2412 45) 47),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u47 (R u45 Z2412 45) 47),(R u47 (R u45 Z2412 45) 47)⟩,Z3375⟩,⟨⟨(R u68 Z583 68),(R (R Z4846 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),(R Z6654 u104 104),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2675,Z3691⟩,⟨⟨(R u65 Z845 65),Z5114,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),(R (R Z7021 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2807 53),(R (R (R Z3986 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4302 u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,Z6010,Z1122,Z1122⟩,⟨Z2198,(R (R Z7587 u64 64) u128 128),Z2198,Z2198⟩,Z3052⟩,⟨⟨(R Z384 u104 104),(R (R Z4733 u14 14) u78 78),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6362,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,Z2465,Z3427⟩,⟨⟨Z705,(R (R Z4874 u14 14) u78 78),Z705,Z705⟩,⟨(R Z1738 u42 42),(R (R Z6747 u64 64) u128 128),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2710,Z3787⟩,⟨⟨Z924,(R Z5334 u90 90),Z924,Z924⟩,⟨Z1969,Z7124,Z1969,Z1969⟩,(R u117 Z2847 117),(R (R Z4028 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4039 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z952 91),(R Z5389 u90 90),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1974 u104 104),(R (R (R Z7144 u64 64) u95 95) u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z173 68),Z4378,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,Z6034,Z1127,Z1127⟩,⟨Z2225,(R (R Z7642 u64 64) u128 128),Z2225,Z2225⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4740 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,Z6382,Z1394,Z1394⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3471⟩,⟨⟨Z710,(R (R Z4886 u14 14) u78 78),Z710,Z710⟩,⟨Z1761,(R Z6797 u95 95),Z1761,Z1761⟩,Z2717,Z3803⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4094,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),Z5586,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R (R Z7282 u64 64) u104 104) u128 128),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z249 u14 14),Z4494,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1179 u95 95),Z6130,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2272 106),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z493,(R (R Z4766 u14 14) u78 78),Z493,Z493⟩,⟨(R Z1469 u61 61),(R (R Z6490 u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2598,Z3566⟩,⟨⟨Z732,(R (R Z4903 u14 14) u78 78),Z732,Z732⟩,⟨Z1815,Z6901,Z1815,Z1815⟩,(R u117 Z2747 117),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4170,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),Z5750,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7452 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z316,Z4596,Z316,Z316⟩,⟨(R u96 Z1219 96),Z6214,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2386 106),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z4817 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1541 96),(R Z6582 u95 95),(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2659,Z3633⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5028,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1859 68),(R Z6976 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2780 117),Z3950⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4250,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1100,Z5862,Z1100,Z1100⟩,⟨(R u106 Z2183 106),(R (R Z7530 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z346 4),Z4683,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R (R Z6292 u64 64) u128 128),Z1302,Z1302⟩,(R u47 (R u45 Z2417 45) 47),Z3385⟩,⟨⟨(R u68 Z592 68),(R (R Z4853 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z6672 u64 64) u104 104) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2684,Z3727⟩,⟨⟨Z885,Z5159,Z885,Z885⟩,⟨Z1931,Z7038,Z1931,Z1931⟩,(R u53 Z2820 53),(R (R Z3996 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4044 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z961 91),(R Z5405 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1978,(R (R Z7172 u64 64) u128 128),Z1978,Z1978⟩,(R Z2908 u104 104)⟩,⟨⟨(R u1 Z180 1),Z4400,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,Z6074,Z1134,Z1134⟩,⟨(R Z2237 u111 111),(R Z7661 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3094⟩,⟨⟨(R u65 Z424 65),(R (R Z4746 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1418 u27 27),(R (R Z6400 u64 64) u128 128),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R (R Z2506 u104 104) u128 128),Z3493⟩,⟨⟨(R u47 Z714 47),(R (R Z4890 u14 14) u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1787,Z6827,Z1787,Z1787⟩,(R u53 Z2729 53),Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4106,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z5676,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2038,(R (R Z7306 u64 64) u128 128),Z2038,Z2038⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z275 u78 78),Z4510,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,Z6150,Z1186,Z1186⟩,⟨(R u106 Z2281 106),(R Z7733 u95 95),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z518 u27 27),(R (R Z4775 u14 14) u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1495 u95 95),(R Z6510 u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2608,Z3585⟩,⟨⟨(R Z752 u95 95),Z4919,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u4 Z1822 4),Z6917,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2751 117),Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4186,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z5801,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2125 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z323,Z4610,Z323,Z323⟩,⟨(R u96 Z1226 96),(R (R Z6232 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u47 (R u45 Z2402 45) 47),(R (R Z7814 u64 64) u128 128),(R u47 (R u45 Z2402 45) 47),(R u47 (R u45 Z2402 45) 47)⟩,Z3351⟩,⟨⟨(R u4 Z563 4),(R (R Z4824 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1569,(R (R Z6626 u64 64) u128 128),Z1569,Z1569⟩,Z2665,Z3644⟩,⟨⟨(R u96 Z794 96),Z5042,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1871,Z6990,Z1871,Z1871⟩,(R u117 Z2784 117),(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4272 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,Z5868,Z1110,Z1110⟩,⟨(R u106 Z2187 106),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u4 Z353 4),Z4692,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,Z6330,Z1313,Z1313⟩,Z2454,Z3413⟩,⟨⟨Z639,(R (R Z4857 u14 14) u78 78),Z639,Z639⟩,⟨(R u65 Z1698 65),(R (R Z6688 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2696,Z3775⟩,⟨⟨Z903,Z5182,Z903,Z903⟩,⟨Z1939,Z7071,Z1939,Z1939⟩,(R u117 Z2834 117),(R (R Z4015 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4050,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R Z5411 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u47 Z1988 47),Z7191,(R u47 Z1988 47),(R u47 Z1988 47)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z207 65),Z4410,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R (R Z6098 u64 64) u128 128),Z1151,Z1151⟩,⟨(R Z2241 u111 111),(R (R Z7672 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4750 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6426 u104 104),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3527⟩,⟨⟨(R u47 Z718 47),(R (R Z4895 u14 14) u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1796,(R Z6857 u104 104),Z1796,Z1796⟩,(R u117 Z2738 117),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4120,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5697,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2044,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2044,Z2044⟩,(R u121 Z2941 121)⟩,⟨⟨Z281,Z4528,Z281,Z281⟩,⟨Z1198,(R (R Z6168 u64 64) u128 128),Z1198,Z1198⟩,⟨(R u47 (R u45 Z2299 45) 47),(R (R Z7753 u64 64) u128 128),(R u47 (R u45 Z2299 45) 47),(R u47 (R u45 Z2299 45) 47)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4790 u14 14) u78 78) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1499 u95 95),(R (R Z6530 u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2613,Z3591⟩,⟨⟨(R (R Z756 u95 95) u111 111),Z4977,(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u4 Z1831 4),(R Z6937 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2755 53),Z3877⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4210,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,Z5839,Z1076,Z1076⟩,⟨(R u106 Z2173 106),Z7501,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z330,Z4652,Z330,Z330⟩,⟨(R u57 Z1242 57),Z6246,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2407 47),(R (R Z7829 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3357⟩,⟨⟨(R u68 Z577 68),(R (R Z4842 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1643 96),Z6638,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2670,Z3675⟩,⟨⟨(R u1 Z814 1),Z5053,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),(R Z7007 u95 95),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2788 117),(R (R Z3982 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4292 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,Z5986,Z1116,Z1116⟩,⟨(R u47 Z2194 47),Z7576,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z371 68),Z4699,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1381 91),Z6350,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u47 Z2459 47),Z3422⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4871 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1724,(R (R Z6710 u64 64) u128 128),Z1724,Z1724⟩,Z2704,Z3783⟩,⟨⟨(R Z915 u90 90),Z5257,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1959,(R (R Z7094 u64 64) u128 128),Z1959,Z1959⟩,(R u117 Z2844 117),(R (R Z4023 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z5552,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7237 u64 64) u128 128),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u65 Z214 65),Z4478,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,Z6110,Z1174,Z1174⟩,⟨(R Z2268 u42 42),(R (R Z7684 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z464 u42 42),(R (R Z4761 u14 14) u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1439 96),Z6450,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2576,Z3534⟩,⟨⟨Z722,(R (R Z4899 u14 14) u78 78),Z722,Z722⟩,⟨Z1805,(R (R Z6880 u64 64) u128 128),Z1805,Z1805⟩,(R u117 Z2742 117),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4142,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z5718,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2055,(R (R Z7410 u64 64) u128 128),Z2055,Z2055⟩,(R u121 Z2945 121)⟩,⟨⟨Z304,Z4542,Z304,Z304⟩,⟨Z1212,Z6190,Z1212,Z1212⟩,⟨(R u45 Z2351 45),(R (R Z7768 u64 64) u128 128),(R u45 Z2351 45),(R u45 Z2351 45)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z546,(R (R (R Z4796 u14 14) u78 78) u90 90),Z546,Z546⟩,⟨Z1509,Z6550,Z1509,Z1509⟩,Z2639,Z3606⟩,⟨⟨(R Z780 u14 14),Z5007,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u4 Z1838 4),(R (R Z6958 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2760 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4234,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1092,Z5854,Z1092,Z1092⟩,⟨(R u106 Z2177 106),(R Z7513 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z339 4),Z4676,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z6270 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 (R u45 Z2413 45) 47),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u47 (R u45 Z2413 45) 47),(R u47 (R u45 Z2413 45) 47)⟩,Z3376⟩,⟨⟨(R u68 Z586 68),(R (R Z4847 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z6658 u104 104),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2677,Z3692⟩,⟨⟨Z859,Z5127,Z859,Z859⟩,⟨(R u117 Z1913 117),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2808 53),(R (R (R Z3987 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4303 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,Z6022,Z1123,Z1123⟩,⟨(R u47 Z2207 47),(R (R Z7596 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3066⟩,⟨⟨Z387,(R (R Z4734 u14 14) u78 78),Z387,Z387⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z6366 u95 95),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,Z2467,Z3428⟩,⟨⟨Z706,(R (R Z4875 u14 14) u78 78),Z706,Z706⟩,⟨(R u106 Z1743 106),(R (R Z6763 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2713,Z3789⟩,⟨⟨(R Z938 u27 27),(R Z5339 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1970,(R (R Z7127 u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2848 117),(R (R Z4032 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4040 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z954 91),(R Z5402 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1975,(R (R Z7151 u64 64) u128 128),Z1975,Z1975⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z174 68),Z4386,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,Z6038,Z1128,Z1128⟩,⟨Z2230,Z7650,Z2230,Z2230⟩,Z3086⟩,⟨⟨(R u65 Z418 65),(R (R Z4742 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1409,Z6386,Z1409,Z1409⟩,(R (R Z2503 u111 111) u128 128),Z3472⟩,⟨⟨Z711,(R (R Z4887 u14 14) u78 78),Z711,Z711⟩,⟨Z1765,(R (R Z6805 u64 64) u128 128),Z1765,Z1765⟩,Z2718,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z5657,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2029 u111 111),(R (R Z7289 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z250 u14 14),Z4498,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1180 u95 95),Z6140,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2278,(R Z7721 u104 104),Z2278,Z2278⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z514 u27 27),(R (R Z4767 u14 14) u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1472 u61 61),(R (R Z6492 u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2602,Z3568⟩,⟨⟨Z733,(R Z4905 u90 90),Z733,Z733⟩,⟨Z1816,Z6902,Z1816,Z1816⟩,(R u117 Z2748 117),Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4174,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z5751,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z317,Z4598,Z317,Z317⟩,⟨Z1221,Z6218,Z1221,Z1221⟩,⟨Z2388,Z7801,Z2388,Z2388⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R u4 Z557 4),(R (R Z4819 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z6594 u95 95),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,Z2660,Z3635⟩,⟨⟨(R u96 Z790 96),Z5037,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1860 68),Z6980,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2781 117),Z3954⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4258 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,Z5865,Z1101,Z1101⟩,⟨(R u106 Z2184 106),(R Z7537 u95 95),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z347 4),Z4686,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z6310,Z1305,Z1305⟩,(R u47 Z2418 47),Z3386⟩,⟨⟨Z599,(R (R Z4854 u14 14) u78 78),Z599,Z599⟩,⟨(R u1 Z1663 1),Z6674,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2690,Z3729⟩,⟨⟨Z887,Z5164,Z887,Z887⟩,⟨Z1933,Z7042,Z1933,Z1933⟩,(R u53 Z2821 53),(R (R Z4005 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4046 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R Z5406 u90 90),Z966,Z966⟩,⟨(R u47 Z1982 47),Z7173,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨(R u1 Z186 1),Z4402,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z6078 u104 104),Z1135,Z1135⟩,⟨(R Z2238 u111 111),Z7665,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3098⟩,⟨⟨(R u65 Z427 65),(R (R Z4747 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6402,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3495⟩,⟨⟨(R u47 Z715 47),(R (R Z4891 u14 14) u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1788,(R (R Z6828 u64 64) u128 128),Z1788,Z1788⟩,(R u53 Z2732 53),Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4110,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z5693,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2040,(R (R Z7342 u64 64) u128 128),Z2040,Z2040⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z276 u78 78),Z4518,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1189,Z6154,Z1189,Z1189⟩,⟨(R u106 Z2282 106),(R Z7739 u95 95),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3204⟩,⟨⟨(R Z519 u27 27),(R (R Z4777 u14 14) u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1496 u95 95),Z6514,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2609,Z3586⟩,⟨⟨(R Z753 u111 111),(R Z4938 u90 90),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1825 4),(R Z6923 u95 95),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2752 117),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4190 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5806,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2163 106),(R (R Z7485 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2974 121)⟩,⟨⟨Z327,Z4618,Z327,Z327⟩,⟨(R u96 Z1228 96),Z6234,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 (R u45 Z2403 45) 47),(R (R Z7817 u64 64) u128 128),(R u47 (R u45 Z2403 45) 47),(R u47 (R u45 Z2403 45) 47)⟩,Z3352⟩,⟨⟨(R u4 Z564 4),(R (R Z4825 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1573,(R (R Z6628 u64 64) u128 128),Z1573,Z1573⟩,Z2666,Z3645⟩,⟨⟨(R u96 Z803 96),Z5044,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1874 53),(R (R Z6991 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2785 117),(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4278 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,Z5870,Z1113,Z1113⟩,⟨(R u106 Z2188 106),(R (R Z7563 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z361 68),Z4694,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1370 91),Z6342,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u47 Z2455 47),Z3415⟩,⟨⟨(R Z646 u78 78),(R (R Z4858 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1700 65),Z6694,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2697,Z3776⟩,⟨⟨(R Z911 u90 90),Z5184,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1942,(R (R Z7081 u64 64) u128 128),Z1942,Z1942⟩,(R u117 Z2835 117),(R (R Z4016 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4058 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z5412 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u47 Z1995 47),(R Z7193 u95 95),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z208 65),Z4414,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1152,(R (R Z6100 u64 64) u128 128),Z1152,Z1152⟩,⟨Z2242,(R Z7676 u104 104),Z2242,Z2242⟩,Z3102⟩,⟨⟨Z436,(R (R (R Z4752 u14 14) u78 78) u90 90),Z436,Z436⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6430,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3528⟩,⟨⟨Z719,(R (R Z4896 u14 14) u78 78),Z719,Z719⟩,⟨Z1799,Z6861,Z1799,Z1799⟩,(R u117 Z2739 117),Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4122,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z5698,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2047,(R (R (R Z7387 u64 64) u104 104) u128 128),Z2047,Z2047⟩,(R u121 Z2942 121)⟩,⟨⟨Z301,Z4529,Z301,Z301⟩,⟨(R Z1203 u32 32),Z6170,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u45 Z2302 45),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4792 u14 14) u78 78) u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1500,(R (R Z6532 u64 64) u128 128),Z1500,Z1500⟩,Z2623,Z3593⟩,⟨⟨(R (R Z757 u95 95) u111 111),Z4991,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u4 Z1834 4),(R Z6940 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2756 53),Z3879⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4218,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1087,Z5843,Z1087,Z1087⟩,⟨(R u106 Z2174 106),(R Z7503 u95 95),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z332,Z4658,Z332,Z332⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6250,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2409 47),(R (R Z7832 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3359⟩,⟨⟨(R u68 Z580 68),(R (R Z4843 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),Z6646,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2671,Z3689⟩,⟨⟨(R u65 Z840 65),(R Z5082 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2789 117),(R (R Z3984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4296 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,Z6002,Z1118,Z1118⟩,⟨(R u47 Z2196 47),(R (R Z7577 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z372 68),Z4718,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1387 91),Z6354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u47 Z2461 47),Z3424⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4872 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1734 u42 42),(R (R Z6712 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2705,Z3784⟩,⟨⟨(R Z916 u90 90),Z5264,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1967,(R (R Z7117 u64 64) u128 128),Z1967,Z1967⟩,(R u117 Z2845 117),(R (R Z4024 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4086,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5554,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7247 u64 64) u128 128),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z218 65),Z4486,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1176 u95 95),Z6114,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2269 106),(R (R Z7687 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4763 u14 14) u78 78),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1447,Z6466,Z1447,Z1447⟩,Z2581,Z3540⟩,⟨⟨(R u47 Z723 47),(R (R Z4900 u14 14) u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1808,(R (R Z6883 u64 64) u128 128),Z1808,Z1808⟩,(R u117 Z2743 117),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4146,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5724,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2056,(R Z7428 u104 104),Z2056,Z2056⟩,Z2946⟩,⟨⟨Z307,Z4550,Z307,Z307⟩,⟨(R u96 Z1213 96),Z6194,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u45 Z2356 45),(R (R (R (R Z7786 u64 64) u95 95) u104 104) u128 128),(R u45 Z2356 45),(R u45 Z2356 45)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4797 u14 14) u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,Z6562,Z1518,Z1518⟩,Z2646,Z3611⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z5009,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u68 Z1848 68),Z6964,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2761 53),Z3883⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4238,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,Z5856,Z1093,Z1093⟩,⟨(R u106 Z2178 106),Z7520,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z340 4),Z4678,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z6274,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 (R u45 Z2414 45) 47),(R (R Z7845 u64 64) u128 128),(R u47 (R u45 Z2414 45) 47),(R u47 (R u45 Z2414 45) 47)⟩,Z3380⟩,⟨⟨(R u68 Z587 68),(R (R Z4848 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z6666 u104 104),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2678,Z3696⟩,⟨⟨Z864,Z5131,Z864,Z864⟩,⟨Z1924,(R (R Z7030 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2810 53),(R (R (R Z3988 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4306 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z6026 u64 64) u128 128),Z1124,Z1124⟩,⟨Z2219,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2219,Z2219⟩,Z3072⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),Z6370,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2469,Z3430⟩,⟨⟨Z707,(R (R Z4883 u14 14) u78 78),Z707,Z707⟩,⟨Z1744,Z6781,Z1744,Z1744⟩,Z2714,Z3794⟩,⟨⟨(R Z941 u27 27),(R Z5362 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1971 u104 104),(R Z7128 u95 95),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2859,(R (R Z4034 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4042 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,(R Z5403 u90 90),Z956,Z956⟩,⟨(R Z1976 u104 104),(R (R (R Z7162 u64 64) u104 104) u128 128),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨Z175,Z4394,Z175,Z175⟩,⟨Z1129,Z6046,Z1129,Z1129⟩,⟨Z2235,(R (R Z7651 u64 64) u128 128),Z2235,Z2235⟩,Z3088⟩,⟨⟨(R u65 Z421 65),(R (R Z4744 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1410,Z6394,Z1410,Z1410⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3475⟩,⟨⟨(R u47 Z712 47),(R (R Z4888 u14 14) u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1771,Z6821,Z1771,Z1771⟩,(R u53 Z2721 53),Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z5660,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R Z7292 u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2935 121)⟩,⟨⟨Z251,Z4502,Z251,Z251⟩,⟨(R Z1181 u95 95),Z6142,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2279 106),(R (R Z7729 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z515,(R (R Z4770 u14 14) u78 78),Z515,Z515⟩,⟨(R Z1473 u61 61),Z6494,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2605,Z3582⟩,⟨⟨Z736,Z4907,Z736,Z736⟩,⟨Z1817,(R Z6908 u95 95),Z1817,Z1817⟩,(R u117 Z2749 117),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4178,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z5796,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7467 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z321,Z4602,Z321,Z321⟩,⟨(R u96 Z1222 96),Z6226,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2391 106),(R Z7806 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3331⟩,⟨⟨(R u4 Z560 4),(R (R Z4822 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1567,(R (R (R Z6598 u64 64) u95 95) u128 128),Z1567,Z1567⟩,Z2661,Z3641⟩,⟨⟨(R u96 Z792 96),Z5040,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1864 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2782 117),Z3967⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4266 u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1103,Z5866,Z1103,Z1103⟩,⟨(R u106 Z2185 106),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z351 4),Z4688,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1307,Z6322,Z1307,Z1307⟩,(R u47 Z2420 47),Z3390⟩,⟨⟨(R u45 Z615 45),(R (R Z4855 u14 14) u78 78),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2693,Z3732⟩,⟨⟨Z888,Z5172,Z888,Z888⟩,⟨Z1935,(R Z7044 u95 95),Z1935,Z1935⟩,(R u53 Z2822 53),(R (R Z4008 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4047 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R Z5408 u90 90),Z970,Z970⟩,⟨Z1984,(R Z7179 u95 95),Z1984,Z1984⟩,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨(R u65 Z202 65),Z4404,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z6082,Z1137,Z1137⟩,⟨Z2239,(R (R Z7666 u64 64) u128 128),Z2239,Z2239⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4748 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1420 u32 32),Z6410,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3498⟩,⟨⟨Z716,(R (R Z4893 u14 14) u78 78),Z716,Z716⟩,⟨Z1789,(R (R Z6847 u64 64) u128 128),Z1789,Z1789⟩,(R (R u53 Z2736 53) u61 61),Z3828⟩⟩,⟨⟨⟨Z35,Z4114,Z35,Z35⟩,⟨(R u68 Z1010 68),Z5694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2041,(R Z7347 u104 104),Z2041,Z2041⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z279 u78 78),Z4520,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1192,Z6162,Z1192,Z1192⟩,⟨(R u106 Z2284 106),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u91 Z525 91),(R (R Z4783 u14 14) u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1497 u95 95),Z6518,(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2610,Z3587⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R Z4950 u90 90),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u4 Z1827 4),(R (R Z6931 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2753,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4198,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5811,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2164 106),(R (R Z7488 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z328,Z4649,Z328,Z328⟩,⟨Z1231,Z6238,Z1231,Z1231⟩,⟨(R u47 (R u45 Z2404 45) 47),(R Z7821 u104 104),(R u47 (R u45 Z2404 45) 47),(R u47 (R u45 Z2404 45) 47)⟩,Z3353⟩,⟨⟨(R u4 Z566 4),(R (R Z4838 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z6630 u104 104),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,Z2667,Z3647⟩,⟨⟨(R u96 Z804 96),Z5048,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6999,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u117 Z2786 117),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4290 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z5970,Z1114,Z1114⟩,⟨Z2189,(R (R Z7566 u64 64) u128 128),Z2189,Z2189⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z365 68),Z4697,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),(R (R Z6346 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u47 Z2456 47),Z3417⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4869 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1706,(R (R Z6698 u64 64) u128 128),Z1706,Z1706⟩,Z2698,Z3778⟩,⟨⟨Z913,Z5186,Z913,Z913⟩,⟨Z1945,(R Z7086 u95 95),Z1945,Z1945⟩,(R u117 Z2836 117),(R (R Z4021 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5417 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2016,(R (R Z7201 u64 64) u128 128),Z2016,Z2016⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z212 65),Z4418,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,Z6102,Z1153,Z1153⟩,⟨(R Z2264 u42 42),(R (R (R Z7677 u64 64) u104 104) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3103 u128 128)⟩,⟨⟨Z440,(R (R Z4754 u14 14) u78 78),Z440,Z440⟩,⟨(R u91 Z1429 91),Z6434,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3530⟩,⟨⟨(R u47 Z720 47),(R (R Z4897 u14 14) u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1802,(R (R Z6862 u64 64) u128 128),Z1802,Z1802⟩,(R u117 Z2740 117),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4126 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z5699,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2052,(R (R Z7394 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2943 121)⟩,⟨⟨Z302,Z4530,Z302,Z302⟩,⟨(R Z1207 u32 32),Z6174,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2348,(R (R Z7762 u64 64) u128 128),Z2348,Z2348⟩,Z3211⟩,⟨⟨(R u91 Z538 91),(R (R (R Z4793 u14 14) u78 78) u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1505,Z6542,Z1505,Z1505⟩,Z2634,Z3594⟩,⟨⟨Z758,Z4995,Z758,Z758⟩,⟨(R u4 Z1836 4),(R (R Z6945 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2757 53),Z3880⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4226,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1088,Z5845,Z1088,Z1088⟩,⟨(R u106 Z2175 106),Z7510,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2999⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6260 u95 95),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2411 47),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3373⟩,⟨⟨(R u68 Z581 68),(R (R Z4844 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1646 96),(R (R Z6652 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2672,Z3690⟩,⟨⟨(R u65 Z843 65),(R Z5087 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R (R Z7015 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2805,(R (R (R Z3985 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4298 u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R Z6006 u104 104),Z1119,Z1119⟩,⟨Z2197,Z7586,Z2197,Z2197⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z377 68),Z4722,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6358,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,(R u47 Z2463 47),Z3425⟩,⟨⟨(R Z651 u109 109),(R (R Z4873 u14 14) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1735,(R (R Z6730 u64 64) u128 128),Z1735,Z1735⟩,Z2709,Z3786⟩,⟨⟨Z917,Z5304,Z917,Z917⟩,⟨Z1968,(R Z7119 u95 95),Z1968,Z1968⟩,(R u117 Z2846 117),(R (R Z4026 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5567,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2026 u104 104),(R (R Z7256 u64 64) u128 128),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z219 65),Z4489,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1177 u95 95),Z6118,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2270 106),(R Z7688 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u106 Z470 106),(R (R Z4764 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1448,(R Z6470 u104 104),Z1448,Z1448⟩,Z2582,Z3550⟩,⟨⟨(R u47 Z724 47),(R (R Z4901 u14 14) u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1813,Z6899,Z1813,Z1813⟩,(R u117 Z2744 117),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4154,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z5737,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R (R Z7433 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨Z311,Z4552,Z311,Z311⟩,⟨(R u96 Z1216 96),Z6206,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2362,(R (R (R Z7790 u64 64) u95 95) u128 128),Z2362,Z2362⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4798 u14 14) u78 78) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1528 96),(R (R Z6566 u64 64) u128 128),(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2649,Z3613⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5010,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u68 Z1853 68),Z6969,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2762 53),Z3884⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4242,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,Z5859,Z1098,Z1098⟩,⟨(R u106 Z2180 106),(R (R Z7521 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z341 4),Z4681,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,Z6286,Z1299,Z1299⟩,⟨(R u47 (R u45 Z2415 45) 47),(R (R Z7851 u64 64) u128 128),(R u47 (R u45 Z2415 45) 47),(R u47 (R u45 Z2415 45) 47)⟩,Z3382⟩,⟨⟨(R u68 Z589 68),(R (R Z4850 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R (R Z6669 u64 64) u104 104) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2681,Z3725⟩,⟨⟨Z875,Z5137,Z875,Z875⟩,⟨Z1928,(R (R Z7033 u64 64) u128 128),Z1928,Z1928⟩,(R u53 Z2817 53),(R (R Z3993 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4310 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z6028 u64 64) u128 128),Z1125,Z1125⟩,⟨Z2223,(R (R Z7632 u64 64) u128 128),Z2223,Z2223⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6374,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,Z2472,Z3469⟩,⟨⟨Z708,(R (R Z4884 u14 14) u78 78),Z708,Z708⟩,⟨(R u106 Z1749 106),(R Z6787 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2715,Z3800⟩,⟨⟨(R u91 Z945 91),(R Z5368 u90 90),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1972 u104 104),Z7135,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2878,(R (R Z4036 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23555 ok23555)
