import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1693419988264353848) (lf 14765293604) (lf 90117)) (node (lf 99517145063587) (lf 918836587491065914) (lf 99517145063587) (lf 99517145063587)) (node (lf 12752224440) (lf 9150548943038434689100) (lf 12752224440) (lf 12752224440)) (node (lf 122610379350227) (lf 124809335472216) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1187973) (lf 3162395) (lf 14765457464) (lf 1187973)) (node (lf 26941055131685) (lf 1117012563281772634) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 8855464099248444571744) (lf 14564270277) (lf 14564270277)) (node (lf 59930430971941) (lf 127552744914956) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1204243) (lf 3457357) (lf 999920078051590232) (lf 1204243)) (node (lf 11879702701) (lf 7896125292435443646508) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065159878) (lf 1022408384944848918) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9150634525732254580904) (lf 107762072190996) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12550627475) (lf 3424633) (lf 12550627475) (lf 12550627475)) (node (lf 7986470951) (lf 1008905279020630068) (lf 7986470951) (lf 7986470951)) (node (lf 48934106488855) (lf 1044959919260631078) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 891809487940616224) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1204359) (lf 2056411) (lf 990896382766727206) (lf 1204359)) (node (lf 6912548903) (lf 963882479503720524) (lf 6912548903) (lf 6912548903)) (node (lf 55530505150531) (lf 1144050658485141580) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025195735) (lf 15235530846) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5033385995) (lf 3260709) (lf 8560226102284798001212) (lf 5033385995)) (node (lf 103915460059277) (lf 139653010202720) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794251) (lf 1144050660229972070) (lf 1794251) (lf 1794251)) (node (lf 65427989127239) (lf 7231952417295469838350) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 7748434236364146507923) (lf 3227993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1144034163662995500) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 1022431474957811738) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056429) (lf 90170020102166) (lf 2056429) (lf 2056429))) (node (node (lf 120958896783508) (lf 810742499852582956) (lf 120958896783508) (lf 120958896783508)) (node (lf 16711622825) (lf 9150593965840568942644) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 1022424879901212728) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 936853181466918944) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1220741) (lf 3326211) (lf 103365904662576) (lf 1220741)) (node (lf 3825541157) (lf 126450682986501) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878448541828) (lf 139654620708948) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1827031) (lf 82472767504396) (lf 1827031) (lf 1827031))) (node (node (lf 11611021453) (lf 3522869) (lf 990910678028714046) (lf 11611021453)) (node (lf 1433647) (lf 1080990363332509798) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 124809334849548) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731273498697) (lf 675621310113693716) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 33538661720085) (lf 1144013273075974190) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353681) (lf 118753900298272) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 108861718052886) (lf 7584194637) (lf 7584194637))) (node (node (lf 122058542629014) (lf 810743599364210734) (lf 122058542629014) (lf 122058542629014)) (node (lf 9224227823600260169882) (lf 1008908577555513402) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348761) (lf 999902478013808700) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 14496235552) (lf 2023635) (lf 2023635)))) (node (node (node (lf 598023) (lf 3162383) (lf 8191201146618365050936) (lf 598023)) (node (lf 3154485291) (lf 1035945568885194759) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1144040763551432790) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 990888684440387596) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2214731791) (lf 3162431) (lf 118760409858116) (lf 2214731791)) (node (lf 105015105872015) (lf 8412499018511429255212) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 124804502126612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835916005) (lf 90169885884436) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416393365) (lf 3441003) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 1144040760867078190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 1022431475628900388) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211047) (lf 990895282449776666) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476967587) (lf 98961684070407) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 8855464078357723643962) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 16845930564) (lf 136904298930377) (lf 136904298930377)) (node (lf 991351) (lf 8560118002699601379364) (lf 991351) (lf 991351))))) (node (node (node (node (lf 548871) (lf 136905775325369) (lf 8560081975002093977638) (lf 548871)) (node (lf 99517413531813) (lf 1026922978548154426) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 8855446073854818779212) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029609626) (lf 15235481688) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1253521) (lf 3178785) (lf 7969849227131725791292) (lf 1253521)) (node (lf 33538393350157) (lf 1026943867054456839) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 9150621011627589025888) (lf 15638143177) (lf 15638143177)) (node (lf 13134568224772871192612) (lf 990876589946519566) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5570207763) (lf 3244369) (lf 127557845188696) (lf 5570207763)) (node (lf 16174686383) (lf 1008900880974118956) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065127054) (lf 1022431474689376278) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 893027) (lf 118757188632596) (lf 893027) (lf 893027))) (node (node (lf 10403094669) (lf 3219847) (lf 10403094669) (lf 10403094669)) (node (lf 11437512784544167936022) (lf 8265105214304626065460) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 65427317907479) (lf 1022420481317765168) (lf 65427317907479) (lf 65427317907479)) (node (lf 13577312605488242360368) (lf 846777889042399264) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1335435) (lf 3113020) (lf 107763280150566) (lf 1335435)) (node (lf 127005338427555) (lf 1035940071326973957) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042054213) (lf 1026943867054456916) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321431) (lf 639588115048153100) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3440941) (lf 118759872987196) (lf 13624254603)) (node (lf 103915728511117) (lf 1035953267547095140) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1022399588180606988) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 103363622961166) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10182836929063844724740) (lf 3391835) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 1144037462197927980) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 124809334964250) (lf 14027432081) (lf 14027432081)) (node (lf 2056431) (lf 91269531746326) (lf 2056431) (lf 2056431))) (node (node (lf 10403111055) (lf 963864884028997639) (lf 10403111055) (lf 10403111055)) (node (lf 34638710399003) (lf 9150611980239078457396) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571270) (lf 1022439173552586808) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974899) (lf 12751192096) (lf 974899) (lf 974899)))) (node (node (node (lf 122887) (lf 3178761) (lf 8560172052492199690288) (lf 122887)) (node (lf 7046897705) (lf 17046339589) (lf 7046897705) (lf 7046897705)) (node (lf 12027736542807803314182) (lf 8855419057754612645974) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690018385) (lf 792710503452639244) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1215980696489771014) (lf 3178809) (lf 14765506622) (lf 1215980696489771014)) (node (lf 34637904994319) (lf 139653412601861) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 15234859020) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454227529) (lf 84672327663636) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214797335) (lf 3457381) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447603) (lf 139649654358062) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107603027) (lf 124809468690464) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 999920073622405142) (lf 7315693613) (lf 7315693613))) (node (node (lf 158331889188880) (lf 963865986829303854) (lf 158331889188880) (lf 158331889188880)) (node (lf 4094124077) (lf 8265105217603160948794) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 15235252284) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056371) (lf 15570108448) (lf 2056371) (lf 2056371)))) (node (node (node (lf 204817) (lf 3326223) (lf 104465953177656) (lf 204817)) (node (lf 3959775243) (lf 1117010364258517078) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 8412724223781565628506) (lf 7047028807) (lf 7047028807)) (node (lf 123709823844560) (lf 990893082486964236) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 3288473613) (lf 3457347) (lf 8560226107782356140102) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 810742496564248620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988999) (lf 1022418280415428628) (lf 14966988999) (lf 14966988999)) (node (lf 136904835915977) (lf 7010591491709087449108) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 7527109350565335220276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531272257522516036) (lf 1044959919126413348) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114734831) (lf 108861986488346) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013887651) (lf 1026919680013271092) (lf 12013887651) (lf 12013887651)) (node (lf 1564859) (lf 9150620990736868098106) (lf 1564859) (lf 1564859)) (node (lf 1117015867454570648) (lf 1022439174492110918) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114800375) (lf 990895283120865316) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 286739) (lf 136904835801273) (lf 990893084231794726) (lf 286739)) (node (lf 6641602578041397330052) (lf 1035930175722176519) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 8855464088253328293964) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 138003609256030) (lf 15101305051) (lf 15101305051))) (node (node (lf 1646745) (lf 3326241) (lf 7674728343549600366652) (lf 1646745)) (node (lf 90673421184014633310388236) (lf 1035951068658057312) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5167996939) (lf 1144050659827318880) (lf 5167996939) (lf 5167996939)) (node (lf 130307497435301) (lf 120955808776206) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10403094675) (lf 3424597) (lf 127558247841886) (lf 10403094675)) (node (lf 11879686289) (lf 8043744281021662281772) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 1044959918186889238) (lf 62128917192781) (lf 62128917192781)) (node (lf 909387) (lf 127553281785876) (lf 909387) (lf 909387))) (node (node (lf 14832328845) (lf 3441021) (lf 14832328845) (lf 14832328845)) (node (lf 8120639541) (lf 1144031965176578100) (lf 8120639541) (lf 8120639541)) (node (lf 122610110882003) (lf 1022435874480783408) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057856721) (lf 999900278654697504) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597603) (lf 1148555360443678910) (lf 118758396592166) (lf 1597603)) (node (lf 1035923583082487942) (lf 139651668041804) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115941660810297348) (lf 1080989262411497556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114603743) (lf 5682263784414951669772) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 3408175) (lf 127555966140476) (lf 1155085)) (node (lf 130303739076749) (lf 1080989263955099748) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1022408384273760268) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 990900779202691086) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268876947) (lf 3539291) (lf 10268876947) (lf 10268876947)) (node (lf 837768498751226002) (lf 1144039661221216300) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101206673) (lf 124805710135328) (lf 15101206673) (lf 15101206673)) (node (lf 1859755) (lf 101165136543766) (lf 1859755) (lf 1859755))) (node (node (lf 14966546575) (lf 1035922479140667397) (lf 14966546575) (lf 14966546575)) (node (lf 11584834533905444192282) (lf 1144040761269731380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798002144061472918) (lf 855787289937690684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1666396739890462770) (lf 1044942872669356064) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1171591) (lf 3293449) (lf 990906279042613296) (lf 1171591)) (node (lf 15637749927) (lf 981902372551442437) (lf 15637749927) (lf 15637749927)) (node (lf 14430052551) (lf 8855446079352376918102) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457315920) (lf 6936714439023520940044) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1187983) (lf 3309881) (lf 990900782826569796) (lf 1187983)) (node (lf 91277957943849737030778894) (lf 1117024657909678192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 1022413881966198798) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642313) (lf 846758097832902676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3825410069) (lf 3424615) (lf 3825410069) (lf 3825410069)) (node (lf 99517816152213) (lf 1144034163797213230) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 2056224) (lf 6107586627) (lf 6107586627)) (node (lf 16175177957) (lf 792718200034033690) (lf 16175177957) (lf 16175177957))) (node (node (lf 1297089471455625232) (lf 1035923580733145134) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107373) (lf 8265123232001670463546) (lf 12685107373) (lf 12685107373)) (node (lf 103971162662587912732344344) (lf 1022435875420307518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9224480056518695862450) (lf 6789194542823244169252) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 598041) (lf 3277077) (lf 7969930289725995352120) (lf 598041)) (node (lf 11611234443) (lf 139652338728967) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 1144037465284935770) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 104463000387596) (lf 811075) (lf 811075))) (node (node (lf 5436219409) (lf 3342661) (lf 14765572166) (lf 5436219409)) (node (lf 26941189365777) (lf 8486313016404165951532) (lf 26941189365777) (lf 26941189365777)) (node (lf 14966988943) (lf 1022431474555158548) (lf 14966988943) (lf 14966988943)) (node (lf 132506789388457) (lf 8560117993903508357140) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1270064574753816586) (lf 3359091) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825623063) (lf 8855274923874838855732) (lf 3825623063) (lf 3825623063)) (node (lf 1761367) (lf 1022418281623388198) (lf 1761367) (lf 1761367)) (node (lf 1958119) (lf 999920073890840602) (lf 1958119) (lf 1958119))) (node (node (lf 29140078338083) (lf 1035926879268028468) (lf 29140078338083) (lf 29140078338083)) (node (lf 2089151) (lf 1144050657277182010) (lf 2089151) (lf 2089151)) (node (lf 1794139) (lf 1022435876628267088) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 107763145932836) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1204357) (lf 9187586568371679461560) (lf 7231970444888118886438) (lf 1204357)) (node (lf 8412526040113757855876) (lf 139650459451399) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 1859804) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3506467) (lf 108864268189756) (lf 1006739467)) (node (lf 97318390292645) (lf 1117015861816655968) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 1144046262049177700) (lf 13758980291) (lf 13758980291)) (node (lf 8707908163813707907236) (lf 91268994875406) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 8855401020266358947884) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 1022408385213284378) (lf 62128917192721) (lf 62128917192721)) (node (lf 614443) (lf 972859988789952534) (lf 614443) (lf 614443))) (node (node (lf 14832607381) (lf 3383707) (lf 14832607381) (lf 14832607381)) (node (lf 12416622761) (lf 1144034164199866420) (lf 12416622761) (lf 12416622761)) (node (lf 135804653084887) (lf 11811971120) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587536) (lf 972880879511109664) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 172037) (lf 3162371) (lf 127554489745446) (lf 172037)) (node (lf 3288670247) (lf 123151745449991) (lf 3288670247) (lf 3288670247)) (node (lf 125907840344261) (lf 1117019159478976596) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 7231790286609372577804) (lf 17114587355) (lf 17114587355))) (node (node (lf 9887797121270128132100) (lf 3309873) (lf 7969930293024530235454) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 139653278638180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124496039062568972) (lf 1130511268005314572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9076870067985174806694) (lf 118756785979406) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 1144050656337657900) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 124807186710560) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444023323630321834) (lf 104463671476246) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14966841495) (lf 139649519812613) (lf 14966841495) (lf 14966841495)) (node (lf 9224227824150620029098) (lf 7896125300132025040954) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106603593) (lf 1022431477239513148) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007251) (lf 13288128544) (lf 2007251) (lf 2007251)))) (node (node (node (lf 57349) (lf 3244301) (lf 122057602613296) (lf 57349)) (node (lf 12416589993) (lf 1008923970718318597) (lf 12416589993) (lf 12416589993)) (node (lf 15503777987) (lf 8855464093750886432854) (lf 15503777987) (lf 15503777987)) (node (lf 123710025212121) (lf 91268860657676) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11745222795) (lf 3506491) (lf 8560226106682844512324) (lf 11745222795)) (node (lf 97318524477583) (lf 139654083960944) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1022435872199081998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807751456828358694338600) (lf 7010501419716539875348) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5973155865) (lf 3260777) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025317) (lf 9150593962542034059310) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1022420480512458788) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 6936723453919357091866) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885984291) (lf 139649654046727) (lf 2885984291) (lf 2885984291)) (node (lf 12685058221) (lf 8486511182484352008250) (lf 12685058221) (lf 12685058221)) (node (lf 136904298930391) (lf 16845881406) (lf 136904298930391) (lf 136904298930391)) (node (lf 136355885383860) (lf 6936804524210208047140) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 1187975) (lf 3211543) (lf 8191327247407931654200) (lf 1187975)) (node (lf 12550758563) (lf 1008926172358901850) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 9150666044325327929434) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 114358605185036) (lf 1859779) (lf 1859779))) (node (node (lf 11879456909) (lf 3260743) (lf 118761215164496) (lf 11879456909)) (node (lf 62125695672337) (lf 8412553061706957799468) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966939791) (lf 15234924564) (lf 14966939791) (lf 14966939791)) (node (lf 136905372803241) (lf 103364025614356) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1794203) (lf 3506547) (lf 1794203) (lf 1794203)) (node (lf 3825524759) (lf 8855355988668131672116) (lf 3825524759) (lf 3825524759)) (node (lf 52232775721031) (lf 1022431475763118118) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958063) (lf 846766893925957664) (lf 1958063) (lf 1958063))) (node (node (lf 55528894341157) (lf 139650056749061) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341489) (lf 8265105227498765598796) (lf 12819341489) (lf 12819341489)) (node (lf 1558297154224275530) (lf 13959454800) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 66528440295513) (lf 8191327236412815376420) (lf 66528440295513) (lf 66528440295513)))))) (node (node (node (node (node (lf 548869) (lf 13872496543862660726840) (lf 122056797306916) (lf 548869)) (node (lf 99517413499043) (lf 102263507550266) (lf 99517413499043) (lf 99517413499043)) (node (lf 12752224432) (lf 1144031966787190860) (lf 12752224432) (lf 12752224432)) (node (lf 122610379350171) (lf 1022439175700070488) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1253509) (lf 3195163) (lf 122058139484216) (lf 1253509)) (node (lf 24741897609229) (lf 139652607549530) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 9150612004428334268512) (lf 15638012101) (lf 15638012101)) (node (lf 57731139018789) (lf 81373390077966) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1543675923) (lf 3490125) (lf 14765719640) (lf 1543675923)) (node (lf 11879702697) (lf 8265060173910305767468) (lf 11879702697) (lf 11879702697)) (node (lf 999913480043151502) (lf 1022413882503069718) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150666052579047833768) (lf 108861583835156) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14698111123) (lf 3449251) (lf 14698111123) (lf 14698111123)) (node (lf 11437512784544570687526) (lf 1116991671688134708) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 52232641470487) (lf 15235072038) (lf 52232641470487) (lf 52232641470487)) (node (lf 13577312605488510992464) (lf 936845484885409824) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1335431) (lf 2056379) (lf 8191210143922015158310) (lf 1335431)) (node (lf 6912598055) (lf 1008918473160097797) (lf 6912598055) (lf 6912598055)) (node (lf 55531042021443) (lf 1026938369496236116) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321435) (lf 16846143582) (lf 15101321435) (lf 15101321435))) (node (node (lf 9597722763) (lf 3309861) (lf 114361826410556) (lf 9597722763)) (node (lf 103915728511141) (lf 139653009899527) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 1144050660901060720) (lf 1663115) (lf 1663115)) (node (lf 57731273252903) (lf 101164599672846) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1220629) (lf 3277145) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 8486511174787770613804) (lf 483379) (lf 483379)) (node (lf 14027432137) (lf 972862188551864346) (lf 14027432137) (lf 14027432137)) (node (lf 1941707) (lf 7305658333195195957270) (lf 1941707) (lf 1941707))) (node (node (lf 120958896783500) (lf 837764097616855084) (lf 120958896783500) (lf 120958896783500)) (node (lf 16711622809) (lf 1144037462734798900) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 1022425979412856888) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085497268139327664) (lf 972881979022753824) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1351813) (lf 3416479) (lf 104465416306736) (lf 1351813)) (node (lf 7046766629) (lf 126452763508820) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878649892996) (lf 8265123247394833252438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587351) (lf 6493947545257412608012) (lf 17114587351) (lf 17114587351))) (node (node (lf 13758505101) (lf 3408183) (lf 8191327250706466537534) (lf 13758505101)) (node (lf 34637904994347) (lf 1080990363466727526) (lf 34637904994347) (lf 34637904994347)) (node (lf 121509793849485) (lf 1022439170599796748) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642343) (lf 6789077440436839301140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 963853893275631750) (lf 3375461) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363464596172608782372) (lf 1144016571610906670) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8855446076609772716176) (lf 124809065988128) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194605) (lf 114359276273686) (lf 7584194605) (lf 7584194605))) (node (node (lf 122058542629006) (lf 837765197128482862) (lf 122058542629006) (lf 122058542629006)) (node (lf 1548349) (lf 1080966172667183162) (lf 1548349) (lf 1548349)) (node (lf 66526426882073) (lf 1022439173821022268) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023603) (lf 122060555403296) (lf 2023603) (lf 2023603)))) (node (node (node (lf 139269) (lf 3211535) (lf 103366441533496) (lf 139269)) (node (lf 3959791659) (lf 1035945571099918422) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 9150666042126304673878) (lf 4899528773) (lf 4899528773)) (node (lf 123709958095064) (lf 96766418878476) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 3288473615) (lf 3350935) (lf 999920076709412932) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 8486285994806401679404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415751) (lf 1022407285298987028) (lf 14027415751) (lf 14027415751)) (node (lf 136905372803303) (lf 6936723450620822208532) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14563877013) (lf 3457387) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 9150666020136072118318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 1022435873675477028) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584210991) (lf 103364428267546) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013838499) (lf 963869282075574279) (lf 12013838499) (lf 12013838499)) (node (lf 4228341807) (lf 9150611983537613340730) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930329) (lf 1022431477910601798) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 101166076067876) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 155659) (lf 136905641238745) (lf 96768163708966) (lf 155659)) (node (lf 125905692598437) (lf 1026922978682372154) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 9150593979034708475980) (lf 4765294659) (lf 4765294659)) (node (lf 9224362949183415074970) (lf 16846094424) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1384593) (lf 3211553) (lf 990896384243122236) (lf 1384593)) (node (lf 33538124849165) (lf 1026943869403299936) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 1144040764222521440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307766132933) (lf 84671925010446) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812127763) (lf 3260753) (lf 1044957174105440350) (lf 1812127763)) (node (lf 132503030849681) (lf 1026915279752036396) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071978770662473870) (lf 1022435872735952918) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893003) (lf 1044956069761974292) (lf 893003) (lf 893003))) (node (node (lf 12684845205) (lf 3375485) (lf 12684845205) (lf 12684845205)) (node (lf 1515577) (lf 8486466143189543338036) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1022424879364341808) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312604388730732592) (lf 936849882931986464) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1597579) (lf 25502253116) (lf 108862791794726) (lf 1597579)) (node (lf 783718705347707014) (lf 139651667558405) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55531042086981) (lf 1117015860944044116) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 6493893502061884063756) (lf 15101321431) (lf 15101321431))) (node (node (lf 10403045515) (lf 3457325) (lf 999920076172542012) (lf 10403045515)) (node (lf 130304812916909) (lf 1035953267681312868) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921925) (lf 1022401787203895308) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 990896381156114446) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182981044251920580612) (lf 3440987) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 8486529189186280128556) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 15234973722) (lf 15101206729) (lf 15101206729)) (node (lf 1958091) (lf 96767089967126) (lf 1958091) (lf 1958091))) (node (node (lf 12819062935) (lf 1008900880973791237) (lf 12819062935) (lf 12819062935)) (node (lf 34638576050203) (lf 1144039661758087220) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 1044959920468590648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 891820483057057824) (lf 811091) (lf 811091)))) (node (node (node (lf 188423) (lf 3211529) (lf 107763951239216) (lf 188423)) (node (lf 11342766245) (lf 17046741076) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 1144034166481567830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 936825693675978764) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9961448974183116652550) (lf 3211577) (lf 122058542137406) (lf 9961448974183116652550)) (node (lf 61027123601455) (lf 139653412855910) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960662733) (lf 16845471756) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454227497) (lf 738671705165398036) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3825410071) (lf 3506533) (lf 3825410071) (lf 3825410071)) (node (lf 101716973740197) (lf 8043744282121173909550) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933443) (lf 127558583386144) (lf 5704933443) (lf 5704933443)) (node (lf 893005) (lf 14765178902) (lf 893005) (lf 893005))) (node (node (lf 1297089471455625232) (lf 981880385204600878) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094074925) (lf 8486466146488078221370) (lf 4094074925) (lf 4094074925)) (node (lf 66526426865689) (lf 16845865020) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 6789149506826970382372) (lf 1859795) (lf 1859795)))) (node (node (node (lf 335889) (lf 3178773) (lf 990899682509619256) (lf 335889)) (node (lf 11745468587) (lf 1117010363385823239) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 8486511200076538052698) (lf 5436416069) (lf 5436416069)) (node (lf 1859683) (lf 101164465455116) (lf 1859683) (lf 1859683))) (node (node (lf 5435957261) (lf 3195205) (lf 114362497499206) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 7896017206044386557996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730823) (lf 1022420479438716948) (lf 16040730823) (lf 16040730823)) (node (lf 136904835915945) (lf 7674674278363839266836) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424645268) (lf 837768492375031860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531272257522515988) (lf 15235055652) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1974511) (lf 114359544709146) (lf 1974511) (lf 1974511))) (node (node (lf 8338730055520019054755) (lf 1026919677798285319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 1144040761672384570) (lf 17114325179) (lf 17114325179)) (node (lf 1117012018962432152) (lf 1044959921408114758) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130791) (lf 103365099356196) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 548883) (lf 1121531563521933528) (lf 8560118003799113007142) (lf 548883)) (node (lf 8412490009117514285188) (lf 1080966174076698682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 127558113624163) (lf 14832853197) (lf 14832853197))) (node (node (lf 1646761) (lf 3359011) (lf 990899682778054716) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 1080987063388209157) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521091) (lf 9150621013826612281444) (lf 6107521091) (lf 6107521091)) (node (lf 134705543946405) (lf 9529720846) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 12013707411) (lf 3473749) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 8265105209906579554348) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395921) (lf 15234940950) (lf 53331750395921) (lf 53331750395921)) (node (lf 909355) (lf 990876590483390486) (lf 909355) (lf 909355))) (node (node (lf 14832607387) (lf 3473789) (lf 14832607387) (lf 14832607387)) (node (lf 8120639529) (lf 8265123228703135580212) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 120958091026480) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856689) (lf 12348489760) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443547838) (lf 999920074696146982) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 117653516222471) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342723) (lf 1117018059967332436) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070935) (lf 666609712812425228) (lf 14967070935) (lf 14967070935))) (node (node (lf 9887652990688889487364) (lf 3457327) (lf 990899682912272446) (lf 9887652990688889487364)) (node (lf 130304812884109) (lf 1117018060839911524) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386436) (lf 1022413881831981068) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9076870068535266394278) (lf 108861181181966) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12147925139) (lf 3162463) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1144040760732860460) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 124806381305888) (lf 16174948497) (lf 16174948497)) (node (lf 2056395) (lf 990895282181341206) (lf 2056395) (lf 2056395))) (node (node (lf 14966841499) (lf 1035922481221517356) (lf 14966841499) (lf 14966841499)) (node (lf 103916399648923) (lf 9150666023434607001652) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 1022421581634715708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 13153894432) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1237127) (lf 3326217) (lf 114361021104176) (lf 1237127)) (node (lf 11879653541) (lf 981902375437156438) (lf 11879653541) (lf 11879653541)) (node (lf 15503794375) (lf 9150593984532266614870) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457315872) (lf 7674584201973245181964) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11745239183) (lf 3359035) (lf 8560181070686570725444) (lf 11745239183)) (node (lf 97318524510375) (lf 1117024658043895920) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 1022420479036063758) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642281) (lf 972858889278324756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5972893717) (lf 3457383) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447589) (lf 8412724199592309817390) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 1022408385884373028) (lf 6107586579) (lf 6107586579)) (node (lf 16175177933) (lf 120956614082586) (lf 16175177933) (lf 16175177933))) (node (node (lf 1297089471455625232) (lf 1080959577006932014) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548475) (lf 8486484160886587736122) (lf 1548475) (lf 1548475)) (node (lf 103972048137830297584074776) (lf 120959030550590) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114405) (lf 7674638258362913259556) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 598057) (lf 3293461) (lf 8191291218610912624696) (lf 598057)) (node (lf 11745452195) (lf 139652339130454) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 8855464095949909688410) (lf 7047094345) (lf 7047094345)) (node (lf 811043) (lf 990899679556829196) (lf 811043) (lf 811043))) (node (node (lf 9731956877) (lf 3162439) (lf 122059079008326) (lf 9731956877)) (node (lf 62125695688749) (lf 1144013272941756460) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730767) (lf 1022435872601735188) (lf 16040730767) (lf 16040730767)) (node (lf 136904835899593) (lf 101165002326036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269907) (lf 3391859) (lf 1269907) (lf 1269907)) (node (lf 4228325415) (lf 9150422829054728552500) (lf 4228325415) (lf 4228325415)) (node (lf 52232775721043) (lf 1022420480646676518) (lf 52232775721043) (lf 52232775721043)) (node (lf 16040911023) (lf 14765211674) (lf 16040911023) (lf 16040911023))) (node (node (lf 55528894275619) (lf 1080962875541815348) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 963882476215369804) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 124809335406672) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335429) (lf 1121531562716496056) (lf 7969840207837843128358) (lf 1335429)) (node (lf 1368103) (lf 139650460082234) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1144040762880344140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034775) (lf 2056412) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1812045835) (lf 3178789) (lf 7969930291925018607676) (lf 1812045835)) (node (lf 103915728511147) (lf 1117015860944044039) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 1144050660095754340) (lf 14698520779) (lf 14698520779)) (node (lf 9003056068993060733092) (lf 7674638246268285353998) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (node (lf 8855234388183685070992) (lf 9150548925446248644652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396644407632368042000) (lf 1022413882771505178) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13355938164704931299370) (lf 120956345647126) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14832607373) (lf 126452897726469) (lf 14832607373) (lf 14832607373)) (node (lf 12416622745) (lf 8412724202890844700724) (lf 12416622745) (lf 12416622745)) (node (lf 122610110881943) (lf 15235153968) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 120958896013344) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 303109) (lf 3195139) (lf 8560118009296671146032) (lf 303109)) (node (lf 3825541159) (lf 123154362794068) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 139653412601940) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827035) (lf 990873291277369356) (lf 1827035) (lf 1827035))) (node (node (lf 9887797121270329483268) (lf 3375413) (lf 990906279982137406) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 139653278367751) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531337228) (lf 1022425976460066828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1908841) (lf 14765113358) (lf 1908841) (lf 1908841))) (node (node (lf 10256777027746147745798) (lf 3408225) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 8412526041208705155118) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 124807723647008) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 990899680227917846) (lf 1941613) (lf 1941613))) (node (node (lf 14966841487) (lf 139649520541740) (lf 14966841487) (lf 14966841487)) (node (lf 9224227824150620029082) (lf 8265060181606887161914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426882133) (lf 1022435875286089788) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 120960238354464) (lf 2007219) (lf 2007219)))) (node (node (node (lf 139271) (lf 3260685) (lf 127555160834096) (lf 139271)) (node (lf 15637815465) (lf 1026938369496236039) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044291) (lf 1144039664039788630) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212113) (lf 7231916387398939181068) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433743) (lf 3522875) (lf 114362363281476) (lf 1433743)) (node (lf 105015240155279) (lf 139654620815480) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 15234875406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751488355205487591464) (lf 7231862348601457147924) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268893333) (lf 3309929) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025301) (lf 1144037462332145710) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569923) (lf 1022421580024102948) (lf 14698569923) (lf 14698569923)) (node (lf 15906480301) (lf 91269800181786) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422855203) (lf 139649654775854) (lf 3422855203) (lf 3422855203)) (node (lf 1548469) (lf 8855446063959214129210) (lf 1548469) (lf 1548469)) (node (lf 123709622509721) (lf 1022431477776384068) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023543) (lf 7010591500505180471332) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1253511) (lf 3227927) (lf 118759604551736) (lf 1253511)) (node (lf 12550758539) (lf 1035947767908483077) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 1144046261378089050) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 118756651761676) (lf 1859747) (lf 1859747))) (node (node (lf 14026940557) (lf 3293511) (lf 14765654096) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 8486340038001930223660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966907023) (lf 16845537300) (lf 14966907023) (lf 14966907023)) (node (lf 9150666052579048063176) (lf 990896381558767636) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12550627475) (lf 3252619) (lf 12550627475) (lf 12550627475)) (node (lf 4228276263) (lf 9150503893848021368884) (lf 4228276263) (lf 4228276263)) (node (lf 65427317923927) (lf 1022435873809694758) (lf 65427317923927) (lf 65427317923927)) (node (lf 1974385) (lf 11006148640) (lf 1974385) (lf 1974385))) (node (node (lf 88253503491431971867082756) (lf 139650057412660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819308721) (lf 8412679180088710447180) (lf 12819308721) (lf 12819308721)) (node (lf 1558297154224275482) (lf 15235416144) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 66527500640313) (lf 118758262374436) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 90119) (lf 1693419987324829752) (lf 127554355527716) (lf 90119)) (node (lf 125905692565667) (lf 981886982274367546) (lf 125905692565667) (lf 125905692565667)) (node (lf 12752191664) (lf 1144034165810479180) (lf 12752191664) (lf 12752191664)) (node (lf 9224371956933029675210) (lf 1044959922616074328) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1384581) (lf 3244315) (lf 127555697705016) (lf 1384581)) (node (lf 33538393350181) (lf 139652607197191) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 1144039664710877280) (lf 14564335817) (lf 14564335817)) (node (lf 13134568226422340206660) (lf 990874390923231246) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1812111379) (lf 3178833) (lf 8560289168072744091736) (lf 1812111379)) (node (lf 132503030849705) (lf 1144026467081486380) (lf 132503030849705) (lf 132503030849705)) (node (lf 1071971074081079438) (lf 1022420479572934678) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9150666052578913616040) (lf 114359142055956) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14698111115) (lf 3473785) (lf 14698111115) (lf 14698111115)) (node (lf 11437512784544570687510) (lf 139650057011252) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 65427317907527) (lf 16845684774) (lf 65427317907527) (lf 65427317907527)) (node (lf 13577312605488510992432) (lf 120958090608672) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1597575) (lf 3113068) (lf 8560145025396877279270) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1008918475777507404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 139652338729044) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862875) (lf 15571116136) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 10403029131) (lf 3227943) (lf 990910677894496316) (lf 10403029131)) (node (lf 97318390243469) (lf 139653010219104) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 1022395190134030348) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798918) (lf 7231970431693979353102) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46732801122323) (lf 3342681) (lf 46732801122323) (lf 46732801122323)) (node (lf 417827) (lf 8855446056262632734764) (lf 417827) (lf 417827)) (node (lf 15101206733) (lf 1022435873004388378) (lf 15101206733) (lf 15101206733)) (node (lf 1941675) (lf 990883187553255446) (lf 1941675) (lf 1941675))) (node (node (lf 990895282450497676) (lf 837764092583575559) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1116994424494424216) (lf 8486529193584326639668) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122609976533143) (lf 1022431476971077688) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 120959030247456) (lf 974947) (lf 974947)))) (node (node (node (lf 1613957) (lf 3514795) (lf 7305793455477668479024) (lf 1613957)) (node (lf 3825606697) (lf 136348368306260) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 8412697199984778100822) (lf 1630279) (lf 1630279)) (node (lf 2089183) (lf 84671790792716) (lf 2089183) (lf 2089183))) (node (node (lf 13758734477) (lf 3424567) (lf 118760007204926) (lf 13758734477)) (node (lf 34637904994343) (lf 1117019159478976517) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 1044959917515800588) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243881) (lf 990874391325884436) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1253401) (lf 3391845) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782356) (lf 7896125293534955274286) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1728595) (lf 14764761120) (lf 1728595) (lf 1728595)) (node (lf 893029) (lf 990910675344359446) (lf 893029) (lf 893029))) (node (node (lf 122058542596238) (lf 95666437783598) (lf 122058542596238) (lf 122058542596238)) (node (lf 33539064504365) (lf 1116994970223018042) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287332425) (lf 1044959920737026108) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056419) (lf 1802272) (lf 2056419) (lf 2056419)))) (node (node (node (lf 204805) (lf 3244303) (lf 7969849224932702535736) (lf 204805)) (node (lf 3959808043) (lf 1080981567239487574) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 1144046261109653590) (lf 5436416071) (lf 5436416071)) (node (lf 123709958095056) (lf 6936804511016068513804) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5435957263) (lf 3547567) (lf 14765555780) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 8855220876281263800364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966989003) (lf 1022408384810631188) (lf 14966989003) (lf 14966989003)) (node (lf 132506789404873) (lf 91269397528596) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14564139161) (lf 3285391) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424759956) (lf 1144046258425298990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 124809335046180) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 990896381961420826) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476983971) (lf 981883683739484212) (lf 11476983971) (lf 11476983971)) (node (lf 174826577149998) (lf 1144039662160740410) (lf 174826577149998) (lf 174826577149998)) (node (lf 1117015867454570696) (lf 1022435875957178438) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974951) (lf 7010609514903689986084) (lf 974951) (lf 974951))))) (node (node (node (node (lf 286731) (lf 136905641238713) (lf 7231952430489609371686) (lf 286731)) (node (lf 125906229469349) (lf 1035930175722176517) (lf 125906229469349) (lf 125906229469349)) (node (lf 97322144410151951708749891) (lf 1144037464345411660) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9224371956382669815962) (lf 122060555444318) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1646737) (lf 3244321) (lf 8560145037491505184828) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 1035951066443415557) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 134705812644037) (lf 792711602964267022) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3422773267) (lf 3342673) (lf 14899970142) (lf 3422773267)) (node (lf 11879686313) (lf 1116987273641623596) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 124809334931478) (lf 1712209) (lf 1712209)) (node (lf 892971) (lf 14765162516) (lf 892971) (lf 892971))) (node (node (lf 14832328853) (lf 3391869) (lf 14832328853) (lf 14832328853)) (node (lf 3825639465) (lf 8855401024664405458996) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 1022431476434206768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 972878680487821344) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1335443) (lf 25502253116) (lf 114360350015526) (lf 1335443)) (node (lf 8486285992611741450374) (lf 139651668025420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 139653009899604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114603743) (lf 7674485122781442850828) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476787339) (lf 3522861) (lf 14765490236) (lf 11476787339)) (node (lf 130304007577741) (lf 1080989263820882020) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 124803965255692) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 104463134605326) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840614172431630340) (lf 3473755) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 8855464070661142249516) (lf 12550824099) (lf 12550824099)) (node (lf 16174948553) (lf 16845586458) (lf 16174948553) (lf 16174948553)) (node (lf 1958059) (lf 7969822184643240591382) (lf 1958059) (lf 1958059))) (node (node (lf 14966546583) (lf 1026915281966759980) (lf 14966546583) (lf 14966546583)) (node (lf 11584834534455804051498) (lf 8855473082258443518004) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076798002144061571222) (lf 15235219512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 972885277557686304) (lf 811059) (lf 811059)))) (node (node (node (lf 319495) (lf 3227913) (lf 8560181059691454447664) (lf 319495)) (node (lf 11879653543) (lf 17046339591) (lf 11879653543) (lf 11879653543)) (node (lf 12027736550504451858438) (lf 8412724221582542372950) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332689952801) (lf 120955674558476) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1215997189231337478) (lf 3227961) (lf 127556100358206) (lf 1215997189231337478)) (node (lf 34637770711055) (lf 139653412601863) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 124804099473422) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500738633) (lf 792714901499150356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5972893719) (lf 3359079) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740181) (lf 8265105211006091182126) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 811040) (lf 5704933395) (lf 5704933395)) (node (lf 892973) (lf 122055857782806) (lf 892973) (lf 892973))) (node (node (lf 158336117121048) (lf 1026916381478387758) (lf 158336117121048) (lf 158336117121048)) (node (lf 1423171021246464044) (lf 9150548933142830039098) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66526963769417) (lf 1022431477373730878) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859763) (lf 6936723459416915230756) (lf 1859763) (lf 1859763)))) (node (node (node (lf 598033) (lf 3195157) (lf 107764488110136) (lf 598033)) (node (lf 11611234467) (lf 139652338728965) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 8855446081551400173658) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 103363488743436) (lf 827491) (lf 827491))) (node (node (lf 3288604689) (lf 3227973) (lf 118760544075846) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 8264952087519248678956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027382927) (lf 1022421578950361108) (lf 14027382927) (lf 14027382927)) (node (lf 136905372803301) (lf 7969822183543728963604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 50031738707979) (lf 3457393) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228325427) (lf 8264979113515059462196) (lf 4228325427) (lf 4228325427)) (node (lf 1531270608053633044) (lf 16845668388) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175194287) (lf 990910675612794906) (lf 16175194287) (lf 16175194287))) (node (node (lf 1351717) (lf 1026919680147488820) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 9150666026733141884986) (lf 1564847) (lf 1564847)) (node (lf 9150593986187843141784) (lf 15235334214) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130775) (lf 104464611000356) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1121531563521933496) (lf 101166210285606) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1116994971095728186) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 1144039663368699980) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 127558584336488) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767374980) (lf 3424547) (lf 107764756545596) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 1080987064797626464) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521035) (lf 1144040764490956900) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229124) (lf 7231862345302922264590) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161191059) (lf 3490133) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 8412679162496524402732) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 16845553686) (lf 62127843418129) (lf 62127843418129)) (node (lf 811083) (lf 84672461881366) (lf 811083) (lf 811083))) (node (node (lf 12684796045) (lf 3506557) (lf 12684796045) (lf 12684796045)) (node (lf 8120639513) (lf 8855419039062914973748) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 124809335144496) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 855787287454646304) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1089541) (lf 1148555359906676926) (lf 14765309990) (lf 1089541)) (node (lf 1384489) (lf 117656804573268) (lf 1384489) (lf 1384489)) (node (lf 125907571876035) (lf 139653278367828) (lf 125907571876035) (lf 125907571876035)) (node (lf 140202699612375) (lf 6051198665889813790732) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9887797105876965343236) (lf 3211569) (lf 107764890763326) (lf 9887797105876965343236)) (node (lf 6936768500368374268044) (lf 1117018059967332359) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12248998395249496195084) (lf 1022418279878557708) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8781695141208057757862) (lf 114358739402766) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12147957909) (lf 3318163) (lf 12147957909) (lf 12147957909)) (node (lf 33538661834789) (lf 9150666019036560490540) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085556937) (lf 124806918242336) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056363) (lf 103364159832086) (lf 2056363) (lf 2056363))) (node (node (lf 12819030159) (lf 1080958477495304236) (lf 12819030159) (lf 12819030159)) (node (lf 105015911276715) (lf 1144046258827952180) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 1022424880169648188) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 120959567183904) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1368199) (lf 3178765) (lf 118759067680816) (lf 1368199)) (node (lf 12416524453) (lf 981902372551442439) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 1144037465016500310) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457250336) (lf 90169349013516) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11745222795) (lf 3440955) (lf 108864805060676) (lf 11745222795)) (node (lf 97318524510351) (lf 139654083944560) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 1022425976594284558) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751488355205487820840) (lf 120956211429396) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3825475609) (lf 3506535) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 8486511175887282241582) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 1022413883442593828) (lf 14698602707) (lf 14698602707)) (node (lf 16175177901) (lf 10335027226) (lf 16175177901) (lf 16175177901))) (node (node (lf 1335331) (lf 1116988374025961518) (lf 1335331) (lf 1335331)) (node (lf 12685107381) (lf 1144034164602519610) (lf 12685107381) (lf 12685107381)) (node (lf 103972048137830297449857048) (lf 12751495230) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114357) (lf 8560081973902582349860) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 79791760605869320014184452) (lf 3326229) (lf 114361557975096) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1008926169741606917) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 1144039664308224090) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 107761535320076) (lf 1876195) (lf 1876195))) (node (node (lf 11879456911) (lf 3211591) (lf 127556637229126) (lf 11879456911)) (node (lf 62125695688745) (lf 837764094328520748) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966939847) (lf 124809334915092) (lf 14966939847) (lf 14966939847)) (node (lf 136904835899561) (lf 7010609506107596963860) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 4228325399) (lf 1144016572013559860) (lf 4228325399) (lf 4228325399)) (node (lf 48934106587207) (lf 1022421580158320678) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089199) (lf 127553684439066) (lf 2089199) (lf 2089199))) (node (node (lf 29140078370853) (lf 1116991672560844852) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 139651667624012) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 1022439175163199568) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144050661371723990) (lf 114360215797796) (lf 1144050661371723990) (lf 1144050661371723990))))) (node (node (node (node (lf 1597573) (lf 1121530463204868280) (lf 990895283255083046) (lf 1597573)) (node (lf 2751782947) (lf 112159112200268) (lf 2751782947) (lf 2751782947)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 1576312652513886294) (lf 1044959923018727518) (lf 1576312652513886294) (lf 1576312652513886294))) (node (node (lf 2885787659) (lf 3195173) (lf 990906279847919676) (lf 2885787659)) (node (lf 97318390292621) (lf 1117015861950873696) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 9150666050922397696102) (lf 13758980235) (lf 13758980235)) (node (lf 9003074083391570215076) (lf 990888684574605326) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013756563) (lf 3178841) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1144031964639707180) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 1022420479841370138) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958125) (lf 10066591766) (lf 1958125) (lf 1958125))) (node (node (lf 103364428988556) (lf 17046740999) (lf 103364428988556) (lf 103364428988556)) (node (lf 16711622837) (lf 8486511179185817124916) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 16845766704) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 999902477677985824) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 565253) (lf 3227907) (lf 101166881374256) (lf 565253)) (node (lf 7046766631) (lf 125353251864660) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 1117024657037197396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587355) (lf 81373255860236) (lf 17114587355) (lf 17114587355))) (node (node (lf 11610988683) (lf 3424565) (lf 8191291221909447508030) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 139653278654564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301387) (lf 1022431474018287628) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243941) (lf 122055320911886) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286613) (lf 8855247898978539700270) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 124807857881120) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194661) (lf 107762206408726) (lf 7584194661) (lf 7584194661))) (node (node (lf 104463940632718) (lf 139649519812615) (lf 104463940632718) (lf 104463940632718)) (node (lf 9224227824150619963546) (lf 1144026468021010490) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348809) (lf 120958896332860) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056439) (lf 13959299104) (lf 2056439) (lf 2056439)))) (node (node (node (lf 204807) (lf 3293453) (lf 7010609525898806263864) (lf 204807)) (node (lf 15637881001) (lf 1026938371845161046) (lf 15637881001) (lf 15637881001)) (node (lf 15503909063) (lf 8855473100950141190230) (lf 15503909063) (lf 15503909063)) (node (lf 123710025179345) (lf 7305703363693911605260) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1187857) (lf 3244349) (lf 8191327254005001420868) (lf 1187857)) (node (lf 131403519221903) (lf 139654620831864) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 16845488142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205353373736) (lf 7674584206371291693076) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12416393367) (lf 3359083) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 8855464071760653877294) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 1022424878559035428) (lf 14698569875) (lf 14698569875)) (node (lf 1080994217999302828) (lf 96767358402586) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87650737709102135901454371) (lf 837768495663366196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548461) (lf 9150593969139103825978) (lf 1548461) (lf 1548461)) (node (lf 136903762043081) (lf 1044959921273897028) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 7674674287159932289060) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1384583) (lf 3277079) (lf 999920075904106552) (lf 1384583)) (node (lf 6862972516324592599178) (lf 1035947769988956250) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 1144050659424665690) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 14765096972) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3342663) (lf 122059750096976) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 9150422824656682041388) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16040648847) (lf 124804636344342) (lf 16040648847) (lf 16040648847)) (node (lf 9150666052579048063144) (lf 104463537258516) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12550627467) (lf 3375481) (lf 12550627467) (lf 12550627467)) (node (lf 4228276247) (lf 1144026467618357300) (lf 4228276247) (lf 4228276247)) (node (lf 52232775720983) (lf 124809335062566) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913489) (lf 11140382752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88255274378863047984037892) (lf 139650056749063) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685090993) (lf 8486466156383682871372) (lf 12685090993) (lf 12685090993)) (node (lf 1558297154224209946) (lf 16846028880) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1693419988264484952) (lf 999920074561929252) (lf 1693419988264484952) (lf 1693419988264484952)))))) (node (node (node (node (node (lf 155655) (lf 136905775456473) (lf 6789194543922755797030) (lf 155655)) (node (lf 125906229436579) (lf 1008908577555300357) (lf 125906229436579) (lf 125906229436579)) (node (lf 12617973936) (lf 8486511192379956658252) (lf 12617973936) (lf 12617973936)) (node (lf 9224371956933029675162) (lf 14496325720) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1646725) (lf 3277083) (lf 7674701321951836094524) (lf 1646725)) (node (lf 26941055082509) (lf 139652607565914) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 8855473106447699329120) (lf 15638077641) (lf 15638077641)) (node (lf 13134568226422340206628) (lf 82472901722126) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 3422724115) (lf 3211601) (lf 122060286967896) (lf 3422724115)) (node (lf 11879702673) (lf 963864884029325356) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065159822) (lf 1022425977131155478) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 909421) (lf 990910675210141716) (lf 909421) (lf 909421))) (node (node (lf 14698373275) (lf 3187075) (lf 14698373275) (lf 14698373275)) (node (lf 11437512781245633052694) (lf 8043744285419708792884) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 52232641372183) (lf 1022418282294476848) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510795824) (lf 11811553312) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1204363) (lf 25502253116) (lf 104464745218086) (lf 1204363)) (node (lf 127004935774371) (lf 1026932874152804428) (lf 127004935774371) (lf 127004935774371)) (node (lf 55530505183301) (lf 139652607197268) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321435) (lf 16846225512) (lf 15101321435) (lf 15101321435))) (node (node (lf 11476770955) (lf 3375405) (lf 8191327249606954909756) (lf 11476770955)) (node (lf 130304007577765) (lf 1035953265466703877) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504331) (lf 1022398488668962828) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798886) (lf 990895281644470286) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801155093) (lf 3359067) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 9150593961442522431532) (lf 12550840499) (lf 12550840499)) (node (lf 16174948557) (lf 120956614631450) (lf 16174948557) (lf 16174948557)) (node (lf 1958115) (lf 8560036930209727168534) (lf 1958115) (lf 1958115))) (node (node (lf 120958896734348) (lf 94566926155820) (lf 120958896734348) (lf 120958896734348)) (node (lf 1531963) (lf 8855464075059188760628) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 1022435875017654328) (lf 135804116066455) (lf 135804116066455)) (node (lf 974931) (lf 999903577189629984) (lf 974931) (lf 974931)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7969876242132420296752) (lf 1105927)) (node (lf 7046832169) (lf 136347495596039) (lf 7046832169) (lf 7046832169)) (node (lf 12027664485213765386246) (lf 8486484176279750525014) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843297) (lf 738667307118886924) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3473719) (lf 1044956072580546622) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 1117019160351539302) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 9396051980) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642341) (lf 82473304375316) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1677910037) (lf 3424613) (lf 1677910037) (lf 1677910037)) (node (lf 11363464594523139899412) (lf 1144026467215704110) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5839167571) (lf 15235514400) (lf 5839167571) (lf 5839167571)) (node (lf 7315693645) (lf 118757322850326) (lf 7315693645) (lf 7315693645))) (node (node (lf 999903581216882830) (lf 963865986695086126) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 4094124085) (lf 139650459664442) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769429) (lf 12617277500) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056403) (lf 14898937888) (lf 2056403) (lf 2056403)))) (node (node (node (lf 335877) (lf 3260687) (lf 990896383974686776) (lf 335877)) (node (lf 3959775267) (lf 1080981567373705302) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 1144050659156230230) (lf 5973286983) (lf 5973286983)) (node (lf 123709958062288) (lf 7231952416195958210572) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 2214731789) (lf 3359043) (lf 127556503011396) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 1144009974406823980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415695) (lf 1022413882368851988) (lf 14027415695) (lf 14027415695)) (node (lf 132506789404841) (lf 96766955749396) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 972878684850667668) (lf 3375473) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9002839869819446395028) (lf 1144050656471875630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1022439172210409508) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 990900780007997466) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013854883) (lf 1008905279020367877) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 8855473085556978401338) (lf 12819325103) (lf 12819325103)) (node (lf 1008925627905540248) (lf 124809335324742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 974935) (lf 7674692301558441803812) (lf 974935) (lf 974935))))) (node (node (node (node (lf 548875) (lf 136905641107641) (lf 7969822193439333613606) (lf 548875)) (node (lf 125906229502117) (lf 1035930177802911802) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 123709890977997) (lf 124809469722718) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 1384601) (lf 3277089) (lf 104466221613116) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1035951068523839584) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 1144046261780742240) (lf 6107537483) (lf 6107537483)) (node (lf 128108474179749) (lf 936826793187606542) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10134659219) (lf 3375445) (lf 15571058792) (lf 10134659219)) (node (lf 132503030833321) (lf 139649520140332) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843418185) (lf 1022439171270885398) (lf 62127843418185) (lf 62127843418185)) (node (lf 909411) (lf 122055723565076) (lf 909411) (lf 909411))) (node (node (lf 12684845197) (lf 3416479) (lf 12684845197) (lf 12684845197)) (node (lf 3825639449) (lf 9150548929844295155764) (lf 3825639449) (lf 3825639449)) (node (lf 103367511405016791359471638) (lf 972874283179769904) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507191877809) (lf 120958627545120) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597587) (lf 1148555360443678942) (lf 990910676418101286) (lf 1597587)) (node (lf 1035920284480454790) (lf 139651667558407) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 1035953265466703956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 78074720927756) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 122058407919676) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1080989262411497479) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1022407284762116108) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 107761669537806) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182981059645284720644) (lf 3490139) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550824083) (lf 9150611975841031946284) (lf 12550824083) (lf 12550824083)) (node (lf 16175079633) (lf 124805575901216) (lf 16175079633) (lf 16175079633)) (node (lf 1859787) (lf 990893083158052886) (lf 1859787) (lf 1859787))) (node (node (lf 12819062927) (lf 1026915282100977708) (lf 12819062927) (lf 12819062927)) (node (lf 11584825526706189451290) (lf 9150620987438333214772) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076770979996205891734) (lf 16845832248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 120959432949792) (lf 679987) (lf 679987)))) (node (node (node (lf 581639) (lf 3260681) (lf 108863462883376) (lf 581639)) (node (lf 12416524455) (lf 17046757460) (lf 12416524455) (lf 12416524455)) (node (lf 13490512067) (lf 8486511197877514797142) (lf 13490512067) (lf 13490512067)) (node (lf 53332287299617) (lf 9395503116) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11745239183) (lf 3277113) (lf 7674737355146901635140) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 139653412872294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1022408384407977998) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500738601) (lf 828743699054985236) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214797333) (lf 3408231) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995733) (lf 1144031964773924910) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 1859616) (lf 6107619411) (lf 6107619411)) (node (lf 7315497005) (lf 127553416003606) (lf 7315497005) (lf 7315497005))) (node (node (lf 158336117121040) (lf 1035923578652311557) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685107381) (lf 1144031965579231290) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769369) (lf 972881979761164350) (lf 66526963769369) (lf 66526963769369)) (node (lf 1728691) (lf 91270471270436) (lf 1728691) (lf 1728691)))) (node (node (node (lf 335897) (lf 3227925) (lf 108863999754296) (lf 335897)) (node (lf 12550774955) (lf 139652339114070) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 9150593986731289870426) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 990896381021896716) (lf 843875) (lf 843875))) (node (node (lf 5436088337) (lf 3260741) (lf 999920076843630662) (lf 5436088337)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 16040845521) (lf 1130511268542185492) (lf 16040845521) (lf 16040845521)) (node (lf 132506789388489) (lf 990893083023835156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1270046982567772170) (lf 3482023) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825623079) (lf 8412553066105004310580) (lf 3825623079) (lf 3825623079)) (node (lf 1531272257522401300) (lf 1022413883576811558) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114718439) (lf 118757591285786) (lf 17114718439) (lf 17114718439))) (node (node (lf 24741763391523) (lf 1035926877187244037) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114325167) (lf 1144046259230605370) (lf 17114325167) (lf 17114325167)) (node (lf 1117015867454455960) (lf 16845946950) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783975) (lf 990899681167441956) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138821) (lf 1121531563521802424) (lf 7010609516003201613862) (lf 1138821)) (node (lf 8412526040113556504708) (lf 139650460065850) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 8855473095452583051340) (lf 14161600707) (lf 14161600707)) (node (lf 123160135155916) (lf 1802339) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1138699) (lf 3457315) (lf 990900782289698876) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 1080987064931844192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 9150666049822886068324) (lf 1679563) (lf 1679563)) (node (lf 9003074085041039229092) (lf 90169483231246) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 8486466138791496826924) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192777) (lf 124804904779802) (lf 62128917192777) (lf 62128917192777)) (node (lf 811051) (lf 828744798566613014) (lf 811051) (lf 811051))) (node (node (lf 14832279693) (lf 3539325) (lf 14832279693) (lf 14832279693)) (node (lf 11511308765289616048152) (lf 9150566944242804670516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881991) (lf 1044959919931719728) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506789224625) (lf 936852081955274784) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 106501) (lf 9408965512754617893054) (lf 122056931524646) (lf 106501)) (node (lf 2751782949) (lf 123154228576340) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311491) (lf 1080990361923141716) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070935) (lf 6936642381429482881036) (lf 14967070935) (lf 14967070935))) (node (node (lf 81000834017446539126980612) (lf 3260721) (lf 990900782423916606) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1117018060974129252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386380) (lf 1022420478901846028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9076843046387410583718) (lf 990910674807488526) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 810731505810817156) (lf 3342687) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834773) (lf 1144046258291081260) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178579145) (lf 103360737280032) (lf 132505178579145) (lf 132505178579145)) (node (lf 1663147) (lf 990896381692985366) (lf 1663147) (lf 1663147))) (node (node (lf 14966513807) (lf 1116987274514333740) (lf 14966513807) (lf 14966513807)) (node (lf 102816351084699) (lf 1144050656874528820) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348821) (lf 1022425979681292348) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007267) (lf 1044943972181000224) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1630343) (lf 3195149) (lf 14765391920) (lf 1630343)) (node (lf 15637749925) (lf 981902375571374166) (lf 15637749925) (lf 15637749925)) (node (lf 14430036163) (lf 8486529212276024311894) (lf 14430036163) (lf 14430036163)) (node (lf 1585320401054597152) (lf 6936723446222775697420) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1171595) (lf 3473723) (lf 7969930296323065118788) (lf 1171595)) (node (lf 105015240155303) (lf 139654083772423) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1022431474152505358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807456308923179341512744) (lf 9932374036) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5972959257) (lf 3228009) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 8855446057362144362542) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 1022418281489170468) (lf 14430134467) (lf 14430134467)) (node (lf 15906676941) (lf 90170288537626) (lf 15906676941) (lf 15906676941))) (node (node (lf 2617548835) (lf 139649654759470) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 8412724206189379584058) (lf 12685107373) (lf 12685107373)) (node (lf 123709622509769) (lf 15235268670) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443547829) (lf 96768029491236) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1106053) (lf 3162391) (lf 990910677626060856) (lf 1106053)) (node (lf 11745452171) (lf 1008926172224684122) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 1144040763819868250) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 108861046964236) (lf 1892579) (lf 1892579))) (node (node (lf 14026940559) (lf 3227975) (lf 8560262142076933308496) (lf 14026940559)) (node (lf 62125695672361) (lf 8264979109117012951084) (lf 62125695672361) (lf 62125695672361)) (node (lf 13624729743) (lf 1044959918052671508) (lf 13624729743) (lf 13624729743)) (node (lf 136905372803273) (lf 7674692292762348781588) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1532059) (lf 3473779) (lf 1532059) (lf 1532059)) (node (lf 7986470969) (lf 7896125296833490157620) (lf 7986470969) (lf 7986470969)) (node (lf 48934106587159) (lf 1022425978204897318) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114718383) (lf 828752495148040224) (lf 17114718383) (lf 17114718383))) (node (node (lf 55528894308389) (lf 1116991671687872519) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819341497) (lf 8043744298613848326220) (lf 12819341497) (lf 12819341497)) (node (lf 50033349713947) (lf 1044959922079203408) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 990910676283883556) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138823) (lf 2089211) (lf 103365233573926) (lf 1138823)) (node (lf 3154452519) (lf 963882479369502796) (lf 3154452519) (lf 3154452519)) (node (lf 46734412128323) (lf 1144046260438564940) (lf 46734412128323) (lf 46734412128323)) (node (lf 192420978090070) (lf 14898978910) (lf 192420978090070) (lf 192420978090070))) (node (node (lf 1812062219) (lf 3227941) (lf 8191291220809935880252) (lf 1812062219)) (node (lf 95119232770189) (lf 139653009899525) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 1144046262183395430) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 96766553096206) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3211609) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 8265123224305089069100) (lf 434227) (lf 434227)) (node (lf 12396716473473078722576) (lf 1022421579353014298) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941731) (lf 6936714444521079078934) (lf 1941731) (lf 1941731))) (node (node (lf 120956615032972) (lf 783720902088310828) (lf 120956615032972) (lf 120956615032972)) (node (lf 136901614280873) (lf 8855446060660679245876) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441649815) (lf 1022420481854636088) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 12616957984) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1155205) (lf 3260675) (lf 990895283926171696) (lf 1155205)) (node (lf 3288670245) (lf 125351037140999) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 139654083772500) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587351) (lf 990874390789013516) (lf 17114587351) (lf 17114587351))) (node (node (lf 13758472331) (lf 3473717) (lf 114361960628286) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 1080990361923141637) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 1022435872064864268) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755045) (lf 127552879132686) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429659287) (lf 3490145) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 9150395804158429397038) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 124808529051680) (lf 132506252353737) (lf 132506252353737)) (node (lf 925805) (lf 990900779739562006) (lf 925805) (lf 925805))) (node (node (lf 122056126677134) (lf 139649520558124) (lf 122056126677134) (lf 122056126677134)) (node (lf 9224218816401005428890) (lf 963872580610719802) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769431) (lf 124809335242812) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 120960775290912) (lf 2023651) (lf 2023651)))) (node (node (node (lf 335879) (lf 3326221) (lf 7674692312553558081592) (lf 335879)) (node (lf 1400875) (lf 1035945568885194757) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9150621006130030886998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 7674638245168773726220) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1140973581) (lf 3309885) (lf 8560262135479863541828) (lf 1140973581)) (node (lf 96218744414351) (lf 8264925065921484406828) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 1022399588717477908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404901) (lf 990882087907393556) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14563877015) (lf 3391851) (lf 14563877015) (lf 14563877015)) (node (lf 134702322458773) (lf 1144039661355434030) (lf 134702322458773) (lf 134702322458773)) (node (lf 981902380672499858) (lf 1130511269615927332) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1957999) (lf 101165404979226) (lf 1957999) (lf 1957999))) (node (node (lf 11208532131) (lf 98964972666932) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 1144037463137452090) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043033) (lf 15235317828) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 990893084097576996) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1646727) (lf 3326231) (lf 1044956072177893432) (lf 1646727)) (node (lf 1417261) (lf 1080983766262743130) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 8486529217773582450784) (lf 14027399365) (lf 14027399365)) (node (lf 59930430971973) (lf 122055186694156) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 936845489248256140) (lf 3440973) (lf 127557308317776) (lf 936845489248256140)) (node (lf 11216124826914660876304) (lf 1144016571476688940) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16040845455) (lf 1022407285433204758) (lf 16040845455) (lf 16040845455)) (node (lf 8855486620552901755048) (lf 990899680093700116) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14698373275) (lf 3408249) (lf 14698373275) (lf 14698373275)) (node (lf 4228177943) (lf 963869282075836468) (lf 4228177943) (lf 4228177943)) (node (lf 65426915254343) (lf 1022439172344627238) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856913457) (lf 882802288551657504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88255274414891845003001860) (lf 139650057429044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 104466222612656) (lf 8855401037858544992332) (lf 104466222612656) (lf 104466222612656)) (node (lf 1558295504352788506) (lf 120960775381080) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1693419988264484920) (lf 1044956070835716132) (lf 1693419988264484920) (lf 1693419988264484920)))))))
set_option maxRecDepth 524288 in
private def p38990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205412c920b103e1f14394809522e2015c3598acf1c4e36143518dee935f289c3e287bd0e521ed490889af0dda1e6c3cc8695102a1a5c12c80fd008a02540118259073a0c4c10849af944e1ca44d789ed04b21be43cd4a278f7a1ca43da86f70f32282e242881293db26bc5138a0b1046372c18c89ec941726bc9088a270e6a1ca4411879f1b9627b407d82bb073a282c6968b6e94170f1c91249ed873a27b48ac8a09078e27a24f6ca0b078e27b24d7d211144e1ef43da88150df21bdc6e59219078e26ba90cc8232432101a4d7c7c90e6a1ed491283650792010491489af2406101a914c313080d48964f689e9079202549018aef01820aea908ca270f921ef441187b524161bb46e583a3102e36bc0b1836519f60cf45b7840707920c4c577520b8f7a1ed44098165102934b61e58af8944f35443da87bd2422205c90587291a5a48943cf8a270f6a1ef440a86f70df21ccc3948319012a45a40288504a44f215c4c48878a44b208470d865f2447149c30b4d2d8f6a1ef490888150dee205c90588210ef6020c2f1816319f600e469692218a4e185c70d4d2d9bfa03bc70d8dfd10421ccc30b81930952066c6968ccb09b6026c21f80b5081e215c6f7898908ca241c28e521f883a15a290ec5330f3d486e487856aa433282c5049202a42f22744255211a4221bdc12e920b0e520ff43cf8533103e0e8c906484f909e04ac4b28870a427484c42652159242484e4bd8908862b0c5404a4a279bfa1ccc022803f09b6378466584b1144d4846394920f87fa1e6a44fc97b113d483655c8abd0129482e3de87290f6a1bb43cd83fd1029482607b8094a40f059404a520586121012901c319062e02528e0d1c12235451e0bb9146a403064c7d251ff865e0cb424e51fd903e1fbc3b788309237260c48d51fb8b6e440a8fcc16504b247de07e809491b7239446d51f5918e447e4b789528c6318c488f51f388ba1ac28f8c93b0ca547be8a6898aa3db0c8c39187210e3a44741d6816907c218343e08836a3d7153c30d85f8a34f19148d351e9931e24ea8f3c3d323a147962508738a3c71de439c51e18a4e14128efc49709ad44562418094a227208c88983bf222a0cb419791ae9103261c44051dd911e462e8c58074a227208c39b827904f6444a466c97b1199234649a88d0a3b7153c2c651d98d561c028ebc7530f3147563b6879e92c7258c38d51ad90461f3c196832f235a1832421c8431319211e42391d39316209a8e8c82304ea0f9c1de51cf84ea1ce28e6c0db0a0d472e2928660a38f1d6c8e351c984de0f5c8e3c0c50575467e8cf8926a38b266449351c38ed61e628bbc769106924fe3b59176908b211449f51c18e1620928d3d1c102ee208c8d351c1976e1cb42f4c82307ea20d22f2c5e5012217a28dfc82307ea20da8dec74d105516c64118187234916ae2d887c10b5546ee3b58738a373128c24f80328d5319bc35451b78cee1dc422e87f30d7146d624b91a0a3670944125869692bf19dc33d822c92bb211c4ae871a91631c6c167895f131e22c28d8c71b131626644ae492f908a24ba494c98f125146be25391ad894a00ca24ec49d093200ca8d5c6bd0d4d46a633c867b0065469e1f483d3077946962aa86370c19468e4c9890192de24028cdc78512cf26344c78968915f1d0c8cd8785115e26644b351a18eb645da8cfc847233b262c4124951930625428cdc26105e60b3a891d1230e3546661ee82b6a32f031415e519584ca0c8c1d85193924e26644c5519192de22ca8c7c22b0ee608ba8c6c10f026d462e4b2884ea313011405484c1018d0dae021824b03be08521b0c3610f760daa8c3c055049a0b5c1155185829e041409481cd230721b48c0c9891115181e2aa8606a2ff039c0e44113822a044c3e8517d864e0ee22ccc5910b321f428bdc04102c202528bcc6ab08fa45aa7dbc1df04253ec6126824b056d3eae7d58fb708c63ec27d5c46908de3eaa27ac4f522f2117c274840f09ad45e623b847909ad45de411826f0e7145d63b89173892e1ce28b5c05522d545c602a824f012900360068001048207ea8b7c49b0e7145b64c488b4a2d708bc018845ea2d3015c23e8094a2cf3f243c08fbc913b262444e516180aa45828b2c24b00aa077c117516385ae457a8b0c22f003602528afc055049a08c28aec00f000a000403a8447109223ce4c388f2a2b7207c3f4915a8a6b14d404a515b8eee0fbc418515987420e8c04a5157890e02528aad155105a262c42388d312e20eb438b87b0a2ab1c2438687b1075a25d44c188d4a2a70fa48a451319042188c89851518112179a8a7c7790a1506163f685dd0b51060e0c18185006545364cc88d28dfb1bf4306514b88ae00ca8a4c823228f09bc1e883bca28b036c17451298cda1d24894513f9042184c89f5143864e0da28a0c5b70ca144fe0bc863b0942182289ec6750d2944ee43d897b10c944e606d81c2a24b20848925137873a0d9289ac481102544ce41085550c6644c62508604a25f20842aa863309421832896c74d0796209a895c321075944a60fc8688a24f1aec3ff490590c2261c4825125894215543065123931e257a890c74b104d447e40f83f11069447619183aea23715242fc5119881e11dc3e9843ea22f1d3441251158c161f3c1df51138c161bf62ad855d00651bee37d80930df9) (ReplayFast.packedGroup 6 0x208430443c190460f02306c8210c19181641086048c17208430541eb8cf607aa20dc67908351ae633b86b88287014c0a140c7807e031a09bc041026d1a5e33a86968d3719d434d46b78cee1ada35ac6770d691ace33b86b28d6319dc35842118086084210cc043043108560218214842f010c10b443d808a10f221dc045087511060228440887f011421f4443808a110a1dcc82307710eee41183ba877b208c1de43bf90460efa34cc6750d311a7633a869ca43b010c90e49af8ea226ba4afc05512bd44660229118a56b0a241428e54907320e400a52b39212147a958c075025221b442552afa0721e0481652ad84461b0c81c441788be19e420b87d0a5571f4409092a4a553155c2ac8032a54f3e7c851864f21514a9639892a4a47f054c01e923ea54b1cbc05791a8a547069c0d080a5018d407684b86a320394a863db87bf10254a7e028805505cd4a763e986ed10254a6e3a481f9051d47ce3f6876b0cee1b8c8f9529980ae16aa94ac67b0e62085415c528d9d5a0b1c81346958fa644d434a481d8fda16b43dc88169037206c3d9881ca50b491c33452678946035c05752478bc2491a931c15f02ba205a92dc76b092e141a92cc5df0b55487603e8023042947a63b585270f3d45863b5921ca2871dac37b852d0f313f661ce836080ef01dc0408085010627b4371808722c20c243b683ed01b60baa507c991105901de020804324ce01da4c6c99f07c6268a4a9c66f0eca1f9494d48d39366267c4d1866f0eca1f94111826524b501de2ea8077250e27ec2ea8077250e01144d78ab90baa450c94c807712a64a1c4eb88d3008607e47f64953a50e275c8a1925911a70f8c50b46578cae22ce8f4898c80ef17548a19299008a26bc03b801b010a0f84115927b11a627044f489dd13e219b4132832311660eb2469c077010a006c2ea9143253208ac93d83e1008a26bc94a88d3139a28245548261225619bc459c2230fca1d9446b896f1166254c3b582cf1fb21a9a469c5d522864a6494a831f07c2234c94689c291a717548a19299252a07e400d874d00ee021411583e104c2283c89588d313321dac9424a0f83f249ec0219263141d4a6e11186a6a53300fc02183c3252e2dbc4ee83cb13454a5e18982bea51b098c94683aca52b0f8492cd143007e010c92c8045135e267c4d189ad22564a363a28846a5131ee42ca8816a287450c03b8085003608ac93d8043007e4a2402289af07d24a1c94689bb079627ea946c077010a006c11589bb0086275c4fd8ab9159607e49465293915a2394948c99722594a3e3a291d2a51b088c1e98fcca5171d14413527b8cee49ea944c31304de0ae2943c7e924414a163368943114e1a1c1478fd98d760bbc3cd4f1f9fb23c7c1bc8fcca5070d0c1479281917e22ae4b788aaa4ff3fac77c833f20c549f60fc8fe2a2870f5402080430faa450a895c265225549ee37187eb12710a6e14d8738a4f30cfc7bd527783f23faa93ac76b0a5e1e7a939c6e324e31d9c3cd4847908e234a91fc567247d49be2c987d0a4db0cc43e8526b84ca0f8c1d6525986264962934c0410086499a4a4c343129225bc45f5267873a49961ed8360a4c7088c7e75261851e497e4a389831151497645d8342a4b71a9c90c83aca4b30f7415f52578e5a1e7a92ad19111ad494e3148666a4a308dc6c05237a46e01d2921c075246e02ea910c769106142d601f80430f361cb415c500d8ed614bc3cc4fcb808601147e590130d06403249cc7670d65249e493899912721942677c7ed0bb2204a4f6c76d06121e6a4d7c6750fa61bb434a49a1a19a42d43418fec8bab175401f804313da26bc39a8cef0f2e0ae4293881f145a1aec40f89a11495357e4b7894899df175401f804513da1aec4d7881f0e661ca43cf84db0626292c40f89a1145932e6191915493431d14020803f0086011433687c90f6a10ac3428cb919de357c4a38983132220b41e1828b06820da44d052178c5e199a430c049130e21840645213911e0742908c90b12ca223a426c97b109a01d26f0c90d0396238c4484a278a3e215e90980748bab1ed451389ed0df21ca4910879f135e484437186bb0cfa1f243e287350ef617544088319012a057c0b18de106260c2410c885722be07aa6f7c075242e07ea6f0c7450cda0d9c1b281ed07861a1c68ac8271243251c4c1899090af34546d7822d248517566fe87b50f7a354407787f7102e382c23881570c9e147c484890712f6262449088570baa174c2b88def08be103c6f0803d0856159c67d8e1b22f6065c07a8ccb19ba026405a4def8e661ca46f785811a2a057404a80f50a09493e0ae8094a49b0b5c116524b8b2e167c0e25249923a21de4c38876a48f178c04a4973931e25cc3d852459a2a490e1bc8d84909f213c03a524183964896912887aa47f48ec095891f10db2624436516d90ae45b417f4af7878e2bda91ecaf3078e2bfa91dc46d0ba948e603a80b3246f389c4255235911a074a910c52f10424882919c103027546068c08856a463150404a48c5930623124bac98312ea1ec2917c97b124148b6444922b930e2182914c1cb124248964bd888ca433447c46b52118e661ca4696520b920e389e4c488569a5b014402b850493db26bc51387290f361e644f68043008a389c6b686831bc12dbe1e483c7134127b607e87b50f7a)) (q (ReplayFast.packedGroup 6 0xf401d8edaa78b11c46fb484b909623ac36e53c38a9e151c61353c1a5e620a29dfd2a90b5925ee23b897aa77b075c0fd53bb854a084a9dcd13d087225ea58ac7450e9a2c529dbc5470ad54ed64368878a7671dc439c53b1917a0d129d7c24323154eb61f583d307760ef43e1872d10614eae3a39388a753216c43853a7891e12e29d2c5bf0b6e30f2905c0eb0a42482c05b53a3863e0e129d0c7710fe61174358539f83f21a1a9cec31f12e94e6e3368974a7330f1c895539787a24ca29cac7dd12e94e4e13582e8a72309ac39c538f81ce02ea9c6c7450e9a2cb29c5c5490bf54e262158688a70f083c1b443d587aa4d6a1d9c3b30fa14e163ba8834a70746e439c53818bb24daa9bfc52526fb125c98fc771263d4dee3ab93798fae44f2989c7d326254dde38a85f8a6eb1fa441953738eee4ce28bec3eb079e20d4396917ca6e31fac35c536f8fd64d8a9aac3e726a94db61808402a6d71fb49b15369863e4d729b3c5bb0b192dc61918b70a6cb16ec8ed53638faa0e7440b5361841e1a5a9afc22312a647d68fa8382a6bb19bc3f28974a6b70c9c1dd535984f60ef29abc6bb0d654d5613a931ca6a703143ad826b06020aea9a8c99522594d3e44b898aa69b0bbc8e4534b88e64d2607791dda3ba07229a3c093011e17ba9a2c77510612dc618f8b70a26f1f5489b53438e6e0aea9a0c24f04614cfe0448542a67b0c9c1b252e987ae4ba299dc12303394ce61f78836a66f083c99ac7590d394cce04485eea6634b148c98970a22705fc889532f89364c5a996c17f264d4cae1318321075d4ca613783b8a64f126c309860aa64b16dc41488b30ca5215e42b851ca647210c41253218e8a2092989c7eb26254c7e22e8500a63b0f3c8be531b882610ea98cc7ef0ede20ba971c3e725c54c5e3ad80c509b94c561ce8814a6271b84983c6b10d6e1c743b991b3260e08aa988c6bb0b6a1ff2987c7730d614c360f18210a61705fc1e99112a61324544ca530783be1a5a982d2bd13294c0e24486b0a60317843748812a5ff23d4474842ea5fb094411552fb885a23c403a52f988f611f440952f7929a25f297acfc11f72160478e46958de61a5221cc757087244f2979c84312fd4bc62988666a5df05942f752ed84ba1bfa975c6bf0ffd4ba613783bea5cf16dc8f8d2d923e14b9617482eb04e608ba971c27507714b8696e85fc91733f247e087fb1f250bf642588b905f94b7e35f898f8e8e263a919d23312e126064c09110a5bb464c41652db8c2a19a296cc9291086470296bc42b25ab16dc969c5470ad14b46183830301294b3e24791eaa59b0fbc3bb8834a5971a14964c569258f24544a552c58e96209294bc4a1252d4b0e3a5919f25754b062e38650a57f165c2f652bd908a194295dc54f2573123c2fc52b78eea18b441752978c22181294ac7f10c7e25e2944c2530431493612d86fea4870c441868094a46715a4488892aa32f171c3fe5195909622e417f499984b61f4c37f498f88561a124c4c5bf0ff9261e12d870293071fa44bc45038e56140a4c0d0830ff6441a4bdc40f08bd25e63ba882e92ef16ec3fe4971891e446a469c98d11a525be01b924292db19d494a48af85e622ba37ec8210df91a5633a869489eb015c27a49658f824a224b1c04b246525863aa929692b7015492649598eb6465a4abc3e323291a163368684825300e409446a58cde1a920fec03b03f907fe01d81fe83f700ec0fd442f807a10ba216c03d085910c601e8430816f00dc05b40b9806e02e2059c037016502d601b80b4817700dc05d413b809604ea096c0390259032e02480ca8193012406440cd80920332112c04d044904be01c812e825700e40954449809e1122225c04f0895111e0278446889b013c22646a78cde1a9a4a2c98f1289225e4cc8896912b266444a4851933221424a6c9991299245e4cc8916907f259441f48ef92ca23ba450c9651141216e4b2885a928325944ac48b792ca22da433c96510cd242e4b2890a91f3259447c483d92f620f247bc97b12ad23b64bd88ec914b25ec452487b92f621ea437c97b10dd23964bd88f69183239446048ad91ca22b248ac9411229240e4a08902928f25bc4b1440d92de1032449c96f112524de4b7896c90a7260c42949359306260245ec983117924464c189109267260c4a348e391c624da478c8e311e124964718924921b238c48648fd91c623f2475c93512b5237e49a88de917324d445c48a3926a228a41dc989107523a64c488ea910726244414839930e20e2473c987126523864c388e08f6325e43d8489992ee1ec244bc9710f611c6e4b0871a881b23a4206489591ce10320eec89903b9224e44b81dc90a722540ee48519126077203ac85300e9212e42880749093212c03a4841909201d200ac841002920fe41f8014907b20f400a483b907600528d5c7610cde46aa343c66d0d0d1a263368688a50f207c9435221903e488249cc6771271496e293925aa3d31d4c8f451c98eb647228a3c823228d45de40f9176a31f01548c751b38cea46ca8c6c0412319469641091a48c0f2084303517d904645f27dbc24b1f6d45e6128917884570154115422d80aa08b2117c055045d08ce02a823288bf015c22f4833903e20ca418c81f106120d640f8834905f207c4174837903e20da118c0550461084e02182128c13) (q (ReplayFast.packedGroup 6 0x3a8c406943280bb159c75e8571000e01740308333025a21d449285d113ef192c749435f8d5a013c75980590b3e3ae402d804d1d3246341af835b0faa1f5c74b8ea30d5e3abc4fb8ebf04a247624fbc7fb0d062ad2357c40f087d1ab60278eb300b2167c75c85a51d7a15c402d804d1d32115423e847908ee459475f8eb51d5e3a5c324868306b2159c741918d0fae199c54443598012017403085d1086223bc491405980b6013474c804f1d6601648bc8ebf0d5e3ae41ac8091012611dc0a18eaf005a045c087822f1d163a0c3568567148e28cc3fd85bf1d4650cc19991851d250d663578eb9009e3acc0268e9922f23afc1ac814302b605747418ea310361fec5238a6b0ace16dc7578ebb1536103c21d862f098a199a1acc05b009e3acc017802d021e117c74186ad13d61f5c21f8eaf0ace291c51f87fb0d063a8c1ac8e9693d7016c0268e9928663a8c3fd8a4713ee159c19f8eaf1d2e1a4c21f46ad809e3acc0268e990d5a1ecc3ea91190fa653047578e970ace1a0c51f46af809e3acc0268e9922f23afc02d815f08f6050c2f5810f0faa446440787d31d063abc751836b1d2e0cfc34189ea80b7013474c804f1d66337466d805b02be167c23d8143005e50ec357845e80b73a4c0268e99009e3acc66e8cdb00b6168c2d387d103ce53441178233049a093ca69c3ed08095346027845d1d6553260e8888b10da04a202dceb9009a3a640278eb329a21a7c35586af2996016c75f5235919a48d202dccdb19ba50eca64804d1d32013c759805b00ba018402f94d31d461fec52381430122056c74181d10ace223475788f7081e1b6433e843ea9a70574a1981430656046c3e854d19d72013474c804f1d6625ec75794d122ca45e474b869b1d7e1a0c51f8a5b0b762ad2a68d17929a2057440d54d1828645e4016881b299f093c11754cd821e056c0a154cb8d561abc40954c9809e3acc327864b1d6a13a475e54c79d060cfc751518d82b64632a62c1df0421530e126825b0d6d426e2a7909aa98308541b582570d6552fe196827907714bf635c92fd0d6152f634e8257227952ee3ab84370d3952e63ad82bca92f1fa4a4b54b781f203f426d54b58f2a1e3c39c41c780a601440e354b1830e46b4a5854b391d621ca307c49b0c1e1822a58c187295e0f028d6c7cf235952be39b827904f61bf2a56c3eb22ed52ae8ac80950df2206aa54c42b28f1529e189879aa94b125c293931ea947095410c54a1805a0852a4fc7670dc61e623d1d2030f431e8c38e87a0a93b1d4c29c8798a937464c2ff54998eea525e32291bea92b1f7c2df9493904a4bcc3fe5491863e523e3f38896a91b18d441b496b92d61e0a4a6c94d1315522e4c989370f0546b630684a72359522622e87f30b51521e42692348b6316c40c387370781521636387fca2eb19dc8ba48b581d20bec0598e271169516ea2d87fca90722f449a8975068a158c40054818ffe25ae49a896aa8ff1fcc358547d8bb6199aa3dcd5f125951e634284b328ef240c4a551358886120c89a54758c4a20baa39c257043151c62418442a8df0c7c44b546d8dc22062a35c263075951a635d82ef0f09519e29291dea8cb1f0c1b15463841e1d6415b5461928a25a2a2fc6c70d0e516c3ff545d8d8e1a12a2dc94512fd5166195813306c9515e09a9242a8ab0afc15d820304e200caa29c7c1103151461e38826a89f1a8c887544d8aaa4c9a9b0c75926c1512e37c8077012951262a180f70a15511e08c811b28894fce9f9843aa88b202c40387d0a88703840e45441867e07eaa1fc15d101e2024a1ec1432877046c08c87d0a723125c3bc9390a873111c270c8fd10d1136637f93710e091356270872309b1130e26a84c30e7137860778de10a3550de1968279077d50d64688872a867057412783a4a2e710fc21d875722e51a2e01b80eb1081131e34584c7087950c607380370096040c427542f86ae04daa16c81109121c0434e942b9022503ca14c7510e01509e32f879ea84b1f5c34e450991fa21fa281c5030a11508e3b78836a20f193c8835421885a507e478885ea83b023c2f6541b81fa150aa0cc4cd0a85505e12d881aa65f184c99754158e3a1cac26e4b1b9636171c2df8b0696372c342db8b1aa7231d6c9c854138f024442a08c6bd085d503e4088702a81b027c430519b8e7e466aa05c469109950263918737056d501e1cc83fea80b090401d804b0296462aa01c49709b950062cb85e69133447c44c53d181e64f429ffc68f087d4ff613f8212a7f704743e853f9820604aa9f2c10327c94fde0f18214a7eb197c2f353f38a4a179a9f8c24b04554fbe094800b01654fb640883a4914715c42f3485d914621729f5c89f10b202ca9f4c4c508754f9e082812aa7cb258c43c886d02554f8e00580b4a7c3228c43953df881e25ec370843ea7b302649ec53dd9c4e218a9dac129276a04ea9edc09901954f6606493d910c521ee0858171027621ec44253d99c4e02d29ebc09b016605c44408854a77f128431d860ca2974aa49df85a90282452a9eac2530429466e8cd8824a76746e49d95115808a44529e9c68f08854f4605180c6a14f125c30a9316a1371f7c2df861b0b153e66853909b0c9a3e629e7c89712f932e63f38cb8a79b038c0708f82a797027c06453c981de0394746504788e211ac82353c78072) (ReplayFast.packedGroup 6 0x57ee24285eaabf3024c04682a5277600a406355f78fe61adaafac04b029a21329bcc21126f2084aaf9c1d703f957c63e98696abdf19042d5541f80e601ac05d941f085d57b63918506abd717642d555e98ef214129e9c48327a5579e3478214abcb00f4476884d001210b2482c0df0132193406489050a35578e39687370a1557868c0917e825f0cfc09755df842600c49ff55dd8e3a1cb415b55db808a03ec2648095004a10f245bc8b7111d57663f685b2ab5b03ecad6515784b6455a271c4e30e71575e07e825b0f2e0c6aaead1b3045d574e1948032aba303ec0d355cf8062084a430c86103954fc60ef93f0ab9b103c9f455cb8ed6125c3a98738ab931d2c24784b2ab8f1fc491055c582fa05ec8d455c38b8e20043d38568ab83259c3c349658f721f0440b42eb8b561fb44b285a885c70bac39682e2ab7f0c9c1e79136ab7b1b8c40d55bb9326357c34455b98e7e5142adbc271015d557e31e8832aaaf11acaaf53f9828e4fe2484c9092aad56d68c589230ba556ce21d957b08221402ad8c0ef290d56be7139560ab5b132406353fbaa9e117a08fc11f27f556a604c95a8ab571fb42f755a981be02d2ad3c7570d2d0a7e14f8738ab4b102caba55a3807a11ac8c555a18396503444454e5a9ca02d2acfc47b0129567601b80ef2aab0524aaa559b9012203c089559989525582acbc04f290d5656486851aab2723cc2265591895202d2ac7c09b2aed5636254843aab17026c07592372aed23462588de0857f21cc4688396856b0ad439282beab131424225558790fa23e422341d18c9e07429f6c16527d956162058446ab07120c21f558188fa117aabfc21106b20852abec165102212242f55565aaca04a2abdc40f08ee10eaabcc4810bcd55de07584b10169558604d80b4aab7053cab0463f8fe218fc41949099212241c4728e272ab655d62328446aae70524920813aaae3097404a53d981be4f62ab7c7230a1555b604c80df019155ae37695698ea21e6aab3c12b2acb21b444581c8aac7222c0e95561820654caaafc40b0b0e111aaaec25722d121864308888aab7003c05a540b809e502aaacc1e30661005e00b801f0129555e232851aa7df389c9f75435a86a04baaaac04b23b9554e208843c8d5325cc4a786a8aaa3013c20592fa86b70d2c10a434d826e0d341ad87d0aa9f1dc4359554d829e4f9a053c0a701521ce2aa5c48502be166c2f355498d1e10f29ffc48327fd551e16680caa98b092ca6255458116024c063802b0875213e01c884eaa87102c3518448aa83139c2798738aa7f104c220553d89ee13f439c42dd85aa0b7439c553b8b0204ea42ec0fb097e02a406340b9817221749de4297820a0cfc094428d851a1c3414b5151811a4542a9cc23703ae07fa9f2c14727c954de47c918b0006111aa9ac0ed290d54ce0e591830255455e07e9156a7d311fc9f45531813e032aa97c5811a2154b63438945928a253aa95ce050c963872a94c0ab2351549e692864f1a415476398951caa4b014c08b952382ea46a2a90c64f1b4d338e6718d571b3e0d04674551f81c2335aa8ec2bd27aa0aeaa8dc7811a7d546667081531a8530be3618c2eaa2f12c407580baa9db0cf40a88128982f19dc60b94ed0856307460cc6bd1831305e36386bf182e10ac61b55098cea19dc6eecba517521b0c5d34ddb9bb637742358df6a4a354249288d68aa2b0d049de551382ae053c6794fb19f6208baa88c8710255543e8c587fb119e0e5aa86c0e72a17026c05953d58cea19ec9ea54e982c617ba5d7d4e9175d338ea858ceb0676338aa85c33d067e3562a84c243047a354aa83c03d007635726edc47308de376a6f7c1d71bdd540ea818848aa0b039c0778cbca7df21b49f7550390da04baa80c4d1088153fe393872f0a0153f61ab8a32a9f737dc3278e04a9f301340248ccea9ef53dc6cb82391b0153de123823d1add476623d91d89a9337d46a18d490c9234fa6fad4f71be2192c6fa54f78c9e193470154f599e6193c67854f382ca11ec2f754f18f2e4bb2a77c105247d53b633a8677187a30e661986bd187153ae09d92490ba153a635e8bb2a9cf039c04d80b329cb46040e54a338cea19ec51954e3a9c631fc3638c86a9c71afc3618c80a9c3453445d4da19b4a36842588cb49a771a0c69d54df829204eaa6ec7bf0f9616bc27485aca9b7389470487fb1b5953660688506a9af351ca6acdf30c9e3802a68c6750cf6095c10a52cb8e8e10ac96554c19bbe159c70454199a76159c6a153618c3617ee2a785faa5f319d433c843e92db020404580fb01fa25b28ecc6770cf2165c22f4ebd9c4e02ca6f4ce091bf6193c6a74d0f898a2ad623f843c861f0c3c12e879a93d701044f54a9b88fe03ec2648542951319d433b807f00fa1bfa535c0fb2831291e37b879894171efc3db8487141528fe3df87b725f128ce12a821493ef37a470185811a1d27ae08880a52351278633a86770122023c37f46ad8fae4d8202cc04b00b23a1a346c71d0e4a0ba22d2c1e706610d7e1b594c506b31d6489e412d82be167c0a1405d82be167c02dc47b0bd5016602d804f1d6601642cf8eb90d5a0d7c741805d1d5e446420786af0fae1a344f58ebe80bb0d7c741804f1d6601642cf8eb90b4a3af42b8805b009a3a642b3805d13c227dc1ac867d06d63a5c341833f1d7e)))) (q (q (ReplayFast.packedGroup 6 0x1524498469d808a010c34e571d87ea5c2a830c64d20c1487e4888935100a200435d87a7243e44f2b8dc2b5032e0d82b51c5472d455c664888568ae2f264c215890109655c560e1918d27a206729cac66f27295c4e2dd971192ee5c3eb788568ae1b2444336898f085625d43fc8568918323044cb570b82ee0f52b84c0ed048e521ab83c72f0fa15b9e19196e6ae0b11d4ada51af865246bab62c1790c225b12b43c62f2d0d5c0eae987d0ae03055ca7356ff8a8e5aa2304c4a10c115b9e2a396e6adfb143433056fb8af625d2a34c22928d15be6341842eadef00fc020819eadeb1f4cb2c54538f72514ab79c47310995bc635d841d22795a1e2929686addf2cc435e8b32addb1fac35856c388565b0ab75c7bb0f862062b60c661034216d4b6056e9913e2164a8556e78fce4552b72c7fd0ac25172b71c05500ae1ae2b70c6c312ed5b7eb078c1cadbb5b54b6dc99110515b563f096d4adb31d2cb6bc48f096d5b5618f94828d4f1d8436187dd0d4d5b4e28a80e70f0e5b4638884b6ad9f48b40e554e58136039ca7256cd8eae44f2b65c10502515326082814f29915b2601c803d0ad95b1e36187dd0ffd238e3ab86989123238c44856a98cde5aa2b62c4a10c461822936c02f006249b2963d2c70d115b0e2b693a7024602c40ce477d885619b424787411abe24044a3898f0efa12cab60c1230ad558463eb9610ad771d246af88ab2d760a4c20e80b109a95afe06196bd819e03fab5dc7490d095ae609983608d4b1f743525477a8ee4e9ab5bc569122a1ec2b5ac5550fa15ace01884372cb15ac60b483aead5f1c641d751e58ef24792b56c42b28b925de3ef8976ad5702440478704834b048c0d2460f8c4e05e4307493192625a32b54c7e312e94d5e8c88937059e1e1410d9356ad4f1854b2656a58ede1fbc35956a38b7615aab50c111026d24c6495893112ea236c38b83b0ad3f46340cf569d890210eab4dc043007e0ad2256c4ad0f0d4d9e3ef9366ad334cdc3569697890610ea9c3c7d7270d45be3a9916ea73b1f849ce49398fe624e2b4ac0f9018d5a4e30a80c5034d4bde11192f6ad2309d41de54afa95e46b41df568f87821cb439b883709a71f0430644c18982134c39c568988565a24b46c5492d19517e39e945ead1b123c2ff5461a8c21e12b45c89712855a26a3d8688ad0f125c8e656858e3a5a0e39584d6ad03120421f567f8ec61e12b3ec6e12cf71fac3595679834e03e49514411882210eaacad59500e959de3e986e1262659d634b869b08ee103c3ab843aace71f7c2dd8800ace3058c09b566f8d8e599a22dc05708b600cab36c24f045959ae04985eaa60717ac02d9302acd31cac30656678d863252b32c5490bfd598e02980510389106620c855ea97b52f4381913cacc305dc1dd52f78fba1d8436186a725ee1ffab2fc743052559762a48972acb718bc89c56598d3a52f410851cd8ef247321f9c27507e60f02b2bc3130eaa1e7ab2ac2650646088c463c383059e464446356539fda0a2c73854658f665192b28cd5f126e1a1c1428784a8d31dcc17294690d65593e0688502ac9b03140d1564b8e8a1a1a8d7c7cf065646bc3065649893603143ad84deac8f05dc29dc32725d114d629d85348ab7156c3e78604a8130d84a0482b50312182a2adc6090c0a1ee42ad83630406060ab22c75504de0adab21c25d0e09590635f8952ac7f09ac3aa8738a14f1494853493f8eaa128449f52e1891e4b82b1ec763187d5206201840105de0e2ca408784ac7705e4306552d8e7a1af4a969630ac730f2cb1bc26105e644b4b1ad29b246322b44cb453f8a7e48c28fac7e5044647d4b185633a8a247bc9cc56318d7a254ab17c3ed080551ae19083c528d530be3638c2eac5b0e443f087fe8d5319bc354544b8dee512a9d9c6772765452e320914a921303ac484555188c6554205cc23701710d360b0834caa6f013ca9b5533829e54ca9f9c47927e550fe33b943e882f015c20b560f87be583aab9c10b2ae558ae0a481caa8630524a18544382aa510aa16c25d28594ee63ab93b8a5cf186c97352338a9248ca457c763115d461601c9184ac2f1dbcb0b412f82a204baaedc47f2bb50a5e0a88296ac5303949e5562781ca0322aa1c46f2a8554ee0a6953aaa2b08dca8a56258292539a187c755061d588e0a7812aa8830904a20542b891250aaa07c25d281d51f6315947cac4318bc97853df89064f7a980c7eb26014bae3ee92ea912b19c444a41dd8ce60772429c67310a5224e339889290a319cc428561f890217aa206c671081957fe0af95feabcf095caf344c7890e131a1adc25506b5552e32e954aa7db09749f65549890655229dec237277925b638f896ca8bb1cf4a2e551d8e3e5472a17c161285d587606f93daa777094c9dd53cd81ca4f329e4c0f127914e3639f938ca6a70f749a94963828e258a4adc24d12b5016602480588d5f11dc357561b89024be2a11c7ef28454cde3eb93368bab1c842ea4fb780863edab0cc77901b60bb2b0bc7ef25f9574e19595d2a3ff12748ff817b077d585646d9613932e20a2b08c6ef0871583e3eb820f12b252ec138826d00660cac0998368ac1b126c3098608ac1705dc8e85609891217ba903c259240d581e21e802b018d58161298210ac07121c3cb960184b61c12affc5a1028557f621d95a7087d) (q (ReplayFast.packedGroup 6 0x2a7eabd90b28f630954aee830e8c7b15242a38c428c6b1b0c3f08951126a1a9c1b987fe8b1b23ccaba437d82be58220e7c83f039d0db63d8836d162618f431a91fd06fa4ce41be8323169a264454f8911123624d4bc585470b761634b39856b0c320e2c1c8812326e62e743d987c316ab0f6c1b24b4da58a209439f973126a63022589ca770c792a3e4c8898b12ea47149bb49178a924b6448c897f0b1b1f842dd967306ea163231ec6350fc20f8c638863d16b51dde41f8d4d039f223c0e6c1cd00d2073a31ec9170a920c8c4c8898b12ea471438a85f92cca18640b491388c6b18d456f832316260f8c31e94230eee2d345ab8b550cde2a3a3bbc63d0eee20dc551c7c1152d2a7e4c889351326447c6278c510d4e0dccbaf4a9782f24efa548c73f1049083610693788c6b1fdc56f85e50fc20c8c62a85470b7618d46478e070e7e25d49e789910d761b1cbb39451190a2ca43568ba28c6b0f8c5ad83090c6a245ebb392c516524d4c60646358ef616ec2a38aa3153e0f8c19187e113262644455891b126a25d4b3989770cda1c5c3848d8f06ea0e541c983910d7632142c78ba30d5a1d4423487d716520bf434b83c901d207b414a437d87c62d5c5aa873f104a264c4c8911f126a321a1b6c7b10fc22f7c31a8bd10a922a443b49177152e571c30c837d06da2f249b385bb1232245c494897d12e2200c5dd86bb17b7149c8eb4a9197be18d45e887e118d62a4231ac63516262f6a643d6c706e61a9a640c27328d1313609f9608951f1b0c9e747b1951e1ec46404bdb97b65da439f8bc917b21b0c603c97717f34c8c4bf47b195be1ec2547ca8f0f612e260ae8142963f1d44bbd4a8f951e1fdc56f85e5218a16ec62a4a8f86462a3c589c63922ed2b7e0bc912e951f5da4a2d8adf07ba1f8431f8a8f1626184c58f8c07189e4b142a3934e963f2c7c39f86c30ec220949e7919b132626445fc82ef1abe447c49a96ad12a658b46268b4d17122c8e1359462963f3024628975d25892c4e3fb85e5211643041e385bb18a2313c5c4873f0d861d84412919b218e264c17786fb223e518c4a9826b16992b7e592873f104a264c4c8911f15be5da45914adf8d865bfc4a98b13291a2b7a3d8cc870f622f445ef8a978fc229dc5484a8f8fee17943378dcf0b76313a53bc64522ed1ec66ea87e1190e516c3d88a770a9245541e38aa1174631fc5944a7798e21ec6643945b1baa1f8453b85490f6225d44978991238218648bb8a8f152d29de58f977914ed321e1918c8718d62f7a643c3231902571c5cf4c818fee1794bb58bc898ff25d4552899126424b14642960f18192e7e1918bde952f15248aa83c7173e1cfc4128991272a47f45ce4a918a922f6c39f88251322262c4ba9395238a1c545ec971f0bf12a3e2a4945b152e1cfc412899112ea4e543368dd323fa185c63f8b23151e2a44b074a978a922c9454b8991272a47f46434a97952a2a5c99092c51902583c6044a7798d61f845e88c6d0e7e516c58f8a7707ba2e4c1c883c728a236c4b6a4a7798da1cfc1ed8825132229dc4ba85470c7e310aa2ec6c72dc929de6e98a770c2d516e13183c92ece47bc1d64a798d8e516ca2e4a7794ee29e43368db118d20f24b078b1e98d70c8c5ed873f104a264449a8c6b2ce618fc5e44c6b86462f6c39f88251326447c1b783710d4e2f643f7863f18d55e361288230a35b088c35345b1830e18dc8d685b0af1724d4b7f836d2ce55e26896946f13155e1e3d885b5122a15aabc2c31323d14f3e2a393ceaf0719dc37d8e24a4bf1cf4179939f24be4a6ab89c5472e255bc619083468adf24d4488856f2de21ff2bc0c38b08095c4644b890f12fa5c42a70c32104c607e41d794e1068d475618491d4a437151c2dd889724355b861798784989b3134b708c7eaeff19040e0577da29a250abbdc6df0f355de61ee97778626100abbac63b22715dce12491dcaee3184c899576f8ea244f2bb6c75505715dae2dd90c4a6234e849889488aec31d5415d566187a659829b2c6c718fd31ae8fe89911236264c88f8c6b2ec24d92bb4c639284559263099648aecf0f248de512b878e44aabb2d2c318115d8e09a8360aec31864419575face65b1c627575dadfe2642b98cc6d0a922c945ed8c87079246f49ca8990a6cb4d943539731189d4d966438c510fba4d92badc24d06355d663db86751f6e0d8a635cc6d0d4e31aababc7472e99181e31b8606aeab2a945508032aea718140c9860caea305fc897574f808601041b4548d8eee1fc4a46574d871610ac49989112712263c0f687fb06c2048c2b7574b88ba1fcc3b892fcadab5b544c848b18cde1d9411188b085c7036c17157498c3244e2b9ad73512e15d1e78691030ace4392ba2c76b0a4e1e72ba1d22b01995d0606d925aac2b036c0e2512bac2a44aa8e7c76d239d5cfe85490950ace3be205bc09901be02dab1fc76d2c7d5cf624085eeae7711f42d557398f7216cab9bc17f07a918d63f88635106525e631c8978ae6b186498c5733a9062642b47c63d07ea061cb4746438fe2190c8df57318b761f7c8ed572f8c7a58360bc960cae5b149cb95c49709b54c5e2938497262d5ca605882b4ae4f116c97e572585de5c8e0f682b4a8df1f84a3753cf8fbe4f3c4bb57218902110a99cc7f10eee4ce2b8fc61928454ce632193389263) (ReplayFast.packedGroup 6 0x5b242b58569072a0e4c1c893b508de3d2c0af805d0bde43c4242804f081643ec22388f511e623a44208513085d1dde2a487e106462d3430a97c31322262c48888c512ea471419296c90e2a59940b6816b0eee371c1ed926b070f1f84026804b13fa0e441c3526b8c8e5e9a30fc8e70c3d1dde33886152f86264446286470fc20c8c1d497ab0eed475e191926a969b2d346e9c3c30a921f841918dd31051472e8a683ae969b2d342a487e10646472a5a6c5490fc20c8c5a68dd32f852d365a685490fc20c8c1e383c923ae4d3abe1c825258a1cfc60f41cfaf56073a9a7cad915aa2ed4b078b36969b15243f08323169a472e4148dbd269d2d3619187e10c8e15245a68c43078e472c60a92c51322262c4888975238a15ac6a291852d19472e3f08323214e5f041e48b30969b0c8c3f0854923965f0464c8c150e7e4b1424789931322262c54789011222471430c8b4d2d195f062a48c42a39716d431491caae1f225c4bf890f2e1e465abdfc179037d4ed608193b4af7b09941d64b4d82d22d32baac7f32ea910f6207843caf77034407f56bf8ed61412893d127274158461f683092c220ffca03839b012a14f4b5f57b987da036c0de57b78f564ae289cc3ed0c8244e2bdad6c92f3d5ece28887410f0d5ec60bc83ed2ee9116ea04845aaf5f039c8ee44df892e137abcfc7e10ffa20043fd86530ca203bc239979eaf5b03b417f88b7916e0722bc9c39b2f255e8e49a97a2a7071dac9c151e590424792a75c14d29d55eae026804b07115ea60bc81a0ad6f0e2c1cc839b2d6d5e9e33886730eed5e964219320af2b14bc33354578cca19a431596832f2a17aa63fc6ad041e4cdc35d84830ffe0e2c1b0945718fd5e8e2e3974d10015e863209488af3f0e541c991dcaf3b098c3a18946af3703b48ee57998a5e5e5e3178664af2b05940b1840103660682b41c7530a721224240968329395e4e04a83a50182083c15a57878342073c33181232f0d50ae2978667080e49d43d08723263e0974a155791a7a25a542518506af1f14bc311578b8e8e1a1abc4c26b056d4e4e06d83ed06021de49c9577b8b7e1942bb5c4751099188e3088622aed3036c173575f90ee537abaac45d0b652f6e3b58bda8c47188c33244f989f21ce2b99c7230e561e6ab98c08b01120e92b91c6632bf61992b5bd6b70ffd5c6e180962eae23101c8c38400adfb0444b3856d586265b52b72c7670d695b563aa9274ad831d9ca4e48998cde22644a956b78d7614fc3d0565b862e14fca3e56598bb6593609f81350736059aa3ec62b28fa199c2eb9202ac171b943f9876708aa1ac2a46c38b080d520630a85390cc951fe184962ea77f18ac3ff87fd071616d42038667062e4efc29f54698cda10acb5b537f8c524dfaa31c1692cb5517639f948081ab05d406a81c2a81305cc0a081c0a77f04fc09a8166969b5b040d1850d16990c963398325112d4ec605f817503454eb63fe87830b6a5bf29cec757093a4e7401953a387da596a35bc6b7088a163a9cec43709ad156e4c9919b1abe0bbcb91964a8937126c309855aa72b0e449d15367926a19b49b3537784ca4c8a9b3d45d12e94ce613082f305214b7e3b9947e973f1fcc5ab4945ac82251496f463d8262059a1b6cb9f07d20db2010c0210c79073e3388673039e35128e3c313238e1cb469149798c72134e25084d312f14cb63aa879aa647211c1d64b1f8ece2c7a8ebc73f104a374e4c88dcf9c2e25d2691c75506261e6cb2b848707ba313c2034b9f973e0fc41b64c7f841e5c6a5cfcd230fc20db41f08dcf173e0fb45ef8323154a2d6c5508c8f18e21cfc2a4963318862e8c6428c7f2c1e185c70b4b9f9b9e0f7469187e106da0f845cf83132d360fb45ef8b5b18e21524621912b190a2e8c3568c7f0dbe19bc6454a79885629e21c1c21b0705348e1b683e11a460fc41f681791b9e0f746e98bdf0646323c39f91d726462d6cb198ba2a6471fdc2f287e1154231542a385bb1c0e31fa8ebc3230fc20db41f091a5094a36c45ad8c8522565a645d151d1ae365022863c197056936c639f88251886264c4c88d5f126a5172691c36d07c2348c1ee83f11b61348e1b683e11a460fc41f6908b96b62e8c8958bde9a8322f41a14d238fc20db43fb833307e205e46e783132d36374c56f85e517be303462a8323258a151c2dd899118fe24446918d41230a5a8a6eac7d71739374e309964c9b9f0db41f08db197be2ca46c7c32328b518f603d813686db0db431e81772759321e35d919a98d709648bd4c6981120c6a219c5370866135a627c39b0732480c04a853d0f3d18f631e85490be20db4b858ba3189e185c60692c51322385c9ce4c4f8fc218f42a4836d2e162e8c18f8c43190a0f4c0bb8757297e45241de83bb04f61eec19796b32ea9310e336934f2641302696291932d192f2622b841a8c7b18f45e48c7097a30f4cb054bc986da0f4ca5f973702fe45241de83bb23a21c9439687bb0f861f3cb2c932d2af64bf418e836d22921f845d18b2919160e4489683cb0cde5cca31ecc7106da05fc897863c9777014c02881bc97274ec44c8463d86da2eec6348c430c7a19b4b858b93072251bc4be967297770db4b9b817f229232145d18b2918aa19b42a39788973b16ecb884b2386022c8a5abd13d2af64c1a5a6c0b1096d2c4e0b5816d039d))) (q (ReplayFast.packedGroup 6 0x1dec02f87e10646310c1c4861d040e083433787090ce220944c88911123624d42b5856910021ff423783930dae23ac1ca88fb10e604a408184490b1d08363f0805f039e0e1c1918c4307121874103897513224b144128c1519021cec6ea42079806316c5c892c50ea20f6c3eb8991243e15bc48889350716048c2b487fd06c2107435d8207041e08321c4c7e106460e1c02f85c70b760db45388a6d18064b144c8898b12ea471419287150ce2189c6a68c4b162659921c3c1cf0ea6017c3f087f7064629e46e791c70c8e17941c483870c2637fc5ce89178f72230e0bc9326870f18741c387090e2a20944c8898b122224d48e2971323d6374a1c3c7e1064625d44b9921b173a24f4461897f00721f5c1c3926b17310e263fb805f039e29e46e791c70c8e17945a687e10646310c63a861b151e245c4128709071149ae30d979ea38f017c3f087f706460db429c8615220643ec70b8fc52d0617ac07793cf2436053c0b2815f03a611cc01c90811e9622341c9804b1099373e02f81cf14f20c8c3f08a6f14e6310c30e8c5b1722583c1ed8b1d28b60f8cb088b4e94f316d42e3836d0c1f14e496d41cf80be183c2a38a7314de31948e081cf06da171c3fb85e50fc22d346018a7918b61874be19103172226441ed8935215231fc1e48b1c969b184c88148e78fae171c4b9970e8c1f1fdc02f81cf0bca0db43f083230c1e25d44c88c43169a5f0a307c5c71c0d073e0e786110c1e5f0c4c888e70a8a44c269bc76328b9239e30887e10646373a38bc04f0096163a313c6111a8a18442f88647039a189c473460f8c1e073e02f91c10c8e1f841918c43039e5f0c4c989911156244449a89752d921c5c38491c7150a312c63d8c750b765a8cb3989770da21874091838b072a0e4c35d8b990d5a0f6c1b08b2103da0f2414795351a6d471e19187e12f8626444ba871512225b244c591c50c8e59948e385bb2d4618748e8d1851a99471ebe1898b238a1c54b32816b02da017c538926a839f1f84191805f2382310c5a68991122224d40e78c4b18ea16ec3ab861d2e26374e3eb8b98839f0c8c3f08c43169a26444ba871512225b244c591c5118a18543238dd32cca36f40b6816b0752073a5a6c8251052445c39f83c7169947062a48547189540768ee95352da5387e1ed91c69c1b387cb4c80251c19387e1ed8313041e1152706c3db0ea21f5c34e83132d324cdc356820f086a1bc4bc991d09b831b7c34c4c818c3a2df2310c6210aaa128489994890cbe4c7a5cfc08d266525ae06d914e9273325459986ad1761017e56f805e81ab1d8436180d4912347bc8eb48758ec21e0a3bbc3e31681144e990894d2c81115606282b480bf4a5402f43898fc215242e383232cba225c461893b12fe243cbd597b481ab25ac8cb405f87120db42e380d500be1f8430e8b9907b6115460286170e964b144c889352f46465c63a86bb0ea21f5c3568b9f0d2e44f45908c7722ca55ec1e4901c88ab035402f838906da171c30e8b990a26115230ec7e107220f1c9e088008a272a1c541832307b6583cb088b2116a20f8ca2d445587120db42e380d500be2a1c54187e1064631d49908991126a465c40086bb0d7e0e2c1c88c7717321d9c3f989390d620f6c22a851316423edca2d836107c204d490183fe8a274d4c06293f112c10e2606a805f0ae2191c31583891c3e18746a6438981aa017c5438a830fc20c8c3159481180a4b144c8893507122e641c883c729050e261ed96592cb65adc203405f8ef615c43f083230a92017c1b685c718860e2433787090e2a20944c8898b122224d48e2856b0ad2465c400966508de0e541c9839102d61b5ca59812887131f842a483231886171c3bd965d12ea225c461897f125626444879197100220949628829222e15ac2b486bb072a0e4c1c8873b0e164ed420e846f2cca05ac1d48129071221c44a086d70446144c33a913d0f6a1f5c5be8b4115e6125cb1f4513982a2cc49a98b5e80bf191c2a4877b0fc20c8c62185130cde1c2438a86710ce620944c8898b1222231449a91c52d9259940b6816b1a9a0734444888d107223dc023805f00c226741c386d707b64efa289c7e10a920c8c62186472cba25d444b88c312fe24ac4c8890f2382209441492c5222e5b2430c870b07860f1cb32816902da05ac1d497ab2f0e52045be8a31145a305463f8b0488b7143433340d58fc2144c63d873f01aa0db44128991126a1ddc8cb40d58a2621d463d873f104a264c4c8898b126e24d48a68e0d0cde31dc3f9870f0e2e191c39f8a830ae21f84191862b11222e641e3962d23ae0eb435d8b5107c24b7c06a8c8108b522463368c75150e2a0c1ed8c7f16420f246e08d370c3b187444881cc9c1b35143238571039a18ac473c8891c1a239c30e48758a2631ec39f87e1064620944c8893512ea151443a85b50e7e20944c9911f0c56522463b87610d8646b4353919b16a2086c17783ed05c521d63f087fd0eef1aec36193a118ed144e2b887e1064615243bb836d0b8e5f04289861709524d3c38487150ce220944c8898b122224d48e2856b0ad2465c40085ff08de10bc1ca839102d623c443a8128a69f0c8c3f085c72f821524b2e889712fe262c4008391104a445c39f8b4da69e3262289c36d0b8e15243f087f70646385c881965d112e25fc48791971002) (q (ReplayFast.packedGroup 6 0x1b0ca49494d8e7e1a9c4a68824986f017c5f24c31986230f435f8c36985f30bc61c4c458dda1e82141c28309712fae4b8947b27552fa62808be788f6117a5ecc7ed10312f4e189976097970f2c94d46958ea21bb4ab5929d0d2a1e648fc8814974f0a2473e4afb890e55c2493c92717d528461248a0d82aa4772493cba717b22e2c5e58bfb17d216fc1f88a0d0e161cfc3a68be715f61da42b79657106a2f4c2868619124e47aa506c3f117162f2c5d38bd9104a283430c861b17a62a8c4194a0d97f62fa45c58bcb174e2f642df8991126a26544228a11141a5e7a5fdc3f10c8a4dd25fbc3f1250d2e9e0e78bea973b12142814b95890e4bb25c6c4510a052e2e94a8bea970f036c28246b38ee21ecc3da86b322ea0b4e12681e505a608aa5bcc7e9106d2d3611b8dee969712a4abd4b23901e16543e84b19a0aa3b9c2b3904a962f3ecc7e085671dad2c564c7842b28ed2c462a4856895d7125c29384d6910f20fc443816e94f344b41e581f914c335044c8427584ea478a52dd6d10f05295e35d8a55ac96294e49093208b971d4c2e54a51891e251a219c4990865287e33a978293c71f34bac49a99046473a4a4c46f2df125063ab96b2927b20848b748fb87b22c8a475c6112261239e1f4966091871d4cb9648538e924e7a3d8c489281d0d6e0f1835a8edf45a404a80510a050ec61cc83b08e370c04bc447178d761afc3588c9e8e1f022c38247098e924e7c0fc89488daf1afc64c46a9a3ae48648d64697a6ba1c6a31ac40706264a8a313c3dd26d918962a48a8f105a1c2438589751256446a30ec53909ba1354a0a84992b0652722e5c5390f3d172629c94568a97149c28043b184ae0d821c4c3130f610e0e0b2966b0749073e3ba863080bf0e0c2a385c90a92017c1c48b870a8a073c3f087f707620db42f285c72206184c5bb92c5132224d48cb854b0ade2e322a5c6390d864c645c54389839e152c1c4856f8c72126a1c4c54b070615140e7805f0fee0ec41b685e50b8e0e24881454b87b60e0c2a38549039e017c3fb8a5314ae152c1b685e50b8e15bc88190a90ed2185c1e48d231621152e1c185490a8e017c0e7861d0c2a2fdc96289910b96152c62445cb8706151c2a481cf00be0c8c2e58b1128b60f8431a91fd188d18761ed83830a8e15240e7805f064642b41e48b110b9631243b4852f2cad172e52b8a5307b61f8439f8db1104a31144c993371646583cb4c911f2af62d2c01891ad2c2e311a2e4c3830f560e441e396dc871318e42b783db0b8e0e0c2a381cf00be1f842e487d70b964b144c8898b126a45348cb88010d761ab41c48b190d862c5c3b787ef0d664c1c9b993f12ce90e2619182630792516c8f6837307121a5c8b2901a8b9717243eb856f0c260f6c1c18547039e017c3f08bff1442287c39f88251322262c49a914d232e31fc35d86c316022ff413183c923da0e222e4c56f0c260f6c1c18547039e017c3f083230b924b143a58991126a5e8c8cb8c590d864c6462b45c997fe36c45fd456f8b8e0e0c2a38549039e017c3f0832314aa2944624873f1b6220946228991132a24d442291970d761b0c3568c471622516cbcf83e12e3d153622c92fc8763189494b43898fde1dbc359869727e20fbcaaf438784a6101a1c1c05f0fc21fdc1c183870e1220944c88911123624d4b64856910021ff4237839507260e2438b8e071c2e179432f86470a990e263f08709104a264449a880107260e543fe846f0cde073c02f87f71c0e385c2f286590cbe191c98c8d4d1bf22984ad84387870618743f083231886073c02f897512e6225c46a892b127a264448c897f121e4b14414882510021ff4b64856b0ad20f0c38687070e161cfc1ca83930d760ec41b683870e2e47acbcf86190712126e1f891768713225c487856b024625cc4bf8801071625d44c888250e7e4b141f8966307122e54b978b78871325d44c888250e7620a41e192c518860d840218dd50e7e4e34639849b18210e1e4ba8991104a1cfc39d9117258a310c1c487690f360c4c58a838715d50ec6237812307160c8c20083e107de0ec40b48105034204a430a8871128223bc36b842f08161aa41bc82230b1e2d122a6cd4d2b6237e21c1c1cf0b8e0db41c1854b8ed218c21c1c3230fc2017c0e785b50b76171c1b6854b0e1220944c889112d92262c8e2870f0cde172c2e48c431c2e353430a86110a9a15bc1c1839307221fec4f1953523350e0e4128991126a23140e787e106461ffc35d86d30c4e1dbc3f791fd0d660f841c14627904a264c49b890100be2ff4530901c8adf31745ff9735189115366a68709104a264449a8993126e24041ed8dc7079215343ff838b07e210022a6c6bb0ade1ab458c89a90a9a2c022b7cc5914b62fec2a6c6d32039152e621897512e626444bf92c51052445c41283c3078e1cec39f83890ed2152c35d87ff0716101c189879725b62c022a5d49d0f360c4c580438998b2299c5328bff1632583c5c643878ea2239a106c6c30d7e2e9a103c3f123f9073e02f82070a8e29b453891c10a9615342a281cf0fc21fdc191820d0c3a2e441ed88c318064b143a589931322262c4558935229a20043fe83952e9a1aec62d87511c1a1f5c58e86970ade098c1e4945b03da04a41d78373052a21ac04d8853107108368e085c72f1e0db2103c387039e) (ReplayFast.packedGroup 6 0x1a9c9908993132224d414087611876163c612963d16922f8470681db0fbe4d545e38323188618449e1428183b62f847068745126e04346af8685084e5e2c88f8a4d149219b419987850f0603c411f84ab128e0a0444d889d11e621242e18c252b4a163c3528c3a8b871f7c2e187fc8d4f076c7068c3f17c21ee48989321131647144c88935132624dc3a2810d0d4e3094314858f18761f743b093ac8d4f309c2478c3f0fbe4f0c95d85ff0c3205a49d193ad2c7a2d222c7ce0d0fc2374a140c23f050207640fd440d83c209f21f9ca530d090dc626b819b09b5076e5f0810d0e8a38340ed88251326357cb2581ed0b8e264449a8805071624443fe87a7264e15aa1b7d3c1131d0a464c892c483b72f840ed8e0d00be1f84148810d12ee1ffc1c5836f179e285c50d94752cb64dd21b7c3cf07d21002148ce0d0f760a4402f88e717dd0a465f081db17c24e7c5f0810d126638344a8829106e24f3c3dd87e126ce1ffc02f836f0d4e239c5c5937f17790dc65f087451c1a171c4128991126a1f84a4242919c1a0a4435b87e1021a4d541e783e91a6e2d3a148cbe11c1a04344bb81dbaf4a25fa086ce0d17c21b1c0868371183e1afc64f8c3f0d765054a44410d97c2076c34183711c1a1c5c56694672642262c8e2899311560ccc639848f0d7617c43a287bb274230943ef93c323d6310c2ff8c2d02d214bc086829106462f1a148c53b07e62c3c5a4826105220bbc3d0410d8e2e0dc45f08e0d159a519c2479321131647142f8833318e61aec9d08c25278617fc3ef8c43021a076c2108a4d1492026c1918325110d076e38b837117c2383456694672642262c8e28991126a246c4c98901066631cc5268a49091e1ecc3b386bb0d6211143a286cf0d8e1b34ae484b901d6076c20693a1184a1f7c8f5858f1002052c513440d8be210320edcbe10e2e0dc47068acd28ce0ccc6398a4d14921ecc3b386bb0d6211142f886c70d9a1fe40ed840da786520a0edc7452642264c480848f097257240758d5f0d12262c8e2840d0bf217fc6218649013604340ed883d256531ce36786cd0d761524962941513222444b648c73274229c2566c6cf0d7e1b341998c1b159a2b2461d8c73885615243a292c51812264c4c88d5f12022444b8695c9274e49ac2b4810d01d6054c958471786e22f843a28e0d0d7e1ee438b8c1b18ee30ec2158c731916171c412940f1322318448889352b865d5c25086332ea531ce5f08e0d0d7e1c5c6398c768e2f1c5c6ff8c7306e2519c35d8e0d17c24e84a0a8c4a9bff1c5c6398c268e2f1c5c6ff8c26922f1d54a53471786e2519c7068be10e8a0db44128991126a10ac48895c307b65d5a359c73709ad0dc648b8be11c1a1afc36386bb0f664c7c1b88c9f18f6323c990899112361dc438b93a1088a426c63243719c1a4c7c48b8be10d7e1aec3598c2718ee017c5ea935506e22d42359cbe11c1a1afc35d87b30d6630ec61687670d621114a4e46b39c1a2f843a286bf0d76171c2a488251326264445589110ad2107434187530f6e1ed43b585272b96230c3ce825f01620a7417786b305222cca1b8c3712742312aa4ed3211322246c84d9483a742309298fc6bb263e5b0498f8e0d17c21b1c35d8c3f29062d941b89489a7423192a41d355180d51de82586831fad51d631587b90f66176c09f85aca63f2f8470686bf0d8e4c7c64f4c0780be2fba35bc05f179d0dc65f087451c1a0dc435d8c0686e30b041ed85471c1a1f7c2dd8be10f664c8462189911222246c49a96a32ce6048c1c5836106e24fc435b52f3a5e6209aa33cdef17ea3834626945d80be2ef2a2bc6c70ec60bcc8cd4c4d87d25c2a310d3a12912188462654158b76503e21592c526124b4a9e7d6ad2783248496253bf8ed614029dbc29501d20a3a908d2110caa03b40738292a42303c407582928a3b03bc0e492110a39172630a85c88b8f171c1b6539f93224c829c6c4570a01374e3148dd2a6eb5adc6d85373a742249a691c6411a454db61f683fea69f16dc9db53338322135a998c3c904c64472993c12324c94c7e3eb93118c5e125c3b585390ea6140430a86af28cd4c1e4c9932085071c6414152df8e6e13dc17652dba642264448889931202152421593312b9219242b4529787d64882935c549085615b290fc7552bba1e7a90dc62f0a0547e621594772755233e1cb88a1119d433635e90cca3db1284b1d51e3916645028e7c3d90569345668a898ea38f1af443a51978c2a42b28bbc5b720a938363d98dd51c1945be082901d829e559280dc5492d8538366ff8be10e8a1f5463e8c410a924c844c98991120224447068c21085630249d3856d02d202c409183db033938363ea8dff18fa31046a08bf10a922f8499089910faa1ee41918c4326ba1f9c6508c670c824dfc6914dff8f722a5a5f0c7d517c21f5c3d98dd519352f865f087d7186a37be3d98dd587e24d126e9c7b92621373e0b48c089a474e84bd08c4d989a5d525f0cd2317c24c643228d238fae30dc1f4970b1a4536c61ed84069a9b115c2d94be197c235063dd88e697c32f84691c7d7186d32061ed840098e71ee44754be18f662f8495b836c97c3017c2e387d70f6631cc61c949917c231fe1f8922098e752644934c5d879e0eea62cd2f32589315e3b494749893017c4934c478b36179261cc7dd0e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x16ca568c3c3105125de0bc91a490c319247d04281830e5a3c3e187cf050117f604c886089c713ac271453b80ae567a269d73107fd0476651811d18f205e408e8c7909a6047431c8c78823b2e8408e861b19464a54631411d8a762ecc5ee8b3519460f745b183c717da09bc1f583b9077a1f340b48be10bfa24bc4ca8ad107ba0fac13783bd077204740be8ad3297e00cc3e787bb104a4c84962873b192e30744bb8437018a47fc20d84db08f252f25b1cb6310512f7629d8bdd1765302e0b4913896c72d8c4c84bdda25a26446518b6387e21914a118c9d0c7e318c18f854f2d5114ee29d8b350e9a2d8c5f6832719460fac62e816917b92d8e651853b166a363c1f083c9105226443229423193a19bc9a2863f0fb6318c2a78989864625d229dcca307be14ec9c9864507e2508c64e8b631312088c1ff9341204526265b18c9d22be088c32290228a7726240b4853b17da4e4c1f18b6297c312342478c1d0eea46824c4c98917bb467c9c58c3c974306940e78ca293132b4c56887450e9626225acc765059d2c9e4c992c4953b096418d4989adbe325a3eac47908bd1eb61f792048f570c8499144a7821a208439784a72e05183641097070c19069664881a518de05e44bc47178a9225d22d2c6770fe611743b897550fa21ae4a1d85a48e17128c06b850a840f19b43a291b12515069610381a507ba32441f88c7317c1081e4c48bdd164e0f246488323185615248de899126ba081c644457f908e0eba25dc7ab0f4a1eb48aa41a5834a1c2c605857f192106962f884bb034a302a25dca9d153212ea385c98917ba2a7454c83c9078e2c9c5d084bb9922583c25d8c828aff26245ee870b07920f1c593857f17411c2e385929518a51c2e2a7898917ba31cc65c41a58952185c0d2457f8e96123c1ef87d512062a7454c84bb19064cdc10786ad1a46107424181350972490cb9444bb87e226245ee9295268a314c3ed854f0646310a0d2c3df18561f5448a892f09522d64849957b212e12ec058857f226631bc2a4968d0ada05a40d2457f897602c43ea891518a6151c2b68123034d12ee6de874b0faa2454481898917ba4e9c637913318a6151c969857f0e2d12d625d870b096934de33b86750e01348e1ee820f266e1ab41b083b109060e6c04a9243191b030415a4b59883a10ac99b8c8291f74b1449093aa8fab26245ee87d507922c9c1e38ba1132a2a7454c88fb1816583c9908c8291f7265496247d59a6e2d646918b270faa32344ca898917ba4a2cadc8c8311f62e8269bc8d91312475c5ee4d23932a46f24aac73f104d1f563ea8d230faa4d445d083db28fd1f564aa88d913122f745ac832307c61f545938755062632443b4879b0d76254c64487ef18fd348e9c98b2698e70f843ba864510690b3e1f191d7044649541674be193122f745d08be1164e3166a3588db25212f864c48bdd2eee323439f8ba12c664e4c5ac4b8b84ba0e925a6c25704252b3619682790781294e25486169313239c3e19499192125de1f594bf0eb209bc41193b292a30fa48a3491b814a00ca3ebc8212d691f5613183c907591c5e191889723a51b3e2e38c910b6e319a35bc10d008601041b346a78a525362352d1ef075d170e32690b88a97125c2a5458f809a2d32255c4290d9a1a1222ac3df08a90a06b348836821b37bc08641dba64207b44c98d5f2c9504360ed828117ea12ac1ef80c5021a2f849a98b490b1e30fcb1e855b8ab64c822c7ca4f1496387a255c1db161e076c5f0810d1c1a12ac61f8d41178e0f249458991126a163c5a483db06121a922c7cbe103b635045e383c911224a2a255c1db0956098c1308bc726aa2d22255cbe11c1a04340ed85c30b1e0a045fa86a7079212ac5e346a78e8a4a2c4c98d5f115624dc342965f0f16107405886218a1a5caa2e1c2ef05e62d241ed9355178e0f249458991126a1a922c7c1db05022fd45f08745021a38343a98c3f0b1e2f1c1e4928b1326264449b89350b862d2431082ef07b61a963f087ff07164db2310c1db1c1a0a045fa8753187e2f842c78bc707924a2c4c9893704c61d1408687d50f721e143c587610a1a30ecb5d8615185a52546918c248b8758f4b70458f83b638341408bf50ea630fc5f084aba6aa515c5a4428198b20a02213cbc707922c3a140c4270502076c0868e0d0f7212ac61287df0ffa16d4962898b238a23ac61392bb0c325e52255c28117c2076c706858f18764bac1c584ab0a262d222c7c58f084d12ae1848db0884f076c0868e0d0faa1ee461692c5132224d42e18c251a4630ec3ee81db1c1a043461692c5132224d42e18c25084e2f844c98d5f0f721f54254978b03da12ac32086170ffa19243278fc28b871f7c4c444aba2660f6c30b8633225e18840c68c3b06c20e2c975442797c2076c962899312021d143dc84272dae2a5c613442797c2076c08692c51326357cbc584270956170c1ed90408b8702c40f683c305160ad458744ab821a2f840ed92c51326357cbc582810fae1f54255960306260f6c587828b216112ae5f081db021a4b144c98d5f2f160a041ed80b103da428c1458961161d109e058810d17c2076c96289931abe5e2c0f682ef084d0a065f081db0e8a043461f8281185a4b1428889931abe240449b978b0f16296c0f682ef0162109e14391cf161d0a065f081db187e) (ReplayFast.packedGroup 6 0x48f41cd95db16e147be36b8e249b6f36dc6f146d7a4be19d433b811d0dae327a8f0d1e108ea11cc6f851e1a78a3812687c6750cf2343a6dbcdf70d4635e269dcd3b1c49362e3a295bb264135d633b867b299d358e33b86790c66117a64dcc37193534f633a8677278230d269dcd830d4637b2696cacf0446276a670d41919c12e563418d6296e338946ef86831ad52a2669d8d4a928b362c6c8451399f253bc69542218a26204433a8677172a4bb4243894504422a24958825d13c244543348199033652623bbd4ef1a3508861108513073a534433a8677172a4bb454487310e3e0adc3bb896c95af32648f78bb48eef021c1bdc7310f9a4eca110cb9515124ac412e89e1222a144c1ce94d12a0e19d433b92ed147e121c23089450c8e20443fb867b045e0e2c39887cd07f60ff41dc8ad7044235ec6bc8d771aa635d46988d73009e055c077923d06020dec2bac77716e90dee1e38be503ee521a110c6750cee15d464a82210e7e0dea2bac73d0aea08841bd45758f9a1cc41dc86771762249c18f8a79078e2ccc6d9830107c62d821bdc04d0c8e0dec6f18de51a7a055cad8437b84461f3439883b906f648f41808b43078e2d021bdc04d1b660dec2ba4ad78cea19dc64f8ad719322ed45b88bef078e1d146b98db7044215d25cac5130e3e2e548f08d2d07460c64a254d2d8e4e1cbc696529f844630ea5cac9450e3e49d24a2d29f07c219d45ca8c85128a144c35d87310e3e0e741fd83f707ce53445d18bdf056e567c594529f8e4e251439886770cf6097411782e5172a19d464285130d760e2c3e6839d07fa0c045d183b916520c7c91e8708a3c319d433b91e0972b2e544a251e1890e53c25cac513102219dc33d825d045e1c9c39886750e3e0e8c5ca83fb253e0b9c6f480f7090e512c9764b958cee19ec12e822f0e4e1cc433a82e529560c245ca49458a26204433b867b04ba08bc33a91e1073a0e8ca6894bd2956121c9769529128a57b46eb49458cea2d7c4eb89451ad557b633a8677090e4bb43cb95b5858a366aa94c6770cf609741178d82a97b1f3433a8677191632145ad8ba3044635d46a983e303f22f7c9cb8b28a3c3144c35d838b0e6219d438f839d07f60fdca6882b723c252f46428ba316520c7c1e58708a97b144c1ce94d10746204433b867b04ba08bc33a8de91b0635ac243822325da2d7c4eb8944a3c319d433b8c951762478459954ab8a2620446f4496da47a37224a2cb4113b607e4a55896d15cd231e59c8aff00be2c3a289c6770cea1bec12e8e0d0e020244a9483a5091252f433d838b0e4e1cc43e6871f0f6e595c3cf91d5169a0bbc1fd83691bd20ee446386690c2a065c289894528bb2fd4a2e8c20928b19d433b8db507922f945a1892717e225145e345138cea19dc59c8b311666144c57348c7834a2ca46458bdf16b61f7419182630eca088c1f188c6ab3f214cbbe946a93ff27fc8e98a1aaae31224aaf556f84ba3832aafc25b1a6d505633a8677282a2cc2aaec6750cf648126aecd61195e12c46ae55359a660a1469c55298e4e1c7c1fe879ea41f1c9c38f920ea47b48f4a8dc3cb07922dd2a5ec6750cee0974a5e54c18e4e1c7c3cf4db5996e36d42588db8a97b120c38051cf8cea19e497c84410c2a473aa4cc72f0e3e136c6fd8cc91bbe52cca4c4d158e8a3452a59d4c119f152764eb89db2b8952662588bf4a913084c1a982baa5e74bcc3ff5485858e34c2a41c251045951fe12082451aa951d633b867b062e0c2411654678cea44b41e5898b1ab245340fc946b17c9515e3df87b7102d50ee1ec840685ff091407682fe862b19d433d804304a60c5410954238cee19e42cf845ea82b2ce435f8b32a81f44b4a288afea7872b3c35f8adca78330ec35f8c40a76757141df4d3b9a7634ba9c5c7cd0d6e1cc433a871f0cf61edc1ed836328b22d348d480bd05754d4633a867726a12d563e687b716a94dfe01d8b358482521a26cc257166a122426c5375867e358a9b3c7630ec22d829a8cbab264f1af45d8531f87b2084a2bacdb91b76191c69c80ef02ae20b4ada89910aea5aa2975c321078e0d0a6c5cce70ace362a969cd6b1b360a1c66452bb9ad636b419f8cf8a56709444af52b18cea19dc046808b0dfd497e33b925ea52319d433b96eea503186c63a525fa4be1b1c35e8ca0a4bf19d433b9667193549563c08d9aa41319d433d82a3240b094c10951ff9a96546c69951ef83f22cda8f0c1f91ad5474e190826303f24a6c9408342a39f1cbc33a871f0cf211fc26e8440a363002cb11519f857644c6a2c80bd235142e640b84892499426e08b9528a12f1efc33a86770f6e1bec12888172047122437f4d419a8206927d0c26124bd38362438d369bff2edc5d586bf176137be392872d0f35374e0738dbd829e07226a0c36d1859348e242853f0bdd32e6242920899473dec72782871f0d32761b681a4992f3f1487d864d221932467e291030c9e43ea644c1770379320e38e95ec946f0db451b4c798eb21b84af84c738b8e2002637cb931059318e3a586c329164b1262ec6f70df20252629c71d2add30f603f807b0bcd30ae3b5805700a2125c8f04c1d8dc2249a5f6c6bd124d2f8603d807f0bd52f763b5872309ca1e625d9c47b090a14025d0c6e32dd92d8e9678bd4918323041a34b3580865572569c05300ae)) (q (ReplayFast.packedGroup 6 0x34148a242e585860b3c1f082211bae1b5c6c042c38cf627fc33a82c3042e0b3c33b82330782354c17283a707c61adc2ba43c18cf627fc33a82c3042e0b3c11083731aae2fb433b8d2d059e0f8439887cd137e088c1e08acb2b890b9617286770cf608cc4ff86750586085c1678d5307a615d466781f915fd0b9633b867b04660b0c4ff82cf07c21cc43e683b9247a25b46b942c393fe0b3c1f082210f9a19dc33d939705ca08cc2ba8d7f168625b46b88375072234045f882c3062634f26bfc675059e0b9433b867b046608841f18d7f1b3e42e41898db2a1730b3c4ff82e504420f8c6bf86770cf608cc6cf94d10e621c7c8cc4d7f85ca1c9c38f86bb294e47ba667cbe507c62d7a172c2cf07c227fc17287310e3e0c048cc4bed8d6e2d02172c7270e6219dc8b293d505c927fe33b867b217208cc11082cf07c21c9c39886750e3e4c748e9929106ea0dcc680919f05862fb41ec8b4d13fd2fb685c86770cf608cc39882cf07c24c74948837306ea34048e98053233e44c4161cd6f059e0f8411087bf0f961f3433a87b707c60b0c16582c917ca333c0d481b71a3218346bf83ff17aa0f0c5f6519f83da0b3c33a86772aba0c4c8cf83e3124e2f94a968beea523474c0f68731059e0f8498e86770cf642e411982211ae226fc948919f2ab94a4685c86770e620b3c1f0931d0cf608cc1108d71137e1c9c38f929113ff27fc6cf52918cee42e433d8233044235c4696938aa3a708843e687b723a542e616783e104421c9c39887cd0cee1edc85c82e522ca474e1ed8362a17308841848d3d0dae287a6ebc7270e6219d433b838f05ca0c246d9cd3d0df5367e6d583731b010b863df87b7102a205c0b18c5c859f0b8416783f91bad34f63df86750cee1edc85c88149a0b19dc33d824d045d0b3e16787270e620fb48a240ab808219ec33c80ab022200ca36bc2210f7e1c7c3db86bb13da205436b42cf85c20f741674cd384c64c8a167c2cf15ce19d45af82e10e4e1c7c1e983db16862d04acf86bb13ff1e6c8f746b796be07e4573438f8cee19ec128822e85c30b3c69e91d31b6608846cf89ff0f9a1edc1708d05071e1adc1b2810f036a46a469c8cd3012e0554360c0e10197497c065438f871e0fb45a042e1871e08846cf87cd0cea19dc33d87b700960de40a58d73045e08cc170916322ca08d41288cd31b120d8c6e280e313f22eac9a886c105f90e3e33b867b071e35cc1f68232871f08846cf838f06f234140d581b51a3a34e466980e12a62497e915920f911207224ffc05300aa27fa8e9d1d3059e1cc438f86772522497c18082b722ca483a92fc7310f9a2d041e3925f16854a4639887cd247a4b8c92fd49d077d474e16782210f9a1edc1b191d3226344c43db82210f9a0d8caae8406a41f1c9c3989768a2631edc11087cd06c607b4398871f233e44c415d4a5794ae1e72898c7cd0d6e1edc898519f8cea19dc177830106262d7c5b291ef0e8a4d9c8cf51d38cee459439387310cea19ec03e805113b6084c18082e6a33f5184b254d3d8cee0b3c5b08d3d07da36ca69ec6770f9a4b8c4938acb159e0884398871f0f6e0f241e38b3317620c048cf4c9b80be30ea5f6c5f5040d0b3e33b867b058208cc6c182cf04460f4c33b8acb058234b41bd42cf859e19dc33d82c1046625b46c149ff9a0a0de46b942cf93fe0c8c33b8675059e0f0cbde88d711b6447c4cb895325163252167c221080e1edc3df822117da205440b848913fe09941d386770f9a19d4177924d062655741b18c9b0eca48f41674c9b8cea19dc64a8b332b3e2ec25f6c2c10cee2fb49e2805f253d2fb633b867b058208cc6c149ff8cee19ec16082331b061efc3db82210d7620541608677278a017c69e49bf87c625b64938223168508861108e25241e35d411087270e6219d438f867712da2fb44df879b0dae327c1ce82231466354c15b8ad6937f2fb44b6920f07161cc43e6867705de0fec1dc91d3137e327c5f787e50eca0f8cb2a49bf84b2326c0b283a50f9a483c39883fb07720bbc38f822107161c9c33a879906260c6403b8485240648344df951b13fd474e12c920f1936059411087270f9a19d438f86770f6e0e74ba786d70f320c642429203278648325f6c96d241e326c0b282210e4e1f3438f87b717da09648e9839d2e9e1b5c3cc89ed063212144ed8094a3a71f34907873107f60ee412c82ef193605941c58675074a497c64c8b6517de2ed418083c723a62cda92fc71f19360884393879913da0c6403b848513b645625f6c96d0e3e483c6ba82210e4e1cc433a867b0f361b5c5b283a1073a4ecc10a8bb517de0adc1e38ad71ab125b638f920f1aea1c9c39886750cf61dec92f83a1073a08549a88bed23de4ecc4b682e5056e0f84a33929092db0c044b64beda4be0e749a8867b0cea0e8410a920f0e621f3433b93c107f60ee4a0a83c717da2f92a0ad20f1b914f06398871f056e4a44a0a83cb1b11483e1108e251aea4f041fb83fd0442483c8f794199b0656d46eb541585e64a428f7c6750cee2d845b286bd16bd326e11087bf0f6e204c64d91eea78b32841118b66a7831c9c39883fd07ee0b929d9c7270e621f3497183e707fa0b9264dc67b0cea088438f87270f360c5c18982130f9a483c39883fb07721edc3cc87bf102635ac71294151a7a37241458cc91936) (q (ReplayFast.packedGroup 6 0x35e4037841d055236e433d8675277635843e686770f6e36941b1833b174a0dcc1118dcd05b62cea681c06900da340a35bc0e119b6341c0c88051263a00fc05191a902021adc6864d078146014401f91a91a0e369c0da8d949b4f1f2c3e68121032e34326cac4f10f7e1c9c41bc837044135a6243938a9a0f028c028803f23521f2c3e68139024204040cb86b69a07561c09d46b7827201a4036806f09e213b46838de70276102cac342c381da03bc3e587cd0d6e53ac6c68051014600fc8d482c3027236540c88945832e0482161c051007e028c8d482c31a064c7468d8d69128a368eaa6886d111607324a2cd03263a1f343db87bf0f9613c43068051007e028c8d482c3024601bc20e89451b2a133432f86169ad3340c278931d0f9a1edc3df87cb0c1a191c6ca8d0f899a185a672c235048e09241218ce51b0d33de713886d236202d2679d3a92ac132f6232918a845f11a48c5406f9bbe586c6ef9367045e32f40378e05047a35d46bd406f9bbe44c433a86792a0201ba62fc6750cf653dc9dd925080df32f462f823d19e608bc6ef91311a1e353c67b8d790c9e01ba67bcd75045d339639886750e3e19ec6aa9489146501be037806b046a19d433d8ce5196249445198213066609fc6b44c5f99e632f4037806b046a08bc6ef91311a1e353c33a867b29f633dca5e8a3304260ccc13f8c5f198a35a69f7956299e732f411794fd297932f67048ddf2262343c6f48cbc99af56bc4244cbd9bbe19d433c93dd2262377c68791e1045e508c65a8d4f02ae0e2c6ef8d0f008a19d433c92f9088201fc268950519e6212403a8e27121a146c6f18cbd2ac2348405a95a922ba335c2c0909b1a1133ce01c803b006e53c46534cb59aea538a62fcddf226219d433c9500845f377c89886750cf208bc62f8cb52a02331266cc105109d32d66ef9131045e317c3df87b71032353c68786750cf211042688cbf197a32d43fd864f0c2a0692117c7310cea1c7c33b867b046a08bc1238249048608f46c38d571ae2084c9048fb0845f08d433b867b1b5608ec1178d8098bf317c6a794ab1bbe44c468791e119b2353c07380371bbe19d435795971bd533666ef91311a1e336462f8d4f01ce00dca5591e11c1e565c6d14cd998be353c07380370f7e1edc40c94ab1bbe44c433a86791ad2369c67984410d5e12a46f2940b10b233626d3c7fb034a377c33a86790c2a11026b4cc5f1a9e02c43df87b7103252ac6ef91311a1e47847078d690ff6473c0d24d699b6e379262fcd4f2956377c8988d0f23c219d4a7d8d6929ea317c6d38db70d5e37926dbc2491a9e039c01b8ddf009e502c42c8037109221b433a867b0cf24be42208093095202d44b7800b04fe04a4109937498bf353c6ef91311a1e53ec6b494f501ce00dc3df87b7103252ac8f080450f9619dc3278da50ff609249cb94231bc6013ca05884910b221b49fc85b727824be466b807f0126426ca3a85af1b6e317a9fcc7270e5e4fe4684805321361412a11ce0f1bbd4e5e6a78ddf2262343c0739527272e383c6f15397813600dc33a867928162164a114d699a9e039c01b94ab1bbe44c468786750cf2110435784a9031a549c04d80b510b235a4a058de50c9e378a6b4d39704925482692c247047e09146b494fd1b55336605a95a9013633640558d24a9e332bca7e8cb4a72f09241218da529fa3582555c6750cee1b1c3618aaaa173014c85c45d188e2146c90a85d0a263377c33a86792b06377c9cb9130a9d703b40738cb29a17055c0a48d0aa26344c46a754e3809e01346bb54d182ae3782a5ecd7524a144c6a6a87270e3e19a495081a50f3244c471254ab82ae529e0aa8da692bf08d44af9250a93b03bca8f4b81834a0db45c054998e4e1cbca3cc1bb0a0151d633b867b045d2ebe702952f1bd52eb633b9509175e0b3c3638baca8cf042ca75546186664632a11d5910881505612e917a975f19dc5d79508a7bb12a422053c58e4e19d438f86770df6557c3cf53b5828e4ed29e1c1732a454f0633a8679088237cc25484d12b5232f29d9c7270e5e14129c5c6750cee4e2a9cbc47f25f14e2e3cb924ca6cf19d433c9582a6a3151c2b652559c4a49546fd4e0f8cea1aba683ce0f1bce161c68643f38e8a0fca4fbc9f726a215e42be8d06a6a337942c38d0aa63b014c08b891aa5670264ab6929fa7ba02ca948c72f0e4e141a907c47b284547be0739572a3ab1efc3e5805300ae16ba8e9d1310349467e43b920ea3331214a7451318cea19dca7150b9821e46a284bc1b70b5d02ae02880aa8fab19dc33c87d49baf389ca854db38ba2171c2e9491b8cf619e401f891a8957093416c895e820f026c07480b2800f2234466888b113a21b40a8803904820cfc0978129072e001c0088109020e1f8442681fb03fe225c3a489430955367e3a394789aff02640594d2d868204a2154c72f0e3e0aa40cd84d727a133462b88962999f11f42804bed809a08f442449ff8f9a1edc904836527a926fe230955f1bb525b614593bc8daf055417dc0ed116e0bea35bc0e101da33421c7c7270e3e51d41c792b30f350e3e1c7871f13da47541e0c2511c190e3e3df87b71aea0e3c40a42e58f7e1edc84b8814859f1afc35e811c8587340c0878ce684430b0c16783e104420b9410d8dd70dae367a172c2cf07c20b0c393873105ca) (ReplayFast.packedGroup 6 0xf8c702469d8aca0f4c38480190aca0f0c0418085074a226418f89d1072234343f08083010e1d4434e8cab13661ecc62b85ef0b8e41ea44cc89913a300d44ea8a151566475c90c8de691330c7c1c887e1113226ce01a8043008a28f450189c50ea2370434c83e314861aec9af48998fc200d4021804500be34344e18a050ea2370434c89270a921aec44c4709803219f42b283c3006a006c0428087063e08ac4ee89d713aa1da41c886bf0e1226cc4cf46bf806a275c35d86bf2d4a27424eec08501060e9400c85650786277450a874504ca0f8c3d549dd93ba285c4f4c74513bf0f8cb1949dd8722010c4ee927d0e8a00d44c69633134527763b4867d006a006c042808713671d54b2b8313216a1c043f792fd09d24c6200cc085010627ec5ac83a513ea00d400d822b1382006463f89b313ba0fac8fe95c713e2050c11189df13d21d4434e49df810a021c33e86bf0e023c9c7e58375204926ce02f89de8acb15944d98b5997ee27ea4d9c0770e3a00fc0218961136637d41e589a3292e26ea522c7651dd926ce18f8085006a006c115927b00ee1c7402289af007e010c4b0877b148a26ec4cf89b3135a525c11188d31f9a1a0c80c4a45810a00d400d822b00ee1c7402289af0106020401f8043010e29149068de3139a525c1118a091cae3f341438b58948b010c93b4565807e010c4b080350106006400d808516de2b6c4fa89b7079608ac1d2831f0aca2acc0fc8f1f252a050a2b2c03513aa010402180450ea2370434c8a45158e1aec3f28223113240642b28ee296df00fc0218961010602148e583a513f6473c5b78fd913b9473e0428035003608ac831901f06e60fc484751cb810a020c1d291cb010a020c1d2839120c531fe3d98c7f13f5472e8e791ca95334104731828b1fad28de51b8a9896b309945ac4ba595822e928f0c03504ca098c4cf4ac18d8e1afc5604e6586820cfc73251cf8082010c19d833d1dc1472e02080431fc60d0477951b1867e3b9a471c043008a238a898c3dd2d35426e1e98fd9808200fc0bb819c9f6300fc021826f07a252e27c4c3dd06353dde4218a909de3144487d4eed87961d2c33681f91de244a4896899311563bb44a34ef1926626448964eed895e0a525d0c767174137063a88dc09c1f010401f8611034d381613280770e761d549918df58082010c1e18fd916dd379e02180450ea21a646e086bb12a62b1a6e0c043008a37026f1c045135e49ec5544ddf87ae5a6a6e6c03f008604744db83d912c136de18f939a9b4f1d2c96e89709b4b036c3464921885624826cac7d30d3534b62cf85e69a43043498a49b586464c8a490d12d124244a24d9c9b524f626ca530d12d079607e41c8831f14c1343651e805f14112b2e5658ef09a130f6cba74d0383f22952652c51129152e963618aa895970d0419f92f294df16fc3ef8800933b1cec3a2873f0d3a2ab2311c74b25c10f9e7bb83411f1100d61f3915b0069143e0c9912e806b292c68189fb07ce2e9401a8ab90a1e2a0c31186112dee0f2c0b4817f142e0c8413191cb251d188e0fc874d0796292c04180410086021c41689931abe44a49c48a2d0c263b7c2b397710bce3fda287cba503f21d341e5803f008a152441689931abe214c9c486bb145a230c65293a114de0c7c3f38c42806b27ec5d2874d079609fc00d8043008a26bc3e996f50d362b543ab86bb0dc228b45658761105a264c4c8893712221d344ce803f006a010c8cd878305de0bdc17c850d0a22143c550862319462a0ca438549029e055c2b54d078fa64cd25d2c9bb07ba2e92681d26907cf0f9c6698caa99e305547764cd38c8a4b3265dc7450e9a26b24f2c9e507222a021f3c3d3010a020c9aa83a507ce1002655ca4b15b6017c50b4ca98e9a334a653c09901be4a7c9ed4ca595aa1af45654ba586025a6a59dc05500a21cdc39582ec9147102c03a88fd1146111a4f5c0f52eb520de07a831a887b11dc21e46b7a8824f8414b42c38d760aa63f2889883fb1d1ca54413180d2353a055c40b1a0501a6036806f01ce038416180692a0a32946b484ab198a32c42768cbb08161a8c0988ca9015632ac08581fd08961424a6f41fd89da32ec2c384f1198502ae03784ed1976102c05584f1194e330c2c3958912c504c6073806901c232943df8727036a06dc41b4069858603bc06e806f083a19d433b867b0f6e00fc9dd86b7293a0aa46b08051014612ac6dc8d7903fa1a0c6fb8b3b0262348403490b9036a33c46e68341230a0dcc0db8da5285a37d2098c67b0cea4eec6b0806f083a1cbc38f89eb19e2545413f9333018d01a607786b71a120b0c037867b0cea4eec6b081fd0d0637dc12d949d00a200fc05191a901ba1f2c3e6812100d221dc44481cd0262065c04a848929a901a607786b700de19ec1618675277635840fe86831bee5274028803f014646a408084ab1af201a433b8679027615c41bf95812932373259dc0ef0d6e01bc33d82c30cea4eec6b0949d095635e4028803f014646a4080841d055201a44508871167634241bf83791b9a0fec6d24b3b9b7200fc5d241fd81de19ec161867527761adc6b0949d095635e4028803f014646a4080806f083a0aa46dc8069167637340fe88a110e20dfc6848ba5a17234b467841fd83ae01aca9c83cb03f92cee16183fb0d6e03bc161949d0956)))) (q (q (ReplayFast.packedGroup 6 0x53824fdc7472d11006e0a3801a93eb0414a7649f388c65612022c47b008927ae16c89ea93e30384a9849e58aae2f22219c75308652776086933c93af0434a2c4363821a0d8a1b4c10d06d10d9608683648fb304343ec47b58f6a1edc3dc87b30699275618983d12c891f7639e965081ab1f7406a461d8ea618724e9d2f922e5274601e9550939b305c03749cb881e4fca4e3d6270c9a5b3a00dc1030251001625895e510b202d4002800f0035271600c82a527760294b4a81912739270e0778cbc938312c43ba49bb86024db238ec71d0e4614122d7c7b30f7216ba4dbc05700a61554aec49b392e251ec4c749ad82be11ec69644ff83ae1ada27cc4ff09f10d9e0868366934f00e4bcd49a3a45236ca4cfc10d231926763a9927b0cee1754939949f05a6125ca5a46e78dce49c24c6c289020d25ce00c9158929f006457d48e38b0e55ca469c03719ad22660a880e7000e45fa3fdce6b1d021fec73d483590ce23e4064800f088d10c62058463086120c612a8357294250ba401c46b007a03bc0aa88488fff00dc06f88408fdf058c09b810d285e12042f5957d101257f4209834c8fd3058c24085ef0bce203c40488112b360d34a1785572bf91c2e07380ef1cf11ae600c87790fe6117435c896b0e1608a48dc92a9028216ca05cc28b01711dd607395608e1311ac23990d28e0700e401b8e328dcb1d5415d82b50e5a07b452b46bf8e860984179828e8d0b30d43a4827f074e1a1442989331322503a342cc350e9209fc1d38a4d281e0f14131832103f21d244c989911316357c45588bd229a44a414793b725d60d1c1d7846f048a054466c4643829a052c83b463180764eba2f4c10d06560da22b2c5c7193a16dc5e64561829a04ea1fac019012a481c12d8814819b006407e9157240e2052043c7732cfa0216a62967681071d4437695f081030064029924e80ef039406640458b3e04b4017845e80874b74b324041821a0fec1b0836504a6078c109403f8ea61d9c29b86e50f3100d601b80e72aa9006e01e84b108d64bea00cc019021a006c18e8d08803701dc84d8cab010200d41e4801a806b006c01a808100be01041e189a700320434ba787c3007e010c89883fb10621c7439682bc806b0204020838b003201dc0228745006a2b6c4ea826507c64c8c1e489b71b9a44c48fa83fb23fa2b1a00dc081008a4a2c4c5914d0106264449a80410716021401a801b0456475c3f086bf0ffd020e03b803523ae2752040c08126420112040d09b00ee28543f080351386285c020838b010a006c11580450e8a19b44c989911abe447c49a89752c82249cb5286bb0d0a200c2b08a0280830064020804324c9011684d80350102270c022801914124cdc4d18043284a1d4450982f30ec60434643869a8103006401a80830102010401f801b0086011404280870bd20fd499b920d07b244c4115836112c20bbc1f1838b073a590c55696a50ec6159455443f587ea26b431889b700be269a318c0190646010c022810d0d361aec84d80351bea1b8446943f587ea0f242f4884723ad17a600c810d006a010c02289cd284a1a6c99b871d0ea2267c8f083c9006a0c8c4eb8085010e5d9c4c5914d075a0f8434e91fd0e050fd600c8043008a1ceca128cba80ef49a400c401d8e6e136a00cc0770032007456a83f5142e56e401a801d13ae0fd450b8077131645341f1939887eb006400e8ad50e7e01dc01a89d70ec617a41fa8aa10c6226ec7d88a2d258a1444ae046318e7e00d44eb8763225a58e44c98ab9126e1e1c3c285110d76238c51645e9806a275c17782f31bbe26ea1fac01d006a275c03b8083010200fc0228085010e0fd45168525092e3ec426d89bb0eae0f2c130912d2c6a48321fac01d008200fc1e98e0f033a292c6e78a828503064c82b401d8c8a17a400e877500ee1cfc14083f1006a2de44ea89df14290a0603b8019006a010c0228085010e46fc1fa864305021ecc3ed87ef0fd229a45408703158e27542a7869b0cde0c7c11189731566253c8d545e98eea18c432285e88c7f1f0c47346318fee007403b8019010601040218045010a021c1d283f1268a47f43d987db0e061a6c6868ba507221cfc565945e8c5b1cfc4ef401d803a00645fd811d0eea01dc0418085010e0fc494a8631074a299454a85ed072216fc832401d80320f8431f8a65003a00d44e982c517f604743ba80770106006c04280870c6208ac1d28a950bda0e449d2900e803b0fc43ba801d0c5a20d200ec043008a4d143d987e9010e006404287ef0e061a6c00e863f08be267403b87750e1218e42508501104a14344c98991126e24d444c811d155a2b04b164899806a1e1c3c58763174a2752384c019006a1c244e58a7f13ca2a0497b8a7c8e1328dc00c88251322262c8e28709023a29945568ac129291c2603b80190e12466c5d28c2f14d22b1c18f96fe8e1300d4388876323d6271a34ec7e9106115963f29654845b1fa495b407793f6375400c89f3006a27044fd801b010a021c3f787e9045a27c44fa87032559006634e80770eaa00642b283c3006a0f4c384899f131a268c18f8e048e13021401a801b045649ec03b87550ea601144d78709140627145218a3d143a478452247098e124a1c1f080770eaa1d4c39d8045135e22648f087aa913328244908a008e1300d44eb8a17063e) (q (ReplayFast.packedGroup 6 0x456607a8404a2af125c3b88504a29707a413e9145804e0cc24d8c629136144ee02a8251012944c612d831aa25316d4b8c5117843251cc1d0881a83c7078c10b4b078a9e15245835113835e100a883c5310a56025287ccba31732186c5c850d3a20e43f285cc24902aa42d691a8396a1370a2c832c6830d5141760468093063540967ae8f6b20331e047ba4685970a2c3c3428bc69fb31fb47ec500f8c9a192c87c4fd9ae76204a77acbdf07c62d6a598c02b006209f2597c02f00620cc2596c093011e179a425c68308de212a595c31f16e92c2e1f18ae695f33f9482e833f1de91aa63548b3095df0e742004ae18652084a4c1c39d19011aa632286a913062cba354c6a9295a2be402f8b0a8d531fdc9668ae126322cac1118b2d0df61b0c8d69039223e4d041198fb7130a079cb168aef22fa0d8c57c83c30d5122ce3bc9144894f129425346558caa22cc4154181865e06041dd4fcd87221f844004fcb8e8214443c54fb18ec62572793c549091e10ac9d58beb1e4e252c32489030965134e26980c69e4f10ac96493aa9e3f0f740ce4eed81224cfa771cf430962390276dce3d09623c12739c25704ba0d9a38ec5330616034c38e879e8b8317042de91dc90eb1d0428888749caf1d2c96e92ce9ca70f6c89b4e3386424e6a70fc483082610fa305c60b022a04da707c25904aa0ad2702c363065208aa6fac10329d912b63a08937095a251a6f3c14d0ba649242b04de381d655826efd577096250826eac6750fa61f426e6c7592be137060b195789b17042c2be813a9a5b037cb67961c9a47094c1b14d0d8fd61b843e988149a130fb42004be397c62dcc4298afc866f19b41a083372d161a2267bc43d2a7e5c842d44cd7891e526c9624c4f8a665362593d13b2ad9029e05380c6962b09c405e817524cd2b262438542958b0bccb3f4abf8932106a4a0c75710461ce48d0827b128200ca553c037007600f401c8edf1c6a134476d4a8d93ce0f1c5034a7b8dda1e6252fce411cf6160473b4847908e4c248de48eb807a23ac8494a4181f20c6a4f7c62f2c4227bc3334a29822659c24f7c52b12e526c63e985d90fda204c40b86f30dea0e8c4d892f1149526c62ec95eb2c4202024cdc6150cc90a464888290927f0e746d8493d807600e41e396f091d700dc01e80391ce6065477f48478a925b221f5c037007a0fac4758a290e96211c67b8a7a908f290425088eb14521d2c1f58847157e1dac01b803b007a00e441689931322357c48088ab122222f434484b5097215b49a88aa70a1a1c643d78a5f052a0d1c31989b113de1404abd933691d7211c55f852711d629ec49e874d265e26c249eca41108e2afc3b5803d00de23ac53d893d04be0fac01b803b007220b44c98991131622ac488914d052a15b49a889b10f5e297c49f912f2d62249a475ca4107d61524b6489112db50fae4238abf0ed6266c01e806f07d629ec52088eb1362273c51491b5124e0f1c62789ee939f1524b648913120200dc01e874b274d23ae52083eb14f61524b6489111322445a1f5ca4111d60fac4d848eb908e2afc01e806f007624fc49383c713de362c55386ad0dda017c56243eb87920f2c49389ef2e6e0fac5644847908e28a452092c5132224444c98901108e28a458a8a7b006e00f401c856d096a151428888eb1519211e39f877b164e249c4238d091362273c1e38cd713dd273e01e806f0ef62c9c493884714f6208439f8d0913624e444e7889112a9342601b803b07923422593cb2713262a42593c9371156357c24b873f007a01bc01d8689154e1d5c13a89cf0ec62c9c4d8934d0e7e1e1c2868a411a1a4cbc53d4d0d8a925b249848a90964f00dc01d9338962b1cfc01b803d164d211e55f873f162a211c6864b158e7e00dc01e8b1514522c9e24784b912022c9a686cabf0e7e00dc01d91d7139e4e4c4d88d0984c60a544558993237933de247882b234612e258ac99b007600f41e383c913de26c458a8d8b154d335e4cd8b15154e1d1401e803b0d1224cc4c88a7b0c264c5c5488abe93e30b244f8410781d208e491b810685c354541a088a110e2006a00cc01905c132f600c93c29977006485c4cb9803232e2655c0192b890dee00c837a990f00646914c5d80323172253c019094d14ee00c853a98ff0064889469580321a523d1c0190f4518d600c86348edf00643b74c5780324e0a627c0191c3d305e00c9726979b0064a3e4bc980324e725d2c01929612de600c94ae96df006462745b1803216c25acc0192cf114d600c8534964700648d7453f803214fa58ac0192c1d2bee00c95d295b700649034ad580324c2a0c1c01903052b2e00c9156958f0064a924ac18032515255cc01922952ace00c92a8955b00649684aa980324a8a550c01925552a5600c92a4950700649214a8180324a1253fc019248d29f600c920294d300648dc449d80321272532c01923511bf600c86fc94af00648b84a4b803245a2019c0190065025600c8094948b00c4ac04a4385120a147294a3d88c6228a51bce6d050e3faa4bed62d28de25f2516c019090a47da50ec7ed1645285e314942a9387013c4e14a1581ce33da3d5c3c70f55163e01d858e85071c3414147e9ac361fa235cc6410d7109d6411827494270c1cb5e46a7892e1a9a504c77925bd28163a38b1494071d1c8fc4a01878a) (ReplayFast.packedGroup 6 0x4e2e30b9358a7134f6473e538381f20fd29bfce631d021e0473c53759dce3c443c08f04a6cf3c747c983791ef9032e0a48e7d01963aea9b2c10d06aa20529afc24523b94d6687d90570f02443a9aad47720b54d462428542a69b3a2c0658e44a68703d41fa46eb8dd602528b3d1671f0d4d0625084970c2d029605280c6803b1c9400e533f8c06185a99ed2bf032e4992997c04b1e7d4afe38f872f09ad2b865708364872b52fc0c0839495c32b841b041218f9a1f2c090520384da1bf2826cafb06c940ee69a8cfd06f234c2767c7091d9e521a7f0c093011e17aa7eac46508e64132155c15f250d0a6e155829a9fa33f547f08fd1048640ea8ecc165074938ae049941c8caf38ac39f86571055460e12d917ca19f094c8be50a1a3b24eca15ec71f0e620af2848c29d055a1ce27f3c71f0e620aea761c7232685303e36386c3181d324e7618c928563078410b429f85620a7a7eecfe721421a0c8484afd878e2bf2775c0391da3053c8ee4ecf88de11a48674ecb829e055477543e787ce3b2c767833b1da13bde6de91832a993b7676e8fdd1dee0cfc7f34edd9fba0cf419d8edca0bf2164ad44fdd9fba3bac1a0905ea3ff0f741ff50e9807200f401b8e389c9755fc9fb932e9c6b392c71a4ec1a1d2118c86c4c9399263b040a58ece9fbf1f3c9014fd59fc23f5272fc77b0cee1bec8ff4e4b81da397a71ace5f01e203a47254d97807200ec01b8e349aab01bc15a8cb31b12365c84d8d5497af11ec95f4b9b9fbe09041248ffe96a71aa45cd8bd716a644b2808c37506fe4042359c7250d65299604f925e82430484532526d8cf249b2909c0ef00960524ad1921283cf079c01953398a0e140c24f845e8e1303bc0e5888d111e21344e18708a64700f407793229e47012c7914e9b81da3a6a1dbc3d3076e0682916d22d1d354ad68cf94de9d87053c761522d81e24ad27f0c247047e09141af8fe0a09345fc916956c9d7b55fc01881df27f5032e04c917f0196222c1798ebc8fff026401b884d0ffe216417980b2a08b4114824846320994116237846920894cce06e85431cbd3f561af8fd4a65f19ec3e8435f846a0d7c8034fd5848209247ea532388d6521a95bc241067e4ada96fc17d00651ffe96f87fe9e47013c0268f229fbf3f7c121907e9ef30154126809487cf0f9c19e833f1ef14c762be93198b02416498bc4fb209d434e72987c326c5403e80790d2a62b03ac06f8eb4a61700e4a8152fd84924a12678c55f19e14bee07580ef1c9d38ae71581a496772cecaf452f78132589a952c0ef2549324e0a8814f028e3c5a369c0ef20a51b2e36986cb0d8a324a6bfce791afe3ad2979d51701660264757517d80a245f2978cf5d1cc627048254017802e031a970c05501294b7e915961ca5bb491c87f846921d5491e239846521e9453e74f93d91cc53e0e129825906c13a3e923886a903304341cf88189cbf3a3c07380ef1cbd3a3e72480eb1f0538b6534914e8f131e2474680df1c9138a67168e8f01d603947144e8f9c96037c7474e2d81ce03bc0708e2c9a5b05246964ec382aa052476152d180a203cc04a52a581c23ad274dd3cd27923a6a715c6c326c91e2e23f92a48f13039c0708e2a8e0f1e2c3838788a54b03ec95244df89be150a966c7210e661372964c5112b914ade0a89435072d4ad60718e8e88ef015c23b8094a0cb0a1c83252ad81c603a471452ab804e031a954d7431111497e92f80c8a54b005cad652a3829e040cab2422f809e08ba94fc0f724194a1e08b8142a50b11d4a87527d8592032a89ec0fb0a85200e436880295d71d4c5754cd98eb227b63e9913c8d1b27b4184868c885b053caa68cd910e20024477842ca4ef057c2f35271809600e44208cd190ee33442f3526988f6167c0af85eca4cf013c8ee4a638b02298a711cdfd1aa21934711524f88d6562a4d6c50d249e191c4d681b50a05499638f872f09b5493e7e386491f8149264209247a45655b2809c10d06a21f421f5c6a307d540261529694a00f402480382470472404a803d009200e08f481d5009847609241229008a487405411c903ca46f077c8c34fdb867a0d047ed523582aa4dfa6efc15f0a75237e12496f285b30b64439c24d04550ea6b6583a910e6237c1e64395a6b200ca1c2c395070a05344004013a47e159c00580131bbd2a6687d8e7d09624392002c46b000928de54c92b5146d3ec61328fb0a45304fc0b352198e8a5252906c47f0a8545162f09144a40f01449e880a3093a480e20d8032a24703e454e46958fa61a52614c26b0cea1d6439c4b53990a0f244c5914d23ae2d4c8ad8c9d185124a6288848f0f0e25a449497b7224532e60288cb8a3f3102c47288ed282211228fbc1e10421379e085847128ce171c6f351f5849200e40a8940a8abf054c0ab81591d9d104e30b855f0832065c20984daa3c31a3cae79548a39f015c23e9414a39703dc0288165129d46fe3279700a37323f442f51b58206537a8d7d3f104a23812634c08f18d146ae016802704f9452e8a58738970f1de45c351458bc62ab4a694b2f80524512585cb0b15fd105e20b8b2f08bd3e8660f8b47160a2df47d08c14a3532c8430d8b1ca347193c7b54b6986462da28d0cbcf0c362f523b7d64f0edd45f607a8094a2e73bcc77283791d8d45c67c9907b0c9e41d28b4c68f28e5))) (q (ReplayFast.packedGroup 6 0x3fca2c6c0ab0b3643f42cf80cb033217742b8890903364b749ba814f007238d4433858d0da6414c827864d009e072ca4388890d8a564a2c6d0ff21ea5074326843b039610242c688888da74b743694909a1fa12a40cd8867a5ba4dd40a7803926fe38d443386d320a619347ea4867a1fe43d432689088da7091c3c0926721d502ae0658193019606642ef85dd0ae202ac78e877b22ce29ac3698e491ea23b344b1887910fa389c43388f916961e2499984c509da3dfc4f98f8096975584254935101ee4f2c74646d39eaa393c07487031c9e3b5c7e48963028e091c43c887d24e208bc713846f1f7255845a58fb281571dec2ee80cb0da629ac2b88e4501ba039c07687890a86390472184ed098a042c72e80ab1cb5391606581990ef617743698a6b1c894c6e444888b10ee389c9f1813aa56b4d4407b94a08da749f407686d29c8b15c495a8e4124f2391295ad2b50ae249e40a481c9111221dc4b18ec8a56b032c78a940b275e12a4948d12f0c2d49f68b38571204a4e6c93cc14902164ad2913c64d29c947864b192272ac146c608594dea30346048bf514b85e62bfa850c7c92295414607081ca800b03ac00249c781de271a020c3f900811fbeb0d87ee8bfb053c2fe4cf1829e33c2595c3231655313e3b58c4e9b17055c6c5471d8eda1c72562c743158926ee1ee89baa037428494849e584ae478237ac2372be5152e3b5854a84171bd4105449f893e2792777c74720353a463b19356819b121406645a58c82169252dc74114b52dbe3a98b6e91a7039c46945fd81ce17f2631c76118c5305e3f98c16953339141438f568c0f3e4c93c8ed681c73f5ca3d91b12079032e065816501c6062c30381951d2258242f7848509022a62748c0e30196062c1aa85dd102200849ac83f712e603dca454a9989aa4e2a071c0cb02ca038cb0485ef090a4d62071c0cb01c601442ee881112e603dc9ac40e38196038c0c785b291d70714b318117006516ce1fb948a81c716cc3c490c91cfa3c347e2905701c63aea2d9c3f70195038e0a7927c81972a640ca85b301c6032c2b88fc51e1a3dcc9ac905127f20414b0481c902be2224baf8f4a8b6716cc0718a990ef60f0c2428a9b09da17bc0a290571f8a420487290f111d603b4122846324cd16ce0658b9d01c7177c2ee8a9901c616cc0798405036a4d6489d94848b67032ca4c80e381961fb42ee8a990ef644f4267864101c6014405184ed080a06d42d981210f8e2accaa081e52909038e3bd85dd1532190454d80fb0bbe032c1e181bf00a6167c04a82351dde23ac74880e29ddf3a74777888924563dcc9e58eba9d23013c0248eb081c73b547c78e911f0a3ebc7da815101c628f25cec641173a06fa97ccf051bf241d47fa80071b79414607680ef20a12a6670c92f90196181ca548fc51c6a4e2ca4a81632c121fb4244949d28aa526c98d8c970396222c7138e7d1ee62a64ab0549b82c658243f685911c36526a9b2c3db23194cbe027932ea5f352a4a4a816309aa4b3424092f90bde1fb49b2549b9016526a394c7290e66142aa54d495090a058c2f787ed07b610148c69671022a52a427681bb0b6552a6a4a80cb07b64634a50c641037d52768c68595021a0d3c70d87d0a93751141a78a28a9331904281859f037d525e3e986f510294c6e98d957b0b655256065819ea91706f42cd81c28197032c0d78404a9131eccb9c4b9d8c8204fc2cf8b9d0bdd2c9e73e8f0d1d762c9c7a540cb831e032aa42d0811e960de481a40cb880a06ac0654b27964e258a065c7891f8a032c82b42fb83920bec4448245245639acb0e8ea2a8fb410c7958375207951ee79593b51dcd3f468058f2b06f240f21afc35f1fa1492e92594778c82140a1d9c82307653bbe6de81c902aa3bbaa3ac46923b9519e4b193c190ee22246de40b7816e0bccb0e527d813249f286dd0e721b6412a792c37506e63c929a6d34d27820722a09ce9327b2393a7eacfd51bc133ce0758cf2a1fb43f4a099058a8bf1cdc0f58a68a7134e2475d4e9d81c203b474e5459a3522ca2940cb6707c62fc2609cc5b25023212607cc0f18252fa633c86770e5e1c9c5f4545582aa05247974e47850a0a247234331aab20cc40f482b69833094c60c5441829e3bba6e6c4a32b6d082e1058dcc83cf015caa7845903cd50d639e87430d51306657082188d7f07b435f4c139832304aa16c39d080d4d969b2880b27b70f6c5145365a6ca4f6cb38802f087d50ae23091dca84b12244c3542381ce02d2a10c64507e24e12a0ed0e709623a02956c24104763f3a3c4d2ad0f115056240931b2e425a743e9926ca81f123c02140cb81963d2aa05c14f02923b1a9fdc46f08d243529fcc14f02aa3bca578c48509a92b8e4938af12c662b8a9fbcafb06d14fce30a85e4a7c305942f353dd81c2039c7174bc986522f2457052af831e1002767c239255d3b0638494871d9e3b029edc7d30eae57c4089942f10294f360ca8402a1b71e0486d53c383ca08aa9e0c889111648ac71393cb0eea38ba9d9ce3522ce40949bf93af839246068c08774a753125caf4522da45a416a550c7b70f9a1f2c5504ccda90a3332956c0ed25594e963ad82baa73b05240aa8f30a7373d3c79587811e8548b680586a3209d3a6e74d922ca0d30dfc1bc9068a72f3ce479483731e614e4640a81130699) (q (ReplayFast.packedGroup 6 0x166e1e983dd07b6177489e83b300120f0c28781692d3e4ad226cd1e909b1143e5da8bef166e098c19086a5237913661e983dd07b617740048bb517de2b6459b82630e9a1eac1f084050a5225ca055c06f083a376c6a58df7198a56746884009815600243bd83fd1a7a48241ed8a1f175a4aec0cc8e1887eb39e46fc8fbd1e0a41d444c8ff4869301449a1424b892e0dc2004c0090a1e0f7405583fd07f20f6c12593d107661dec4f58641281259c40cf81a92909092e25483dd0ef602ac4f583fd07f2456402883d307b64a5432080db28124174634831b2ce2460c2f782530fda0fd4a4b824b192e3bd41a490bf1f52446492393f91bc1092e254819303362a9c0e0859f25ba092c97d80cb25ba4fe426c8de08a1f002405583f9249513862aa9752849740b4125823d21fd13669fc81c90c9a3c3c446908321e647d4888444b992e35021a4cef513422d4a125d0eb1f7a3b2c027870b23b907ae3f888328013092c00481eb03261dec05583f9031e058c1a483dd2c2a31a21a4c571089507ae12581eb01560ff41a4444b89e22c9a1a4c48501fa3de4a42424b801207ac3bd80ab090a506c0c784a903524e220f5c1930013002405583f92efd00261e983db0156057c0298485155a2a0c00483f9078646340af8053145a094c2d0859f29862b2c24280fd1ef21deca0d849705de067c2678a9b0d3250d4058859f0b36165494a948b281213cc90390a103d6097c125965f16161aa48668ae2849722ac4c98954801302ac1fc977f015612141fc83fd01fa057c7bc800901973e4c7d483731ef900263bd80ab090a506c25483fd07f229ac26281990b3e057c0298acb01fa3de4516823521d2032c9fc800927f6013c8ee80e71ce239ac1b98e588197167c0af848514d6131487493f91d0243d487380e7049502ae06580ab0692064c09885711a56353c93c8d12869302ac225925501961dec2428a6b00de00f4b0d87270e5e15c42cd920f033251242548d9b1c4a353c67c8ded01da33949fd814f0691112e06581930ef6032c055867713c21224958913b0cea1c9c26c87b10332066c6d68d831ad634ac67c92d309fd0b2694682c505923a621becf2b06b70dd482140ab8196064c05540b78e421ccc26d40ab8196066c0659291015602dcb04816509120df4a74835a86fb02ac1be80b78196066c0658193016d0bee07b9350816f138425486cb28261b2c287859f019606642cd80ab1022177c24480b685eb102c231844a816f1e2425480530da613149fc914f016e0bdc17a82fa816f43a402c81c923ba222c71387ff08c63abc05b8e748da74fe425480ff0da623b489d80950e06095c55393f900b21e2497c886788ca4772365c0ab0a1e06d436547ff9ed2558473b4703848a490a369d0531eba41649138e628d972044202450f8196064c2874657a44a46d205bc889111648ac71380b68b6719340e5435b8952324c2b885b31f0e393c074835a8b6716cc7958e631eba039c93c45b381da195c2d981c88caf03b47638f151c821b4cab045b3911221dc4b1813b2636042c718450f8156032c0cc819b0a1e163656f86168a1f204464985df0ae212a42c6850f1926122407b913b26ce3f4407691730392222444588771c4e258c78a95611c81163671a858d06b60724444888b10ee389c2d98ec7263638f22d9c9631e2a378c720458d9c6a3d0c7de92791ed5138694880ca86b73b5c7278f5523c23c72071cfb707be0daa055c0ab06b61dec3208485019629aca748b9f0a86131487485ef02be05940a2808f274214341e185b50ae2064c5ce84ed01b613849fd94892d9a1b2c32b83db07ba08c410c8f232f36038a287c789229e4d34a0944e1a0b63d3c7e48f1101da519a1adc4e10156032c0cd835b00a616542d0859b02be0664934973d0bde024c9ba9167029e064c812810526fe026c71a86170be25d4c9d990db02e2129c2588885074a43fc83a91f521d51386065819b09c202ac93480cb0b36066487e84a90ae2219c8b344e18196066c1adc0cb032638d493e40c992c620d443e40ab8bbe177406580ab0b3e03241d981990ef6459c53584a9098a0d6c7d58e4f1f923ee47d98e9323f2417a1add167197208d47d587031c9e3b5c7e48f871f723ecc07491f9049621640a88f93017609546514349809e212403a88e911fa0d6a125c04f147903263bd85dd0196163453580ab0b3e06642b8824b26a2037407b834901910ece2878616819313841d98e63209e412c0648e9e89c33a0487a90e701923afa1d9d0e927f6091c1d985b3029e38f47808e83019327cc04c84e1019116ce02c884d22ba210443288f3019227cc75743b380b23c0c73b8eb3029e1ffa1a4c59f0b361ca42ca87ed2e421f4c6ea8815069216cc1d9941491db39dc9ec8eb284971dec2ee80cb0b1a29ac0cc84c521d212a4055859f0bbe092c7738e63209e412c822814f01ce013c8a78cb9046a228a125c199098a43a42cf85df04963a0478890f521ce053c02784632f3608d417a82f71972329c75f46d39c4e222c6e9424b899613144f681990952064c125435b88165044225424ba1d2167c125814f27f23b2467d8e3d1e023c0c50e877508160d6c42c8ee111da2522125c2470b3e4fec07685df24ce00269fd8f691cee43543ba88d310b20134004805911da40ac65c89490496) (ReplayFast.packedGroup 6 0x924120903322163ff48bc916526263eda104c643173a03140d381350eb60314a0185230a522a0c04a820908a92e760bc816909ca30346168af1981231c254fd07702aa0e5c11d8241205e4fc47fb4a6586663f0c8808157039a350444687f7073a23344dd907d072e08ec120903327e23ff24a9c57908ce174a321c17907621394856910d0ac32f7c1e390f8876313941d881a1299a5ee42b081bb153e3bd44118e528ac30ec40d094cd0ac213940de83e90c86254c7968aec92a742947cd815712a5190e1d881a1299a06f41f497b9034615842728643080e03e44a98aed026a350440d8c5d2261254e7cd8ea701c229921d8c1ad036215840bb81b315e213940ba81730312100420180f916b212a44a98d41076225cc5768461214a3e6ca68909c92a73c8c6a0456189ca4e4c4a981a10346454ca668ef51a822a7c2b0839d285a0a94a329362953f13c40dd84fb21763d948608f37216e16046f3456189ca4e4c4a981a1299a06f42b083fb0c863a722b0c63b09ca4e4c4a981a1299a18648a981a3018a35045e480c10ac23a6c54f8b9d239e4d64628976518d92e760d094cd09ca190c5b68a659ec23a9c5328f9a953f3d145ce8fbb1f7e3c6c7188de68ac32a6c274856092a705dc0d981ad03623bd48608fa51e6e3aac0ab81cd01c2497c444800b013221dc737953b0312031485b89531df6159c54f4af19cfa3d2c7e28ebb27ba2bc27a2cb9d1ea5394e47381810f861f3c1a6840097931dac724965696db2f7c1e38ba287630e7472983b117912bde357808712f52bb657683cb15ed2bb65b683c915d93cb61ce8d40978332745e083c9161115fe190857e9e2f437488286831ff13c4e1528c189e1f03840818ecd867a407275bc14d1d6d3b2e00091dc8ac32e742b04eb782b23c5a758c15502923cb2578c09915e12066070833d22dd13962728819299a068274ecebb1ee62d2c7e24b9d9e8a2e72742d1031e96160487845619ea63efc78d8e311f6a3ebc08589f30a121582272c4e5180d386e7b891011e923f5487744ef807a4772272c81909ca06f42788c9089cb32441f683e91032068c0d084e909ca03ec27793b10992031429385231c360fec18d8c6904a63c3c4eb8ecb1fbe0d8a70dc5230346031407d81a1080e45ec1cc8ecc973b3a740e48889245621dc742925f2796002c7b68f672a763c4a277c4ef09d206ec40c81a3173a386c7448f6928353a263ca831315c52e7640c81a309d206ec5ce8f6922792e7640c81a1080e05840d180fb129e13bc9968b9d1f893a167448eb71d0a3ac47eac10b2a753f46296853322f53eae0ae92869c1f31a494348199c1e301a1d8d13707621f0c40c4e0f992206c40d684e9220643c42338e0e819316040644f85a98a47dcb0c4f81829207227bfc2730ef20ba27b4c4611c1d3d160ab81491e893d46af0938e9c1f3f148818ebb1e9643c40ab80e10392160441a888e842b0c4c3aa89610576383c13682149e4714a42918972954f2a9c08e4c298ef230a2387c08d0e1d3c669e881bc9e1f2a0c766d23d21593b2e194813506c6094c04a4ec981c2497a746c2f3169139de02f8c669cc3056497e4e5d82963c6272dd05d28353936206827d03d20d8a100c20106c52dae1e483cb16d5166e3a6859a9c9314b42998973103639163cb84069c87430485d864f1f4938c678d8fb50b023efa367c6cf184a16fc2db8c408c8751543218f1a9bf35bac1b14df7a14a3e6c327909c9bd71ee43e088129a23317440949098d5e2422662c53d0a6e0252654c1e1194f094c9bc484b8486212a627c26d0065301e7e291030c9644325ced3d122063dcc75d8b5382ae2d2e0708a6495e3052492f4ae381f6029a553cc07187d2a2e3aa91ba947b017c61f4a3b8e461cac3cf4a25a3a6287a50ecb4707c62ef23b2cb670eca32824dbc3e9038122de393871f278a1e6217fc155116e0bfa4d0c74d04c615fa4a9cefb1f4a556c79b49098a964f4441948ed9d0e0b1c794488588ca11ac86848338ed6142a3ffc7ff1f0a03a472647ff81da039c73047f182c65cf23d8c489090a1e823c4c48115e11cce037846f08c637aa381ca3b151610ac51246038c0626da185d29504420c2a369c05100ae140a1d9d0f1289e40d2185c3d3252a0eca182c30506160252195c329065609f462b43b38da60ecc2ef85dd07fa0fe418c8a7d1ef2014c5dd819329091b4e32083b307f2177c2ee80090786598c5568a8317de2d9459b889123791b2e25e879e8d4b1d4cba24699989e1c8c8b0469588ae152a1d9d2950765166e3a286a88a1f2ec44a98b4087670f4c1ee83db0b6a0ecc28787a1188a1aec40891e9080a0f841e186850d32166c5828d150d51166e3a6826319521eac3d78b7d25962eaa287c3d307ba0f6c2ee800907862ed45f78ad9166e143c190816919520f84a45840501a225ca26cc71713210ece26c859b0bbe1fb42ee83b30d291a665de8b7515fe24845f243b3876644ca34ac5d50a1a0f4c1ee83db07861a54299876b2ad61a1434c8b0516421aa43a5848f2e2e4a2a34cc3dd07b60f4c3428617078646f44c9898b12024534352874d04c61eac1f083dd0d32005c1d084048d4b2df45cc8bab0856572234cc2630e9a0f0c19087ab075e0f840b48405033e203c9ed469594362ef45ba8bc715fe24843b5869517c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c5058d6924ea4bb251fcde500dd144e3df87b7102e144c51f818d0cd128fe6ab85130c8e0e743df87b7102653f40b08df10cee19ec8c681370262053408094cf21de361c68f81d3196622241fd8877037a460c51f8cff1a0208dc1bf8d5a9a0335dca9d8d7a99ff33fc11b8d009b0f01bc01e8849290e389c69f8d172b1e32b26abc513032e19a2698c62b2999347e69782371a61346e6b582371b0532ce037803d03a6521c4458d531c4e32cc6c689c11a3533ae69c81571b75144e32385131a3d004e6f887f700de36ec6dc8cb7002633aa6a1d23f19e9144e33481910fee191c03785131c11342e0378dbb19d653bc68e4ce79d361fdc037803d2316521c4918d4319c248ea3bbc06f1aa636443bb8ce699fb33f4a3f823f1aad0536685814c99ab361ca538d428093013c0248cd49be301bc235846d1be13a6ea8995189ba31fdc0378e011be633d40098cc0999b01bc01e8e9b199a53e4a8994869a3f01bc704846d0fee01bc7048dfb19f2004c6644ce180de10746704ced8fee01bc6e88ced29de347a879cd2f1a7232b484d8d4a9b0f05640ab8d3499fb51fc6c3414d9a86053467e50ef809a012c6804d619af208dc6b04d53847e08e46a950e78bca082286fcb7125a61aa286bc7270e3e435c3cd50dd80fe01f469b50d9815e32ea86bd56f0f3d43563b692e4a1a339c47f682872085433651d96bea17742fc32790c4a16f0c5c6625077a72e0dd483b470f8296055478e47058df61c3c3828a4b090e455a365c7530d961ce2834c10d0f8650f2115c3190e5a1c9453e86ef0f3211fcbb741e58e4a07941154f6f8f4209743b491fd214a3ada5cecb9d1edd315e014801f004e09c462b5027a04e41a479c50a58122024c1d24eb78f4250a43cf4de588c611b46f24eb1806210ea72eceb71d6239747c6509fa5be0e5284ecf7117a908be11e822ea00b09041249004a12f00e401e8f00a0fb4214788833f200941de1bf9014a0bf0bac525881aa08b287c95d8bac967b4f745e28e4e94c3298459e5033a2962d0a666cccd1a6540be5cf8642a023176440e46e786162072115c6e704553ff639292569ff31dac641879e9fbf198c6038d408dcf1b9c1194f9d86f24202797c46708da4352792d0111e4a3cba7cccf9902aa51027cccf8f02a23b525c5c16117153e5e7cc8f971f390ace9a391d885430a8415987389a9b00cc5598d4c8f671ecc3dc85ac9f87425c2d44fbf80de33d469494ef1c0116762ce926e99e333c47df90f708de435a7d6c47108d63eb2769c7c70b5133c62388fc28abf33c42af8ed29d6f055c75b4fdb84fa54f2769cf8d02a205547694fc388d611cc86f4fbf88da11d486c4ee988e2146c90a8fba9db3177c2ee80948dd71b844f646e98dd21baa5aecfdb1db20cec7744ae58c9e379a530cb5d14c22b927ddc4710ba53e5e32586491f2d15ce2b996fa9f6b07e43a482949f3b427c3278f9c8e0f0bbc38341dd925e077236cc6830db13ebe2a7861b151d3eae2df8fcc9d1b3a345874a7b8ea229ea21cc7d30de610e27a9cf5317a920ce02880571065061e31d81869f4b2d441118c769f374e8c15596149b6f1f9c6db4f73abae206a0c3c18716f13dc602f8c7c88a71dc422986e92dd93db60e2928703852fce02f8bf29ed30f64541942c9ecf0574a1e4f65a45e174a7b0cc2100be2fd263cc20f18f13d4e8eb8b509e93230c4bd854a9e8b1dc4b3d4f3f8f86205a429c74903f22f6c8f486bb05de49844294ba987d20c4c1e88402974b1bb40418ba91035071e0c381c717493cee8548f350afa42ba799c76d061255aa796c97f10864a2c413874d0d513aae3f587d328d93a9e0de84f10381135e39184d69d3b0fa41ea4e898fce2622732c8090809394e0a7884a9ca317f47364e3783863eac0e2472b8ed61b4c3918bb30f451c8e391872b0f3138c608683651c371f0c40a4c6d8f0243d2628c7b90f8220525eecbdd2d7d2f267a390c506ea41ea5e2d3dd01be3a4a5e0c06f083a49925dfcfe720260ad25d4c25504212e9e71b8e651ca12e0e5e285bf177d190e3218b82973b468c7aa4643a01e190a5c1d00f1f812bc6074824515e11bbe37886ef012907860f0920496f7026c04f8e2e96db2ea45cb8b8313662dea578c28922da263255ac5270ed655a455a4ac9a15a2e9c82b4a9f81fa1e5c56446439f8e19247de412982a604a2304d009054a00a4b0245618f1e3a22272c8210942480c54543b181f2424405342099c3208241d884e5034253344db44e582ee082222ac26f17a50826272820908aa06842b090a51f363d840e6888910ee362ca668f328ac308240d181a109ca0ec422a85610c122f7c61683c9193a51641ce80c5181a2bc43218fbf299a3c6c2be8c548c8730349c98c2d06da0ccc0e68889111a21dc466922f153e055c6c58953299a3cfcabd93371e7610ac60946098412190a2b0c6090ac12996591836488ab0ec422a90aa8c870ec4304445588aa08240d083b109ca2bb41998bc10fee0e747e1910120fa055c0e68889111a21dc466839704760924a669033221645e470d44558762190c22a90aa8c8713941d88a6488ab13945b6420982f205a4272820908aa2f7ca2c8263079246f44c5914d223911561d890af09ca0824321833307622f043fb839d1f86440483e81cd02ae223446683970476) (ReplayFast.packedGroup 6 0x2882172cdc300de19d470e8cc32136359a110c06f1ab21a0c6e241838306092411e8d70830736ac11d8d80803301bc6dc8cb713823472009c2210f7e1edc25588151ad2006400980512035006611087bf0f6e12ac40a8013091234f41728183003238620c1c7cd06ca0d8c0b18314803308843df87b7095620546b48d3d0e3e004c037841d0e5e060ca5b84db0032512c0af80bf032204820c1c22127aa282c3df87b7095620546b480130cee19ec33c8a890bbe058c30b8be703062412544c2210f7e1edc25588150026122453e8d3c941708843df87b70956205400984891a7a178c53e44ab895638624f0c65f252112ae255801305ca204448dd4fd032e0af615e860289570e7438f801304420964408816500de00f420e872f27aa12ac48d94b7257e14ec2428d75196a1ccc040925113c2353a48dc4ab04420b945ac84ab04424f54172801304b220440b287f7057a03e429d8cb50e662a242428d75010249446a781311416506c3bd891a9417191c5054a8980260b94255901b00a232f40d044ab84424f5412c801310220594172806f007a1074397871f095652dc29d8cb50e662a245a68485099a35d40408a3324a2278609889e123b92d36009822104b20594037841d0e5e1c7ca5b853b10221c9c3cc8b8706352a2611084ab27aa0b9406282bc8c0701bc33a8dc91c4a332484d8d6a895712ac009822104b20594544848501fa197c9f080170c052a26255822105ca1c7c00988110e4e1e646ba83fb16062d343018c3d15112d3611083fb002605943df87b70bb2178432c83491c6d2c0e393873127a20bb489144ab8442004c4088727122e12ac563c4850cbe506a255c7bf04420b949ea82bd03221f343db87cb0956185c31d860c9543372467c83411ad5290e6a787c519f10886172840307e208823c0c7cd0cea0d8c67e8d55231a0bf4521878101550d4e037803d06a5180e30b82e51512180c0ce4285850a0a246574a898cf619e430b8183033928d66598702941704c4037803d290e27860a7814919bd246e037803d1aca33d47298e14900753f438142e585ca38623e2c06f007a01a40a7948685cb0664172430b8bb20c2a3bbc06f083a1efc3e587c50cea19ec3db931f1c950d4e3bb91dc85cb0d4c3df87b7102a004c172865f0616246c0cd8193090a197c037841d0e5e1f2c40184f12ea6230c30b491b8cbe19d433b8b2d20450b9617287bf0f6e0d4c40a4777829e055467442e586a6004c3bb819305c91dde39386750e3e19dc4ff82570f3e408a172c35300260b9433b86790eee0c2c5f3890580920a5a401c7bf0f8a179c61e815f15410a5e0378d4f1bf635ac67c8d2b1b5a090440182968eef0b9400984890f7e1edc2f186590692066c0378d4f1bf6388466d8cc908d612c448242e586a6004c24487270e3e1e7c67e89e105ca13be18585e685cb0d4c17280130cee19e42ec8be729c6066c277435383260d4a381c7310e3e0ae4037841d0cea437a1a9c01306a6197c242830b27c10d4e009881106a619dc33c84ab06162f9c65a819b1aea4944277c06f007a353c6fd8cf91a5633240a7924e8957004c2ec865917d1004e0099456817313bc0374049809212aca7140138026058451a80b886ab34bc54495350d5102e605c8e18820f043c3df87cb00a6533454a84ed1f8502e600980b9032e53f40cc87bf0cea19dc3db8813141635a412e92ed1aea1a746cd83551b06354c7e8804d00de00f40298057029a28fc8ee8d17195a391c0834513873a2bb21aac06f007a36ec68e8ceb196e35646c48d7308da0a1c02681068173004ca7e81610a2601bc20e86750cee19ec33c835503160444b508333299e1ddc95f94d703121c0c01980971be635946608dbf1afa12c405c4777802606341aac0130eee246ca6b81a306aa46340a6806f1a8e37cc6948cc109625392519c2bd00de19d4879491b80de1074397871f0eee136c00994fd0a2637a448d82bd146634fc6978cad1a7212c41458b0294671ddc00994fd12360af439887cd077e37a46f8851300de00f4034839d1aea2bb46b98ceb1ab2013411b94869237066400947778026065c70c435380de10743df87cb0f8a19d43db825506a6392a009ce190026353a17ec06f0cea32dc6ac90651b89004e33a87bf0f6e204c0098d6900d20bf40c88e9b00de00f4398871f0cf6064c15d8b4d1b3635d46c18d53158e0134a6e87d5147e477217ece1900260bf40ce87771ad24a823bbc4cd01f61cc41ce8a3307420e8c38f82b71416005a17ec39d146635d40098e9b0a261efc33a86770f6e066c1fb83fd1026282c976877b23d2360c0268d9b1aa61a74037803d0f7e1f2c3e687b70c2e18346b18a3f28320bf234ec0691a6603a465640138a2601bc20e8df100264afca6b869d1ba201bc33a87030fee246c0808d431c011a7600987f71f7d004e289869d0026352499f81911781004e1ce806f083a1cbc33a871f0326064426d80132a3a1c0c6558aec8d3b144c3fb87270e621f343bb839d07fa0fec1df8de90d3a33b46858ef506022bb2659c06f083a1c7c33d825526f11dde52e94c11be21fdc3df87b7102637a412e89e125624d8c6ba8a4b146632d43bb8ce694bb01a469f80f11a6528d61ce96a0944301bc33a8a21146a10ac52e45138f7e1edc40b85130f7e19d438f86770f6e)) (q (ReplayFast.packedGroup 6 0x2bc1068049032e06640c68d69057a4f544eb81068093083400c80af052e35a433d86770802256c0c184e90e6601240dc8130852f083400c89ff033608863358d4f1b5a35ac67c88991991083600c80af1ad20ff448d8019015e0ff40a68d6909d21ccc0248a1f1ad219d433d93bb06ce0e3c928835f1a9d02be106837b00320014037841d044202bc14b8197031a4cf41a993d52aba04d44eb8a830c2e2a54009806f083a18cc27d85e509150d4e0028019041a0dec1108297032e02bc15e4297815e27fc5aa8296826304c41a9903a815f004c39387cd0cea19dcab886fb2abe37a43bd9657071e11f4255955d0092065c1b18aed015d12ae00987cd13fe0d946718b808443083400c80050442246c393871f0f3219d433d83672776287a1b3ce25002601bc20e87cd0cea19dc5b8836915423772110c0130f7e19d433b95710df637a41fd92211a8102be69c8069015d08360c980192412066400280130e4e1f3438f820d06ce08845b6429780261c9c38f8b6c8443004cab88de9193a28e414b420d87fa00620a6c0fd090a2b6a05cc48929d1006600c8005002601bc20e87310e3e19ec1068197057602e4a74809309124de438140b9841a02e4203410789e22a5205cc005003208340cb83c104421a7433a94fd056e355469284e9196a28fc0c681970172041c0a6422189561c7c393879d0e620aec33a94fd1aaa0884142871f0e4e1e746f4925516490d56ab78e44856f1cc438f82b700de107433a8354841b066400c41218f9a19d433d8a61042d00663bb84070a421ddc00c8005002608346598fe7017a06446238120841b1c7c39882b70c061c7c393879b0806083492a848514d508361f88013023a1f341b486750cee327c550820d1c491dde29080050032066c0098703268e1dda290c0050026006424493471a6d0d7e74d806f007a01a48ee40198e4e1c7c1af80190783004c33b86750df6435c393871f1c8a1e7a00cc7270e3e00641afc79b1209006600987270cea1c7c33b86fb0f3e13a40cd869d002619dc33a86fb1d361c9c38f879f1c1a095c11a83c10ef601bc01e8a3f29c6366c9699194800b00143c0801906be35a432f86470e5e1cc433b867b032e06342908cd50802256c0c18d4f0f8a1f5427690d929b91f1651f8049151114866b485208f03066400cc00506be35a438f900d00310d7e009835f0f02435c203819906bd1e0600986750cee1bec0cb81991006101a1afc0050e3e49d400c40ab8336101a00cc65f1209001600c8bc10e4e0014009806f0cea1c7c33b80ab2ae21e647128dfb1992273425889f681570064393800500261cc433a871f0cee509c37d80ab057628d420340ab802619dc33a86fb0cf60f6c1ee82170e0500660cb80050e3e066c39380130f9a19d433d8019277655c41b48799208a0014393871f0336006433a867b27761f341b480132ae21e646e480f900de10744df864704b20fec0b2853b0092185405586271aea2c0a055cd6b0e4e1c7c3cc801312be33e41a087c5175a352a00cc0050e3e066c39386590c8e004c037841d0cea19dc33d94270df6376c2038615032200649e894cf18be53e45214019817a048490794fe800b18546f88647002601bc33a8677141600140cc818d00320d7c29080ab1a7e32b45198d171a9612c4aae809b181e09fc90540ab86be01a40554521a9fa0af21afc0132abe11f402486770cea1c9c37d96572aba0e3c3bd86671be2191c6988131029a361c68f806900de10746c3852103a6357444582371c4e32c468c89c11af102be6f8806f083a36d46758520815733546f886470cce02bc682818321de361a00cc00503320dec0c68a0b0c2a191c0098675169a2fa400c8cad1a72345c72f8d3315e234d200cccd50e621c7c15d8a5d1be2074c4458e27003202ac4f190071b0e01346588d6f131a3462055ccd50e3e1c9c3ce8731057629746f8801300de107433a867b0f6e463410b835f01562abc6c38bad0f020f1c4d24be9969a19d4a7e8d551a4a1c7c393879d14ba191c33392551a622abe6f880130cea05340558d87139a2aba002ca0b000a287e65e819c920b004c037841d2966241450f4b4d80261c9c33a871f0cee1e7c37d40059416191c00987270e3e2d3490483db07fa2db474d8df1002601bc33a8677278a1bec23e877b071e01245f48d3f195a338468f800497d301bc20e80690a42357491a8da096db1e648224b4d941619d433d83db07ba085c00987270cea1c7c33b879f0df61c0a482c0130cea19dc617890494171854308819b032e06445054a6199660d92505c6750cee19ec333861914164eec5a693d114c210044ad94f9052d298632393d10cea19ec9dd8e9b1be235d4a7c806f007a353c68d8a60969b1f3433a867b27760da407c80130e4e19dc05e9657061a048437d8b4d19c6536c5d68b6c969b004c8528080951301bc01e8a6180d2521a505c6670806282c9e887cd002619dc33a87270e3e1e7c37d84ab19660da492a811d1be2191c33d962f2cda29844af8ccc941702f40dc812084432f04009806f083a19d433b8db5044237144fbcc0f182114864fb8d1f03a6223c48585211ac127de037803d00ea521c48685211a7d241600986750cee30c2057c72f0e6232ec0db80ae8957004c39386750e3e19dc3cf86fb24aa536c08e431593ee) (q (ReplayFast.packedGroup 6 0x2d923d1c3232dce516c1e38b371ed22ed2067c5e1228a033c4b94417882e1b8c399865f0bc2178c3d147cd82d24cea3e5c80b0f311eb63b59338882f1ccc32c85e30bc2176432f8a7d0f46202c4088807080e28ec2ea8db107a6105c9df43ef8f5a0fbc1848f6e8f6b29a49c68032856f0adc5de47338e6603623bbcb6b15ea0f1c57440d9839e0362397c26513691a5e3378696857b080c1b140d9857a03643088c7a857b03643a0873f0c222f546138f71057a2d444ef872f17324e048e0472f8646277c5cc839d26de206c1618c76864b1f4c370875916ad0aa60bb89b707a60fa48a98e9d2e290406a66836481b3185406c82bd0e822a9c3a08bef183e2d94247874b07c6277c1328bb526de0f6c64f942d05de22c206cc61501b20af415487410c5e199ca2e850d0e7e0404192872f00be277c5db472f8ec6143439f83db06aa101c17795c125890c963938b668203273c24785490e7e2d0c5f8872f14321d8c3f08c09258a05a44c9898b120224dc19296d909661e1c3c180b10136107420f82ef20661aec44383dd06b23c7c08087b5080d0aa63a0873f0c5e27bc333881b0eee1f2c154845b943a2d1cb198b7c85531f2c35d85490e7e116c59587cd0d76277c1548bab0dc22ec23e6cb5f168226c437083c7169e2d84bae91208f972ef435d854908b61f1635d8b4316562f941548c1c81b3185406c82bd87da18bcb1093a32c2a199c0c9852b1a1258bc181808081b31d043e28bf50c5e199c2868bc70e7e2d2462087bf07c6099415e83db01b20d545488771080e264c1778e908f8b1d0431786670eee1cfc5e387bf9692277c5c24741904605dc1e988e707d2454c8f3840108061f0c3e7832f22460d340ce40d98f860f6c1aa94651b621d041b240bd817a03646e647b7a742306a3ced74b16c11e063f0939488b7123c215845a8eef0f6c1ce90d3285a206c09a8aca8e8304d412991068e733dcc20347338a5e485a361c6bb0d864dca398d1ef1cc51cbe5538bf10e5e2f92167c2cf02391cbe247842b0d8e116e4d98d9f0c32116a393cb4900be2d0a38fc31328750af663182bc8e070fec1fe83b8800b001462b46cb800a1b2a37dc00520d11676002859c8dcf00147ed42a1800a0a8236cc0051ecd0ec600283b089cb001427246d7800a404a2b0c0050ac11b3e00290908d3b0014571467b800a2a2a195c005065519e600290a08537001414d4677800a4e4233ac00528790a7e002829e814f0014053466b800a28a2306c0051281130600284c089f3001427c4275800a09d2271c00509c5180e00287d68b3300144d4457f800a4792290c0052c7d130e00295ca85bb001416e411f800a047a255c0052a7912960029540869b00141a6448b800a566a22ac0052969104e002944687a3001426143c1800a5112089c00502250e3e0028598870b001439c437b800a1f421b3c74d0e962c121afc399073614fa1aac3990736441a1a9c7250e5a1e6218ac02b0062129437e42fd879e2772172d4bf213d0b3e51e8bc2857b326c49342b98f763cfa15bcbe51a2a2f1a14bd0110dcd0a1612186d884430f1c2bf421797ba140a106cab50f41079e32386ce83cb0b4c0f241e181622f1206fc0df2565006604980188027177400941d38cbe46620c1c3d108a904c614c81e0824300f445141158fc20e12083c7411251038e08a8412815f055c4d1409791d6070a046c03b109501be0a789a680d3091436b40498f86079a00cc08d1f11004e3d98fd8800b38640028019002601ec03f85ef000a475400990dd00ae015402986771c12344c69d8a631bd90066002805700a6004c3df87cb0c2a00645698be10629006630a8013000a437402b805300fe19d432c865b116e475400c8a21175e2aac4e68ab68033475400990dd00ae014c33a867714ce2ac456182cf175d001600c804900d200140098097233235a400980af00de09647e840af8026038c51240978092065c098406fa9b6038c0d2406980d2012400c8005002601bc01e841d0f7e1f2c39887cd0cea1c7c33d86790f6e1a740cc818d057618340989199024202bca7e9379042e3edc1ff8cd5046a0ccc099861700662a54254809709da1ccca718849036a041c4268e27111a02d481d81d30c9632fa057c7310e3e0aec0098675056e355417282fd050a1aa405781a506da2c22098c7cd0f6e1f2c00c87bf0092063430680051782185a090c04903320f02083c06f007a38746d492851c0502be037952b0c962e52034c197009302bc083801900920484098812100de00f46a78cf91c4a3324034814f08de0af49ea955d066609fc9f78bed1aea360a098c9ff0579041e0249209020e02bc110412180261c9c3978d69199e557a083c3fd0091038e7108d4f0c963822057c7cd0f6e1f2c00c87bf032218340028d0f000a0064024819b01c619d433d93bb015e1c9c38f879881c719d433d93bb015e19d433d93bb06cd02be3e68369002655c46b48d4915422e02024c019000a1c9c38f8049015e038c3cd836702423f9c07d84cd26a22412071c0130cea19dc1aa86fa815f02bc0cd869d00de00f433a8d4f1c4a33e4381846f19ca038c6c1804d1da102be00280190092004c3e6956f1c1a39cc12b819b0e621c7c15c87270f7e20bc95d92d315e50126393871f0f3e004c5128e211bf619346a740198032) (ReplayFast.packedGroup 6 0x22c049808f14ae402c1bf904293c706c482c48a59cc6543451b819920ad0896073900b009a416c04c82cd2a8e2194452822506fe1a7c9168f2b008a41540ab976a93a727cc82749a58fda205c88c82ea93470cf4820483b93a6414a3a7c5a10e6316541a6458981c256822c1c4872275057682b815d1f0d0eae07380e11cc64f4474f415d8c2a160c79586471b3a16240d481b51eba410c3988ee70072053c08289a30786066c73180e70136539ca7294c9039654cc3a78333111222040b783ab064210141c5815d250607d40f8883b009e0134827900b2af650cc58c85d91cca203c33a483b8396222ca43883b08c21094204843b2095268e2c18f2b0b1223460da84028e63160c7958589036a195e0cc84028b13160c79580531d3e16247ae86570e62414c32f87328e63065c73185831e5646340cc809f0e62196482c89c702aa037c4f1903c8e63143473185831e56014c323905501b2055c8df87a129ca269451b46579d3e16247ae80e10c8e3b9c0a795a08b13160c795819313dd160e82b858320a6197c82a865b20b215f47c386470cae06340cb87311eb9160e2c19057032e398c2c18f8701de052482b86470396222444588771c4e2344abb80b5209612a4abd904f1346416447185889347415c0c686591eba3f5482a48d1a0ae026c2c4c18d1eb9160e7c380ef20ae05243238d991dce040c2c18e63039654cc444888b245621dc43694df0036151c3f3831f112e243cab68e9f00a21ccc2da856908d623422c1cee702063e1c07790570c8e36644d190550cb241644ff962b29922224ab988e32a6648ac2c18589209e0c7c23d8897121e15a49098235071a40f40b292d113ed27fe4ff905693473e1c28690570c8e16d433389a313ff06447ae49a381de58ac4449573245616044d1904e93ef4f2c74f49a389f6268c74f4657839a195c77349ef8356100a4f1c357146d274e276904e939b36f44dfccd1111126d64828fd6936303bc070905319723a7a290d5ff0a4126a601895e6934f059432c88112c11269625484b127a6412a37ac465262d1bc6274904e8a4316541bd4411899211fc20884c908fe110c6ce80fb099211fc4d2867b04da0a7c7eb82a120821484996827f0cfa2c7c378948320161bd444d922b134e445496880531d3e3cac1708ee703123e1c7ae80e12795269e6ce80fb099211fc4d28d9d053e3f5c1509041265a09fc4d38ee705c23cac0ae8e44934f3674150932d02c239124d2c0a70ea2581a4d1d3c9279526360ca840692bf4c546bf931525e5256e3279078928319343259070926308ec11e9084925305dca1b48f59cfe393c3258e7a910b0cbc0bd92e88c3b1dc48db838523664f0a2c9c6590e6516463cb86688ab325c4495891117d60d0493545558c521764bca43498c1e0d245ed86f91856030c53f434997b61bb430a861c81e316542c985570ab215542c887c70bba1fb42ef83490bb215c42808737092e274c30b90fb20ae43c48728f4b265e221407889f3007a23d447e8e27125208d403a814702963c34840839f2ce124a62ef830b0bba4b4456495171cf9246e03681ca920b45940ef918f2dd923aea2d86a891af3a641bc8e8691831ccc33147d7849a1f5a45bc1a511630db441a48a38e66198244cc74d237a48c4147488780a64a62425c74b06420f1c38b8a0e906b508461648078ef61d02253c555094e4692401cf85298a094c17143ef98060fc4425880316ee201c5dc9451132224d41f88b77106a2d148ad8c01072258b435d83ef17fe5b1c8fe8bfc87df456c1f8849b0d1a13c41f7484b8e7e1d345ff9779160120d61f1912a900f0fa447387c3268a300a401cc0307b60fc4b8e8bb915de2fcc60042bd86520af23ebd3f11c091c7e1ce871e8fab44b41e58b928fa30f1cadc832111811f1608687ed073a4d8c40a85df18b91efe1388c4e8f47039441a46bf8bae176c53e46978792231a173cffd05cd18462448723176512ee0af805d0bd64efc244872288b71dac2834417835e1002116c7a12afa101a067c40710224e6a020c041082e1d02020c22d082e036432c86150c221e8c39f85e30bc2033c0208c27178e2fd43df8b49091e3da43b183e3161e0f248eb84bb2f3a235a020c41701b217642f085e30c2a184432c87a3019e1cfc2da91c108b62ef45e78bd516861f9c3b1804107c2260c7b68b2b28d22f9434b83dd1506100a34bc48f15fe098434b892701a21f42020c41701b2196432f86150c221e8c2ec80cf08b62f3c3f38bd5177a123c8e0873f0b6a0104595946917ca1f143e986bf04160d6453f957b2c9d1afe5ba8b430e7e2bfc819923d04c244b44588993124e22ac35f9676808318445ea8615177a123c32c80cf1686178c2f085d9021a0f6c4c18f69073a50b457f903313ae09844588143124e1fac6868349008206340df445b8bb217842f187a3019e470439f83230faa116c5a783e313be516c5c88f691639116e19180cf0e7e178c2f085d90b6a191c3f3845b07c20f8c50e89831eda51a45a08b5f078e20b44c8935d01a21f445b0445b8fce0c8c39f85b528b65b9c1e3845b12622a444c8891112ea47442b5445b960a3da422d47d586462d441f189df28b62e647b48b208fa325cc68640cf8bc617641f680cf1ed91e8e5f785d918ca30fc2f185e10f460f841f18f6d019e)))) (q (q (ReplayFast.packedGroup 6 0x10b4731465786fa3cacb158f86861f3e1c1be8f2b029203bc32b8ee7061e0df479586571dce3e1c07782811d3e1bd40d7904306ea40f40b286f120b205240ae8587209e072c23d89be8deb1bc482c837d1e56195c77380391f0e03bc0a4804b02ba3d74b1588e32ae62234827857108f64f8481e88df06f2416c8bc900a8de30df479586571dce3e1c077814900960a0474f808b02ba06c40dd86f51eba410ca64962b06ea55cc199888f207a0dfc2b891d927da45440b2900b20b614ec31889b48caf3e1c077837d1e5605241408e9f02ba367432b9059036206ec8218375207a1fa40e5888b1c4e4f34978465785023a7c32b8f5d0316444a32bc1631f0e0df4795814902ba195c73191ef29ca15c42588dc12095195e1be8f2b05023a7c7c3808b01e64b4429d8481209e412c2c395570a1246c21bec2811d3e06d41be8ee70cae415a377c579015d0df61408e9f036e41647c3837d0dde1bc482a864b03991bc67c3808b02be26c2377c37d1b7a3e1a1becf87029e048c1408e9f036e41640d48f5d02ba222c446886d245e55341be90551632192c2e3905712a6413cabd84a909a25394731437d85023a7c0d48f5d1f0e21b4aa68e27036e4164045815d02be32e4829864d06da06941be830b0bce1204978842d8336415a1bec28111a23a7a140c37d1eba0a047c3837d1eba1bbc0d58f2b029206cc82c842d01c2057482b818d03223b9c73181030132271c82984850de205944e646f1a0823e1c0708ecd20791bbe1be8f5d0502100a277d19f12c510b61be8f5d1f0e415c0c88e63013241540ab8ec886fb3e1c1be8f2b075705245a5437d87563e1c6ce810f06fa055c0aa9055207a57fc3988b88869f0d3c1bd43ab9dce3e1c1d4c14f16950abe27785ee841b09fc157950d1cc5056623380ae82431fa481e40ab8afa19246f3408b81165e04106408b82423b9c106808b20aa05640558f5d035606cc0d78f871e56416474f857d0c960384187d241236904860558f5d031a415a045c0ab1eba08340458e63031e5232045c08b041a04842cf8f2b0296022c090859f01563d747c3830f035e412474f412182ba2cb2055cf87015612a41068155024246047314121824208341c583a91e562634047809302ba3b9c2f78b2d0ae20c2c4d193b487530484045815d0b3e2cb2090c0ab0952083411a905502b23e1c1d48e630242415a1d4d1811f0d048625484cd09a2065c829904b16323b9c0779047085902ae045820d1f0e05540908e63075241641d584ed20a61934a7284b101550eae7c3809b1d923a7a1d4c3a90242398c7c3808b046a13b40db90531e561bd4ace43a99f0e08340aa8e9f06fb2d2c7c341219f0e08341c5812120ae065c1be819b1dce410419e916f28fa03840dd8e9e824308347c381211e560df482b4121a0b23e1c0b4808b046a04e40df84ed20a6193490980abaaf6412a045cf87209e013c106823502aa02ac731803701ce022c43390528117024c03e808b011e08d4106904f024202ac73180e7006e013c0ae85430752416c37783ab08ce118c82a972120950eae073803714190ea61068155009e08d4a3a437d82aa066c0cb90411dce0cf48b780e107563a7c13f81b50752410a055d057041a0e2c055430f86fa0832112c04f007a118ca434121a0ae3e1c0908e63006e12a4827804f041a08d40aa80e7044a414c262904b08c6234c7ae818d1da23b9a112c0e7006e413c027846511a61a2c7ae922b2b2a55b432689e31d3d0486254904f041a1334268905320963e1c0aa80ef009e11ac01e8235108223cc4e8808f01260574ad29595024245da106c08f0116024c81e8a5704aa0974805905b1f0e0894106830f1076413c45284a920ae134482593550de12296829825d041a09547eb808b0126023c52b900b20ae08d40c88f5d114a053c0cb8ee6914b03bc01d804d1092210444e922b2c523a7c9e88197033609fc7739515208120ee81e825d044a083412a8fd70076022c049808f14ae402c0268f87061e414c077823510760574a43864d0c9e416482a859727c120ee0a48157029e3cac82a8ee7021e04b2378c40b25fe550a187d03d044a1044049815d1f0e0c3c53590568dbb06247ae430f84aa09749aa904b041a3f5c01d808b0126023c52b900b009a416c11a815d0ef647a43b5830f014a0eac9e88f5d1d3e4f2c43288e511ee2134aa186dd0292055c82787f71e5649a482a441182ba2a6c3b58410841b416c0ae847308de11a4829904b209e2a6c207820c844b40f47c382551fae00ec0458093011e295c805804d04ba416c73182251076229482c81bb1d3e27bc23984690de2414a4f7c0e7046a4922452d03d1f0e398c07382551fae00ec0458093011e295c805804d04ba416c11a89f720aa229423784692096413c207815d04ba095404780930bde203cafe48a5846a40f412e808b0126023c52b900b009a09547eb803b1f0e398c073822523ba20ee7c380710292055c0a78f2b20aa3b9c0d5810f1eba53340968571209e48b445291b9089908967c38e6301ce09547eb803b0116024c0478a572016075c026825d20b608d40ae8d9d2086089474f89ef1e5606dc0d490591eba27dc82a883b13fe053c77387e926aa229442c889f28c254e241dc47308d220ea4ffc0e7201601348ee49f782ae11d4325948693df) (q (ReplayFast.packedGroup 6 0x5124394849f0946104c1e0823900660cb42d240f1a74212248db82510fe61dc4b718adf03ca582404a822f10220c2c2ca87cf0f8e1ee42b880f101fa14a465c80fb18a6578c15d8fb70c2e0d8c3358b2683cb16543f9877115be49640b2816303ca4df441786170895079692c87c7274246dc56f857106fe52943c881e51c8a185c0df818f164d079625282df03c90dfe3e387b9274246dc3b896ab1dda125c3ab850b070a0b7c30e40f18f7203c4281437da74212248db82510fe61dc4b7185db220e1dba1a5d3d1035e0672170c565170509ae4488828848b265cadc4239821a2bec1bd42378eb609b41c24227ae9646dc22e8453044e4b8409f9258845f117498942138fce3eba002c7551042001427241ff894205e431d86fc83c307845cb81ff2f622cfa108c26b0afd07fe108811d03c22e5c0ff8b73176e2a444c5914d12f205a44ab421183c22e5c2b78bb683c32edc0f08cd3167d07865db81e1039e06920f0c21103c22eda108c1ff16e62edc1f883e30c8a432a0ffd1a7176d078630d9295171d075e06c8660825f09141248784804b42ec7d440238e96503a010c47b0cb2500200fc10f0e9e050a00bc01706fe3aa200bce930786015c75980551d32014c743802300fa052400f80171d2e084490e827f0cfa075c71793dd00423a0c0d380251d5e102c0f0823d0472507c75f808b095212c475a812f153e197c75c41e180ae3acc757846304fe014c7438149085a3a8c03d807f00b225bca1884b10ace3ad475c837d0cbe33642f7402580ae3acc02a8e9900b21a3c75f823d08d225bc254802483af007c00b8e9700fa008c10880551d320314152808b047203b40f080531d0e052402b8eb300b200e40128eaf08c64772012c02500fe10ea00bc01f00a63a1c0a480571d66015474c807b00fa00ec11b80171d5e075c0108e8305c20d6c13f88710f16270c75a41d780aa3a6400f80531d0e38bc14582e103c1005e02a8e99046e00ec0298e870292015c759805908c6005c71793dd051621241708e271d063aeca86818d1d15005e00b8e83003e008200bc0551d3208dc01d80531d0e052402b8eb300f601e403e807f05c20d6c13f8871002e270c0ff8eb4803f015474c80531d0e01ec03c807d00fe195c74181d727ba03b4952808b003e3a5c170827f03fe005a00fc01f201207fe2668eba83af0ccc0298e870cae3a0c00d887111de216c436803902920f0c2168ea300ae3acc02a8e9900f601e4012807d00fe01641178ebf03ae3a5c1a581ff10924ffc757840b042619f49c38431085e0df42548eb5002e12c4717421380aa3a6411c808b085a3a8c02b8eb3004601f410993bb04fe38bc4af812f2c06204475c41ff80ae3acc01284630821075e19980531d0e195c741801b10e2228401c814900ae3acc02a8e9900f601f402c823703ae25b40ff89c3231638bc33e8eb508c6576c75746578666014c7438149085a3a8c02b8eb300aa3a64012807f06ae3a5c32b86dd1c5e0a2c4b6858f113e118c42c8eaf2b1a02ea36ec1971d75195e9ee80ed0312022c2168ea307f62eea1bfc42d1d46015474c80531d0e0fdc1bf8eac885b015402988d688234ffc75741e180423a0a097c487046a04bc11c82371d46022c74b80fd01023a1c2c081e10ace3abc75d84c527a5078624380fd01024f94743412f88ce3a4c0a781e1006e016411d918b109221c4713889d025e159c75784111d2e0cfca9c81290cfa002cac894708823095c34793d327fe12a401893fd12dd04be02c81e11d26053c01b884911d2389c8c58871025e213c9858a151d2e002c19984a904ae02cc13f89e504323abc33e843086fb159c75c8ebb02ca204432f960886b70d0400d430f8ed62a6a15fc647081600f4027824300ea23f447889490a220234aba87f7050315c42f2420d933e06720e8c33d057e37d20aec30b116d05663f8830b1b810486a1c93ca815721fc43b89251112246c6d9408b85023a7c055905309da022c82a837d1e560a0474f81d11eba06c482c857d1f0e192c0908e6301ce05740ac904e83a30a0474f80ab20a63e1c0908e6301ce022c82a837d1e56052408584ed209e467ca9d40ab811641541be8f2b05023a7c7c3815d03a23d7457280ab26310746045905508e23e1c32781211cc6039c1be8f2b05023a7c0ae81b120b215f4057412183a2022c82a8f8706fa3cac0a4820d10ee222409082811d3e083443e88f9082213b44e9904a841b0df47958f8712c646c436e8ee683a30df4795808b20aa0a0498e8e9e8243414c07781d081173e1c045905306fa3cac0a48121111603bc0e44121a0ae08340cb820d1c4e0a0474f830f1f0e022c829864d20b206ec82181b106fa3cac0ae8d9d25e20dd4090420d910621b4713837d1e560a0474f830f1f0e022c829864d20b206c47ae810b0b6a3b9caa6820d1cc6026c6f189c1246605c2106cf8705023a7c187808b20a6193482c81bb20ae066c201408b86fa3cac1408e9f011632e40b18165207a0d6c77382811d3e06bc0dd8f5d20b213b41be8f2b1f0e413c2c38963276a21e4199833d067e389c8208fd7041a53141bc900a861f0df479582811d3e022c18790531972058c0b28ee7207a10b41ba904309da258c0dd904f0b0e4162216c37d1e563b9c081903d1f0e21e443b886d111253b4820865701ce) (ReplayFast.packedGroup 6 0x475c5a4426d84da0a0c60f809d1a065b54582426d8506307c60683f30b6a171c2db8c21180602743f6877d0be2185c6818b0504da0f1c5d48bbc84db1d1441689931316357c8e2876b0c822c54343911b2156384411781ed091a0a6c150826d2ed90fce1418c1f0efa30345158a2f0a9202749908a5507e647c496c899103ee10a449d89110ca215ac077812710ad1df604e8c0d0efa186c6018549264229544c88911126a15ac19f8805184247cc9b48c1a8efb303430d8c030a92171c61091f318364c849b48990850702744c78933132244b44c78a0512864714b46854913664b2c24781fd0c9211c4075950b10be243428f409d96fa2e14247854911a6191c46c8619013a28144c792cb03fa03ac4a1894b0b6a11c428691c5122a5a3493588e92d9621c4485851f03b31dec0eb409d96fa234c9838b850e8e10ac2478d5f12024eac25993a7048603ac239877d013a0a0c9f581d88efb2e14215874712024e9c24784b301d6357c9d5864713f227f43be851f144e241c71388e9121e24448e289912cca20b4145950a91d31524215926b02a615a246ccb8512e224bc4ca932083b3076414181fa91a72df45c292db174523062a4826306420ebc46c892f0bfd1c7613d817d07790b9e251853301a61c748bc82e6914b50845a148a38c5603c43b7454d8ee21532450d2c70ad1047e089811f033922466eb891e910f0974040405580aa3e347c586491f210b8632382e091071bc4117487f822604da192c7eb0649219ea108bf490b70e2c4dd48498fa61fac9808d0d19de59dc98983a12af63af2420c52f24a520ee4c889351f9920ce3d0866906320c5c05c482f8792098c44c480b8a5a01da3e2d421184d1efe31480f188ba03c23dac31909451e460af856e8a3314648ee42398fbe3eba000c00104710016000800483ff00040ff41d78002075a2c9c0010b251e2e00088a28edf000446044a78002129a3a7c0010f891cce00087be8e6300043da435f80020d7a1aac00106a91afe00086be81b3000406c472980021cca020c00100810c56000831485cb00041724705800229920a6c001029908ae000822a8dfb000485b46f58002439a374c0010dd11bc60008ed88dd700046a641878002061a369c00118d51ae60008fd08d6b000479146618002344232dc0011c91082600082088caf0004662432b80020caa182c00106091916000945e8c3b0004826460d80024e0a2e1c00127ed0e5600083948b63000471645a58002441a2bfc0010c1915be0008a2c8acb00044e2453f80021ae2066c001019914d6000894e89cb000464344a38002317224ec00118fd112e0008bcc886300045bc442f80022dba216c0010b61104600085348767000459143ab800214fa1bfc00115b50df60008ad485bf000456542c980022b02163c001222908be0008ab8843f0004559410780022ab206ac0011505033e0008a808173000453f4095800229f203fc00114d101f6000849c80f7000437e4079800245ea019c001006501de000809480af00044b940559282256c839405380a6430c32790bc80a7192c2e140519e8e3c743278f42808f1da41c24001a842000200bd01f06f2418a000c001002e014432e865b0c56011c5394051949e005c000805100a60b7c0df8a8702d230242928a30802f508400b404780ae014c7424017954a011c5278055002e29ca02ac04700ee014c7a58055206a01ec03c91032c1220447ce40798b6a1904443407780ae0154afb83b3159d011e5528047150e0004286807900fe01dc03e8acf0172150c56c84c515221cfc3b08a4f1326035449b8add0f061aec11740b9808e488c000407d80ae015403e86df2dc901f655280010a1a01e402a807f0a862b6426284cb236e2a443758a73132a079c30d92bc80ef011c000850d00f6015c02a805100fa2af43a29321132624dc5298a3118562b648e38acf06fa1dc438286b4808f00040238527146201dc3198a730c322a942868a4f23c64b12023c0770c66000403c807f0a86184c5398047154901de250800100f201fc41985430c262a94bb88a73008f293c00bcc3d23f50006208842f15b201440298017020e00040238f1d1e864a9403b922b111207240e6940b273a055c32383f707f63d1c9cd80cf0171011e083800100a2005c02b8053008e486ca3b83ed139230f497a4047a54a4aa47c04001820e1b4c028801700aa0b2400081b31efa0eac7ad40018592014400b805500a60b1c04583fb26ce014400b8057008e4a940a48ec90002087c1bc91dd20de119483a42c980a2005c02b8055008e014c7a18f291e8223b4072846501160fec78e8f31273a08ec7658ec8820f10b421786d30c32014400b841100f2015c02a807d13b60dfc90d863b0ec60b2450d8aa5150e022c132810706364f6451880c51ce20b3472c442f8c8a1b4a216c05700a22cea208c411085a29dc02880572d7e1284543805100ae1b4c30c9477258629ca216c42d185628c2216ca770823015c02884110c32140a208c05700a21b4cb5f84a107e230ac5188a8725861904539437f80a2014c1f48c8886fb015c02a8acf0ee24dc216fc05100a65efa128d305105508be3ab89ec83cb068cb7e81a681e30df4078975502be4e84b0487f30ee25b8c9d08489236e0944078975502be0254371880b045e593c2948cb9226a))) (q (ReplayFast.packedGroup 6 0x1aec35e86c7176207843f5877127421ac45c890f90d5e18848a0409d80461d1400a80c506420f1c4168991131624448a6804302d202749a983dd16ca5a9c0ce9633191e048c8c683e1269e5dfc632409d80461d1419083c7105a262c8a6804302d2264445e8911132624dc00a80c50a920f740ce81230139010eb578042813b1d6c2b68347083a1a0c0f6972b056a14343834049864229e41bb945a804719f40118685002a4d4c5a48bc713d22e12011cb8512a22c3c1e581f9104600540248d030d76008a024cb8512a22c3c6818c3f170a254458786bb0d7a1b1c61d8c410fd658e45a4930f07a6479c971817b02fa0122011c6a509860bbc12f8898802b0274011801512a22f1a05ec9932241027605e8291017a02742a48023024a5a340b483dd085615b477788ff120224cc4c9810927550496215892d125624bc6af8911132a4eac2b681098682448205ec0bd013a042433f85490d7619b48ce831f0249042600a8bbd0a92008c05e86bb013a19b40848913121e24446af89910e8a1a244168335024b049444b41098a921aec336856d0e8a04243448943126626444168337024b52443f287b7180504263a283d70a9215b42b4826f10461aec33685f106820ce441689910e2e1f6c3fc8c21024a123433d8c1f0d7a306c3b886b12af60422092c745105a262c8e2899107ae152433e866d0be217e430c8573180633dc084d0930082185a075c493092a20e200ac0bd013a042434080151316514200ac0bd02121a0c04e81f30d0200ec011827f238a00542478125149a04ac1e381fd0c464ae44c9816b02da1544075412b824a293404e80bd0046042400a914d0d0607cc340803b064209fc336812b03b6225c2a885530be6123c19083c703fa0ebc4c9826901d7240441e84b30972216407580b283b7293424791c50f4e07f42ff899302d605b448084b3097211cc07581db2a1504ae0928a4d013a02f40118109002a123c8e2868303e61a0401d832104fe19b42a7889703fa16142ff8993112a05ac0b68901107a12cc25c885901d6542a092c09d017a042400a91c50d060c84336854912e2225c092857b0255049604e80bd021200542a48683024a04ae095856883b72164472883d112a1a842264125813a02f419081090d021a0c00a91c512e219b42a48897091e1fe409284b31202264c0fe4125817a11d404e812511d204ae488899103f904963248282802b0c843368bf50a92225c3ed8a2f229a1a0c0f98681007619f42f883c7105a2644488856d0ad2049c09284750ff204ac38c8493092a0ebc00a85f5124a1f9c60185d30c82191c67b861721c504ae1908549078e20b44c891c50d76446c2b98c0326d21eda084c09d0642008c095870d04ca04245a383c7105a264445e885b0685042610391c50256099c13487190e1a0274190802304fe02f40ed8a4d14920f1c0fe89931322357c45e8689068e0d0c210815104da042408285fe84db20fca8841db8cda15242158f2713f64eac5018beb112e22844a5857b0ff2240c48a84b311d203ac4488fba825702740ed854910ce04ac4c581fc8257076c2a488670e8e292452685530aa20274190914d078e1eac41683af132205b445e92eb068e0544095886b10720dcc42841db813a0c84336820703b6225a103c1e3013907f61e3912083c70f1c94741db813a0c848a683c70e8a0eb4416899106ee22f49754023817a027433e866d00461a142a481db145e28ac5828bbd0e9207e419083c504c607f4949929b276e0a54123820703c602d40938859068e280445f88bb02d6357c8a688970d1251ac211883d07022142103c263078a0c840fc87490a92213442c8207052a22a445388bd1c6645341a1837728d5081e0f180b483fb152423a846f1141078e1e2809b092a23020edc67d00461a1404e89210cfa008c342842b0e8e123c05e809d137226f491e81da8047027433e85f1040e0f4c011861703c607e41e581fc83c72c3c96d8b288047081c1e9809d03c62c3c01185590c320aa2011c747105a008c4c9899102d224044888eee83c702741e5809d03f219f41e981e2840f027433e8b0503f20f4c1e5820703c7239c15481e30b263fa2103c3d30be2185c0fecfe903c6239a0edc82d0046264c4c88d5f120224449d584b92b9223a40fb809b08e603ac91c40bd83b61cf48ce81fd17ea152404e866d04da07f404e81db05362ef4103848d17ea15243bd867d0cda0c7ca48889718061f9460d8453236e110c24f827507ae02f4494974a817b2214114803302fa02f213ac67d05421d7413a42a18cfa2c141e58fa085372fd42a4873d0cda0c8444b87e70fca300c60d853f13be2d1a136d46f1841081e5fa8207180609b45de91c50a9219b46819665160a05a4974831d112e1f9460d83d7286e479cba5426d97ea081c60191c50e7a19b47d88b4718165992103c5490cda081c5de8321291d081e6818951160907f60ed809d091e081c2a48a051366263c0fe92cb01d6250c4a5851108e2471448a968d24d623a413642838ba6187c48e426d88561cf449093cf1a2a542c19b88590af63d92103c1db013a340c587848f0ef625449c98bc716920f1cb1e8265040d076e04e826d187e219c6818b0f05060f1c5e381db13a90a0e6818b0f07ba1d543a3882d1326262c6af914d2c9607b44ea871b178e) (q (ReplayFast.packedGroup 6 0x17747cf82c721460b947b185891d5203dc0da822501da410417ac37f0801089616390a302be3e7c17282b10b3e42642d0859504da20d41b68f630b123aa465c823501ee06940279487044a42b4234909521621314251929e85cb3e7c0d48ea9215a06340c88e511df10b1e2b8859f05ca4262136cdcb007200ec1368ef885633e7c1638ef9029e0a0c15886670b3e426485186470ae20b962328f9f050642bc0958de1111212a447995a52aea4254204969c858f0ac485182830cce167c84c8465009e16542d08f9f01de19943238dcb021e0d348c6819720c61b5c73682911fd600dc59a42b185060a6c150c6630a5e036214dc65f21590a460af8f9f1b9605540a79063003e3be2134c0ed01ce03848208e6d1d5214941344283836e06b47b18f9f1d520a0c1d48ef885071904a6642798ef6036213ac191215909b67f586d7231903ce134808b27a213cc6e584e7053e3fac11f84ed213213c48578f9f01da09d4079909504da191c112814911a23cd2136c2fb04da42a213ac08b1f3e03b427890af09e609fc3bd932d0eaa49d413690a923960bfc831426d8c96119c37740f381e613c4906826d04df0364331426d81e64834323826901163e7c076847f09e242bc27690990cbe09b40c481631ec601dc21d88e3005e3cd409b81b5280d09b688981a084d34f446e5826884cf372c07780ed01c2428c8208ea904ce4f44134c29d055a1292133c0ef2146133485640698246418c199927f00d20dd4847406980d20de480f40698582531416b827f00d1077e0ef94c527e2461c13f82c100d301a404542619f3e418c0aa8039109a22340af8f811e69085610a865d214611cc23290b12132165cabe421582ca179c2f785971022426423490b0840f03bc07090a309e23aa20feccf327cd07de1cc838706c507ce26280d9283507a625489e483c7095c34795de83b71fac3f985ea82fb54ec284817c830356ac2f3417d8b020bd20bdc0fb00ed05b612d82c6825703bc2d94127890a4fd2092cd0d0dc20e74424409d81de54da047c55d006501260c082e4808719f400a80432622008e00a80430a4e008c3a98549009205dc047972b083a0f4c0ce81230ada24449cf408f8cfa005402180490212125c293808f09a21abc2a596bf03760f4c0bb81a104120604b38408f802a010c02487530a4e477c0cb809d11ce012400a80430a4e125c3a983710cfa042441184c304f216640bb87bb0f861f3c19783b505ca2afc2a6844f09f606f433a80450db2023c0a29263002a010c29384970ea60dc433e80490212208c261895105621dec2548d410e0233c40928b91176e37fc90c41259dba14741f3409d809200540218527092e1d4c1b8867d0212208c2618951056205dc2f8854b024a1eec3e1832f076a0b940e08459089e19d402286d9028a049c04e96eb1a82079c78b91a9079643e2093c08f0cfa498c380412591ce012204ec52719e2125c3a98371095219f47ee809d174637841f341099046130c13c827b02ee149c3b587530c82087c2a587310d5e0cbc0a091df128a230a024c67d002a010c293876b092e1d4c0848049024a190434a85070a96388cba0809d2d02035c25588c3018a1b9c0f4859d0f961f62024c67d009248f2092c0150086008c08485270ed61d4c0928b910e8a20b44c98991131622ac48891c525aa47ac20e8719118602c40628af305260bbc3cf4125802a010c0118109024a2f3c3a2882d132626444c588ab1222471496a91eb083a1c6446180b1018a3ed457f4125802a010c01181090642149c2a48745105a26447198125018a0f7418986e4824b1d14416898b238a264448889931156149c3b587530a9219f409285e503ce02742b48619083a446c461871901623ed459c87df16390496a4f87990d76340c58e96ff166504265d18bdf2f0a48f4594826310a5027629384970ea6152c35783711f2d012606283dd0626085420340438092010c4a8810917dd0126021809d024e05b41e98125009204ac093416da0662fba095c3cb05de07e433e840729463faa093c049024a027401185490796340c89686bb13262644455929b04c22d9435e8b611b6e4e845a74125966e010c024809d0e822d0c57f923d2c6d04261ee809d008600544a88b430ec603142ad804312a21af449386bb00464c844c880490a92042204ec0490086008c00a8bd1013904269d08db7179d02765f7854926a62bfc8968d0313221aec36386bd17e2249c3f587730d6236dc22e8bce8093010c5ba8bd100862dd45a08bb512a22bcc179817716821d8c1f488e707a652fc3e18395233615349934043804602740248bb515e61cf41d385490cda48f4416899113121cf4416898b229a0e9c3d4945b008605a42ba91390fce2e42024c09d00461524336832100922cdc53c945b03c60ddc44b40498092005430a85252f2d0126190809d074e008c2a4866d247a0424594928f0092225a084c73d0642042441689931322262c4ca8d5f12224534422804302d204940fb8127227218b45734127937a26e42f88b1d23524b9c9a792d52282049c2148518824b1524b2586bb0d7a2ccc9d08db716390426947914d28d615243368321112e0ddc53c409d802a02745da935307ba2d04983876300460054062875b0be2357c85381092c965c948cd410997462a444ca88450cfa) (ReplayFast.packedGroup 6 0x42b4abd84c5214612a47cf8615044901a60078f35008a4f9477c40219f3e00840078f35008a556c77c4021802e42a40078f350b0242642b880452e7e16ec010801f0349008600b90a9001e3cd42c09099008a5cfc8cb957a802f003c79a80451df2040c0a38dc70042191c7cf809d002e54cc0e58889111621dc4368963003615c42a3831f071a524483188bb2afa0d0c12190b0802f00847cf809d0c8e003c79a80451df2051c01c804b290e005c14d90a2802f00847cf809d0c8e003c79a80451df2051c2328473213242c40e5888910ee258c2b88016804301d4851800f1e6a011477c802101261184240847b0912026c4b185710bca01a403a8f9f2162426484a90a3001e3cd40228ef9028e00e402580f3203e24147f58243057e3b02079c039009608f4768409ba146011477c8877111201a46de8f9e80d303bc7cf4021a15a03cc7b1807521463e7c07781911cda026c03480752146003c79a80451df2040c0a38039009605949f089a7042a00842b890b1213204ec43e918b0f4608d41238ea922fa410204dc0752146003c79a80451df2051c857864d025617f44448ea910ee06bc4b1908f0ae20dd404d40f39f3e011477c8075214603bc0078f350206051c0798571278204ea079c07527c2003c79a8f9f008a3be485180ef20c60dd48478379203e45bc19981df24fd01d60078f35008a3be40a380751ec642b47cf819d099a03cc5a58ea881374f84831407580ea15c40078f35008a3be40818147027621dc4448f9f04ea374c736407580ea3e7c103848527c201a6831800f1e6a011477c8103203a49fc034837927e2407a03ad0ad032239b485780752132573484a81911cda3e7c0738485024e4f8404d80172161026e83180451df2003c79a804b08de092413040759f3e003c79a80451df2040c2c394df10ee22246e9404580ea003c79a8f9f023642a40228f630136191c04e95730b0242642c984e90cd1026e7cf80750c32046c0228f63215a065c736809b21524a9c0078f3502de1604274909882df039c00792791e69026e04d80e7006e003c79a810b215205240258835116e5394b1291ef039615dc2dc81db1112521c84a8881095e107c0b8816f107217e41318323043a07bc0ee41dba152003c79a85710b02007c84c411b80ea046c32c90ac8237058c0078f351f3e052408d90ad031a065c7b18e6d01ce47bc0e58571111637040938e27212a2704851411ba15a3e7c133816300ea003c79a81490096372c01090990236179c6e085e5024e11842449095214642c401e82bf1fd6076cbb9906282373e7c0078f35031a3d8c0a48571236221e40cb8e271cda026c3ba887b095217c430b40759f3e003c79a90af00ea191c326864b214642b48548485031a058c2f38f630ae246c40cb88791cda389c3ba84a913c101d67cf90af00ea42b40078f350292012c0c68f63032e39b401b80e723de072c4718571111a223c84c811b109a058c0078f350096372c02d80172162092431890631fd6076e245942e8237058c00b90b108de11cc84a89cb2145005e0078f352afa45e400b40758ede003c79d90a91f3e003c79a8149015646c47b18045831a42b2007c283008a01d4007811b0cce20d208dc00f05060a8403a80451069003e03a8045001e3e7ca6682ab1df2368c7b14075801e3e7c1418075215d02be2429276808b003c7cf8283215e011403ac64d0c96428c85690a902be049a022c00f1f3e01d4854815f008a454459685e71bbe120424284892132425485190b1009e00f4155814305223d8c01687090b12091c11e8ea920820b6480f404580ea42a47cf809d015e017423d815f001e3e7c6e594cd0556050c0228ef91ec600bc01381190236104c0ed8f4529923754a1f800106d649fa057cf9f013a01d4854815f001e426402780af21461194a6682ab02860a4477c8f63005e072c6f080390b12222444784a9290e3aa4479890b2d3a08d428f9095081612c42248e6d0d8a4b4424490b0815f01d4854865f00ea42a400794cd0556068204ec0ef04d2428a03ac2830b6a1dbc7cf81570b6a003c14190af06da22dca66973f215a007c84c84670af2254c48e892311e6242c226844708124fa403a90a2803f25ec88c93df29963d12007c09d212a003c8518283215e3e7c00f90a90c9603bc2b8846d056202ba007c01f21523e7c0ab857105620a0c857864b013a42542368db3245e2234007909909da4144754409d801e42642d185a7050642bc7cf801f2152192c15885711b96027425482252146132426281a3034e045c41a8c9d069a2692112c15701de17441b68ee8813b003cabd9098801f3e7c00f90a902ae0a0c857864b056215c42338db3123a247c4798e2713e6111c84a8409001e0274851847f08763e7c25484c9284639b204ec571003e42a42338f9f02ae0ac414190af0c9636cc48e88f3089a111c20489f3212a248c485807581de027428f851b0d8a12a4b4b90b0803f167c84c85950b42057c15885711f3e0a0c857826d0522089432690a3215a12142f78267003e118c84a84c523da185a00fc04f02be3e7c00f90b110220b7c831935f0115007e242804f02be3e7c6e5807520c6007c0a68ef90116091c768426781ce099c73640758492013c7cf807526be23f4820844d01fa3de4351901e844b0ac441a836d034a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d445b87f7022641b47d9806380c6019403390b4822705b440d88150902060200fc01f106a0db41ce81a4803f279c00f8161032a04dc0078a8d079622144d5401f806e00ec01e8e751caa332c3f48357106250bc45b801f0d26044c3f68a58803f15c48c688b7003e297a14dc29b13ce101c20283dd07a60f844d58c59140d0a6e4c68037007639541ae84068523261c683924c850b26a4aa4428381b6035c13e427598f6010c64c426d8ed61b2a134c1770345099e5cc839118f909867fb83411e0d092e3a984810912135a10ec75309b5086684e87c4842f058c04a8489062e15bc18c853b042d011e40f804683df1d4cb9541b7800e1012029c0531f4621847d340d981b219a200ac0151829059e2aa83a30742059c1d5957d242d059e1d183ab106501d603a848b0fdd051e13182208277264449a8faa81e71904065c45d01e257ba05fc62b04dd029e32f80d8814b0c84b7f408d9a2a23aa041cf2f21c2118c876407b878e003a015c007079e50b2003cbf7017e02940158007028e01ec1898309014e066c0cc808d10361ed40b38083036e03ca046c3090626029401580a7000e149c0cd8497011a230a05fc02b07a6029a052c00706320c5c03d80a506260c2406595d7017d032e0f7802b000e0c6418b807b06260c2409d80950f6a118440d853b09022e844d7823104324f1c10e83f903360fd497d8225009e032c11ed3f923b9013e027804d2055089695689312029087601580a6842b1eec70d413b800e0c6418b807b014a00ac05383f90c2e05e409d82078c76070209dc319062e01ec05280070c2e057c09d41ef8056001c0cc80a680570f6c18c831700f6029400381470055077e076808a83bb00c42a641db8c9a17f20e5c46f050905be3e486fa827b1bc482f407d80fa15fa022c3490b9100ae189831700560c64022861717b604d425140458c76011409dc965152d029e03d840107d2001c18c8317014a051c1848313014e06ec31d861701e717544ce87530a4e130c24b91432d7e2cc422f40a991ae3a8a053c07b000e0c6418b80a5028e0c2418980a70152011618c831708021dac9a08bb300ee058c0228e450a4e02fe6288a970c2d01169a083e90626116c1a58045010502a639c8642814f01ec20083e906260c6418b80a515da003a041c99d1e9101163b585d506120c4c18c804524f6020c1e880bf17b6152c522827c81071dac18985612f21001e18c807b014e001c20080a903ca020c31a81a1082e06cc92d408386320c4c0b1967101064aaa054c07b000e0c6418b80a7014a051c2ea8313021a00ac0b18dc1012a1ed409d853b010626bc62886770e465194afc81a3082e5afa015cae10dda38c2003c31906260c240a38007008a49ec05385d501e6031c9e88561005602a45f396be81e72bac2649189011b1d4c1ed83d30baa1dac5ed8a7b0cf2387c1e040838ea60c5c04a813b09025a14523404590e6457c014899d018d001e1ed816f07f2029c03d814706121dec3fb819f055604f4048804501e6457c041869f133a1b8c2218c93033e02340e5800724023e3c1ba8f1a839739bc71f83751cd1001e5cd80e71ba6072c709907f000e3ffa0e5c88d11ee1b6c36a846f0cda41ac0038fee811b3b1476a8e3b1dbe3bfc785804b01ce0232022c0a702de01ec0a3819f05560fe4022413d828e029c0b7819f05560fe418c831700f60c2409e416f87f2029c18c831700f6051c18494cd02c604f629d8ba1019f457c02240a786320c5c03d80a5028e08241ed8319062e01ec052830910361e5cade978d0dda1bdc3c984a30f1a051c10483f9057217541899473019e059c104813d02de067c05381cb036e092c32289088397070c27a86450a0905be0d681a92671033e1fc815b0089029605c87290b22206a03dc317063205bc03d80b90e52033a03dc16f0632015c1d183fb07fa051c189807b0396076c05280c727a2009c0a181bc83b71bdc1a985d5098501ee02b86f706a61c8c1d1839d0baa04dc245802d004e044426182090c2e18ec03d41cb87fa069c18c80570dee05bc1a983fd0baa130c30b818582f206720b7c3190a5a015a0a3c5d5062e0c4c18c85550e9e1fb4378814707fa015c1d186f70cc237ac0b787950f1e195c23c869d030a16bc8c6819d267e069a0b7c7ed06320c5c3788147074619843dd830900ae582c8af86f707f60ff494e83130e9e445c2aa857106a60ee40b7923d254d05be3fb8ef50a26421c7ca90891fca405c846815701de00ec121804d2e09051e18c83170de2206c2518641027e207209dc2df0ade206a094d077204d046e374881b0b3e57da079d3f106025312022cf25008903265ae8af8813b0d847c18f13041e0c6a04dc3dd001d01d60b1961e80d31ef43e385ac808b40847928f3706f2419a010c7ed0616205a00bc30b26d5003e00782671f3d003e00b8021254e01a475480172152003c79a80451df2026c03a80c9213101d60108017215213a403a409b8042005c85480451df2003c79a85bd0b8a4f92034c017215200840348075a15e192c7cf40698042005c27892a68043005c854800f1e6a011477c8103028e00e46e3802100d2158c03a909908ce026c437922f2bea04a42e9831f12fa51bc1c9824324b9026e0228ef9001e3cd40a3888d03963e7a03ac021008a005c034973f2152) (q (ReplayFast.packedGroup 6 0x448c8be80fd1f5242fcb298e711d5a0d5c7478efd033a076c00d90cb035a3ce20c4c09d0796003a04ec3d328424a043a18b6717e20f2439740678ef609fc3a1808b0802003c1e581e113ae019c04e81b9035606243b7812d2436143405381a310ba142c3af83588313019c007827f0ef60f2c0f08c6920ba06942f78643180e396c07e95d7099a132c26284a9032a062447a8ca72826055c1458ffa813b022c033800f04fe1dec20083cb03c21f5c634905d28420a0c0d285ef1cba02740c4864322e206cc5ce8b7b26ce3b2446b41899cb603f4254831b282608d49ee81c9111a23341cb8ea3209239aa04ec0f9013a06240cb81bf0c821bd2141c08b00ce003c3bd8401079607843eb83e10c8e0a0c07c809d031218bc0df428383c64d9c0e6939d27ba223485c88cd072e08ec46b8f291cb222bc69641e39f263a8c7358181a73a4122033c00f04fe1dec20083e9079607844eb8c6920ba50840dd81af036a03d48be819504a6019ca3287c907660a0c0f185eb04de06040d286170c86132c25243c187b6003a1dfc3dd00f607821dcd42118cd0ed631f929686eb10ac47d84b503da5ca21acc7871eee25a21a1c4051036205c243899885fb43241ba90808597457c09442c1844625320efc37b06b24c3434d41cb8d7a21d44b392c4830750845de4171800e55aa050c30b058100ae015819b07860f6c1e983dd17322f54590912d0642098c3a689911316516c11088bd07c2060c045840507161f541a1810503da0a1c6518cc7029e077c0e48889245622044f881711c5e02844ae82cb01b62d420c1c02b07ba2c841ed8b9907a62f54190945b07c244b44ca8845132624dc45589010e9a098c0c9819907860bbc1fe8293105e060c1848c7b22724e8c06d8c4b18e2070c30c94c72ada4f6443297b30a223f2c47b87110ec25dec0e584b283072c84896898b229a3d4a015c00f0056060c59083c907962f5474e8b98830725440078bd5078e2e640c18c7b05fa0bbc1808b510ec6466c35d86ad18ea1af43638c7718fa1fac69042fda85a08620c1c00f17aa0f1c5cc871f043100ae0078191076a0bf463d802b1642060c5e9896106262f546f781ed078e1aec5cc8a55041e31d2015c3c907962f540158b98876b01043e2817721390bf60078a911322262c49a914d031a05a43e28617076a0ee459083c917aa56fc17e8c7d07160eee3f08c7287734d4c5a8895717aa0c9c17e932907f647221dacb99078e0f2c5ea895116410eb629b861687132b34b4883bd07761cb413d832f182d03ee07d848500ad05eeaee82b5243e0e24996848702f50e961d28bce87533f341b543a59522264449a86c30fc21ff21c3c6d306262aa2175c48902ca01da166cc07252a1fb49b1840505d62694957813705be096c5258a13106a3bd41c342c18c82301a121c0e10d82477416082cd048640d49f89000871f100c20283db0749023e1ef90c706d10006410808f00010e1e86090b30ace3bea1c0c82110fd0dce12791d886db03bca06436b83c250845ba805f170900ae1e7802a86bb16d4a4943538eda128c182879a869f0f0c6d382bf22364b041f7841d091a14343ab8370867331841118b4e866f312465043359cee2f3a187c04317550bfe28b86c90f050bee8c18df885d33a8474a833b1d490b9686290cb0c963ea216ec5471d110b1e3f581dc857f171c58842b18b9a213a151c5490a9e2dfa150c2a51481065603b816d03290a7e3f684a6853711c4afa4291919e07ea142c2a504a62174520856108aa1e542648ca884ef133c25f80c505ba0c6a136c29d055a0a943cb8487227a2a6c8ba829084b30c6c26193d084af04341a7422b8a425332099c133033908063548043164107de619959f1619078e06b86ea832b0ca410040138026015a0b7c1410ef216c4174859f0b4e09dc117410182de0402098c5d90edd044e2ec80be805706540158113242e078c089819502623ff419383bf0056485c41188b70c8609b499f419582621ec4015832702263ff41df87a114760434411819506ca55f41c7859d277d06560b1960902c606342f5838f0cc904c60ca8135045610040ca832706c600ac089810d02620efc0d7821703ed08ae18c802b032a044c19386d30e060fec1a9935b091207de0c6866903c7324445b4195864e04341b283690e060e6c098c22b02610606331820882db0e6c1cc807682b3185c10441138a660c9c0fb880b073604d44ee406784b2348a032c1630411018e25187a0803f00e401b801f212e38f403380390076007c770909702261a3c3488063006e38f430480650f420c3c3cd411380c600e401d801f1dc200dc71e909706d63b940898609050a019421e8f112dca0fac7814113806e00e400f8e3d212e019e2688f0c80cb00e401d801f1dc200dc71e909719f62a4c54d937509061a3c12b89e52aa61bfc3b8829e80c7019401b8039003e38f4031819b285a22da032c0370072007c71e909700763b8415288b703c6018c0cd839d1c61018e01c8f0d003f00dc03280670666007c73588b100c6393a033c06713ce00ec01b80651caa00f473a801f22d226ac1e5800f02b2206c3fd81a480cf007c01b80650076395414d82a3001e2544546406580ca279c0ca8197001e20d454683cb093a26ac53a80c5139e288a032c10d0666007c14d80f9007a) (ReplayFast.packedGroup 6 0xff40108d0d022e0f6c09783dd28421cfc00482ef078601fc49d89551326262c45591c50c3204f4131829302ba0a3c01b8abb175607c4320863b0442316c63a816b258647ac075921110aa55820aec04f0c76008c5cc413d8c760802097c3db2842045c39f83fd004234341fc82ef07860f741e9928915fe2dd450c8be52c7207e403f88271fda3f8c7bd889912d2264c1f281550e2622ac470878705fe04bc345828c822f50841fe80211a1a0bbc1ed83dd07a62cdc56b882f17dd0086a1080090042327c1ed8bb507ba0f4c59b8bef0642045c31d8c7a822f44b4320835718c9008639f942100120f0c08b807f12320084320863b07ba04f4388876118ee3254630815d251504f61779421001218641fe83f907861e1c3c297b30a1a04f45998c77192a3184b09928b115a262c8e291eb0e324a6c1ed8bb0827b1aec40d85b50d7a316c63a8c150fc6153c8ed84970b1604e42228b8705950086004863b07fa1f4c01083dd28420f0c09e87110ec22ccc63b8c61237a05768c991ea827b0ff43e9802100fe246408b82ef0f0e1e14bd9850d0d76206c40a87db0b6a0024a1083dd0c320ff41fc8b2d22a20c6c06d813d180a0fbc30b82fd23b504f69dc93a8822f25a403fc84315a1013e0fc882e80331304b4a400987f24e1402780090032001c2f2401987f200640e283dd07fa045a027c3f90032070409e807e8033002403f8019009e04f60c98c06823744243259110815f3e4c7e08e611f91013e0578193192d00661ee807f07f2070c00c814502be056c603819b015a01fc32187970612001c1fc82e507fa13b41e9928111ea22e44c080e722fe192c446907b1e1243b48fa910880330fe40e1800907fa046c0a194cd005a0b6400c804f027a460c2f3881a827b00641fc813d0385013e1fc81c3009e04f606d905c825340dc0268128809f01fc00483fd07f245f48c185ed046a094c6038643033607cc47a8d97009d0066180801901a904a68418fc7206e39fc0aa823b006e5eba08dc07f012a033e3b5852d0c22190a03fc0cf07a60f741ed811b00fe2e8c5ef8b290e9a277c06d8b5a82370f741fe83f9038a045e4f58128819f0c4c1e9836c815b036c634400987f2002408b80ad019704fc0e040ad815a00241fc8117038603d41fe88b7282e04f2056c15d00130f141fc80cb0326066c0e0813f0012001c04a83ad0c865cf40f7861680130fe40658193038603d40e0813f07ba0ff44f580090fda0c2c08d83430c8500261ee83f90196064c0e189eb038204fc0cd83d3078a0ff430b80090c8623d426282df015a13cc06740ad806e064c0e182d5015a1034112804e8013002455340cf8c8612f426584ed070a1ef476940cb980e0c2c1fc83dd0196325c9a380fd06361e44b0a40cb86160fe418b80cb038204fc3c896090e55032e1fe83f90352064c18480cb019d06a608b8317000e064c603815f09ca325a08bc117035201fa08bc3fd052e22da04bc0fd205d01fe1fc81c3031e045c1ee83d30326062c0d6807f06da383a03fc3d307f2070c0c5811702ea063c0c981ad06120c0c1838f6d012201fc7b680910a861de424b896b03ba0bb4392827309be103c04b41dd9eda02448b5822908b2025a03fc779239a140c99c807f045228220d6c1ad07f207ac09f81dd04663f7c2428c97116d08ce0d6813f035207741fc81eb07fa025402c8233001204b46478c9705be39f48648ebb21e2443c7e28f99006e02642348242846706b40f58fde83bb0ff41fc830b059a206a0bfc17f18fa05dc1e991e71d3a239c1f48951286e2d9c0f087c3077a0e5459c83cb225a097c3a68dc7132626440ee8ca10eca08cc1119369128e17dc7ac417f82fe0f4c31d8430877f0efc59c874d04c60f248de898b229a0f040f0946b079e08821e0c3bf16720f241e043bf877e0f64b8d43cf87c2518a15cc3c91341085615c848904290f1625084e08733185c0f243378a5a2e3211ec6f3086a27b2041c19d099a0682027c1990326157c0e184ed009e020cbd788b91f263dec76b8b17256d075e19b8c3a80bb0db431781d718d241742f587bf284a50844cd823d07f20fec8b1800f00ba0e6407a80d722fa094c91e89d7032a519437543998c5e199490d81bf00b255ec0c8818d21d238a464980a926ce3b240e68099111a3a0473588df1cf101760da805d243508f6317899b03ae31a482e85eb0f7e5094332924b01ea4f444f5917d153a08d4129840119020dac0cc819307ea41f46cb81c125f611cc02e804f047a181a1b6c00706da0ba41fc83990c5e112c3c59799032612ec0e042e9800e0c5c1b682e9116e0bd618c876b0c5e1e2c30882f485d30db418c80070ed61dec1fd8399242e18bc22594810c225e44ad98077028a058c1a5819d0a06320c28387ad1c5205d480684150dbe1874a39836b07ce3b740e488891116223c915886d1216147c23582e91d9255b40058e67174e53b471c4399800e22da1b6c0070a5e22da1accf8106da222216ec66d05b90d5e3f18fae8507001c3e989af0dda4a746228481102a150402b41db994a4b120c4c82311ce0f4c3dd87c30db2100204ec01b00cf508459c401ba842006c1798b66803709fc04e80670312006c3bd808b153a3134b98418987f6022a00dc27f013a019ca109281001e06240f0839907361dec045905d153a))) (q (ReplayFast.packedGroup 6 0x2a201ac07f00220fec18683f906023814956831106c204d403b84611e5200d472c8361032e40d2066cf2101730de47e7401186020c3413f807f07f2003c1fd8011013e05540558d6d1e423d5c025810b06f23f3c1699711046200c4016869f01720cf41c68ee1026e59c44ac80911ff610ec7f8803d08da05f49a497af1fe63fd472a82ad09c502e61fc83fb2e2200b4018830d060208c4169810b06260c4403f800f06d625643fb80b92cee11047f8803d019a01ac802916f1f021aac3748ee111123fcc0b188772a763fea066c10b009605541cb81d1119223347708877111a04dcb3894df039a510c7768ffb201e16f409e8e96815701fc0aa831306220c04186827f07f2003c1fd833b04820dac3fb80b9072e232c466889d111a07ec9de917f0392075407080ef2e2240b472c80a91b0a06a413b9350813f003c78e8f7b26ce052c19d82412e220dac0ea87f70521004603f83f907f606d48c680111eaa3dec76b86b709fe07548c38f7c8023003c0aa809f067609041b587f7072e232c436889d002207ec0ea9710813f3d5c74b88191dc100460fd93bd002253b4772407f87f601fc73580fd013d002e07081c9111221dc2c38ec90016537a04fc0cd07f63e4c7af80ab1e6206d475180e1013e04ac76493cb27f22194915810f299a2394444812d0ae20734837864713e61fc4836412b87f63d7c0558f31036a3a8c7c98b5320f502ae1fd8f5f1f26052405581bb16963a8a055c3fb1f26052409c8f5f019a0fb41f4807f1cd636bc84181bf015604ac4448877236215c42c3906f09da13f427b90750d9e19341b68a4100ba38aa095c3fb00fe39ac6d78f93025641d484084cd0ac22b1a055d0831f26052483d876f1b16192c2be80aa81fb0644840407f87f63e4c07380b107f2003c1f883e907da033403f80fd039a41d4444888b2456389c0d6827f05163f8c129814502ae01741b68c8e82af09fc1fd877b106e078a0a2c1b525ee3a8a07ec3fb07da0fe40078f9301ce01fc0e6888b1c4e06b41458fe304a609fc1f480fd05d20c6a03fc0cd07da0fec7c980e700fe41d40ab83170302051484141818c8e192c840907b03a61e4477993f91e620a04277415781fa191c0a290830c96420483d81d3090a4d449fc84a91ea209fc63485ee828b06ec0d981b91d463d7c9ce8b4a80ff3e4c03f81bb0372060475140cd87f63e4c1f683f9001e001c0c38e6b01ce07ac0e681c9028a055c9fc939d20f653340d585a10372083403f80cd20e907ae7c98e6b01ce2224445922b1c4e06b413f828b18d241747f1825322fa55b475141adaa1602cc7af8099035e3a8a0c3c00707f63e4c1f683f9001e07747f1818703d606b477941eb839a222c4368341230a0d6c7af81ab1e6102e605c862f0edd077612982a0835b065c840418787f63e4c0c39075210203bc03f8191037606e47af8ea306b23cc20c3c647000e0fec6d783ed030e06a61fc83fb103609b439c4187890a29ac840415d8e6e1cb439284c9076104f68ee93490e1637f4156829d09f104be596823080fb10040048404802f005c577405593b20f8c50c4053a8f25afa027c3e9000e100a011c04f02ee208c4a888e7189a0f4c1f483b50f760c743e187cf065a0cbc1de839504be1cb413d8187027a057445b86170bca149c03e81a9033a134455f81dd136e014c36c83ff00aa0bbc1bb812f035a008c609412f8c36153c09741dd989a0f4c1f48177077a097c47387c3063a1eec4a888230c3213ec0de86d907fe0bbc0d6854f0fce04be547812e835b0ee43f0812f13262a3c455854905462c1c5e58c22835305dc02783e911ce1f0c19683d3072a0ef413d813d189a1eec197872d030e185c03e815d063a0ed44a881971186107445b812f1322244410983b9057e30920c4c3b109a505760bb804f07d2239c3e1832d07a60e541de827b027a061c39b832f0f9e1eec1da8c4d12a205744db81bd09f6106c20e83d3077a1cb445b86170f8a01f4097899112224b54625415d82ee013c1f488e70f860cb41e98395077a09ec0c4813daefe04fc117973d093d04be2cd882480ff420c3268f92809f164c30a82a8804358cc5ad400987a60f6c0108313000e508400483c3009e2fc457f813d16ea46f44c889350c823eac097404f80121904004942100420c4c02780070c320ff417783c30bca079c7e0907b02aa01fc0f08af313fa27e45c8874d105e1f7c12882412696524a03fc0070bca0fe4862831328420c2458583fd20f60fe4177882f067e3c249b28bc8809f0c4c1b6402187ba008403f800928420f0c320804f16522ce458e83db12aa04ec579404f801218ec3209421004201fc1e1804f034a0ee463e83d307b62fc40f08955022f0c84109404f801218ec320802100fe50841e18955009e04bc09e87df022e3ebc1e98bd4827b0f4c5ef412f87a62f3a08bc3d307b62caa027d421004201fc00482ef07b622dc19186410786255431d812f009e045c09d8c5a825f2e4411c8b98822f0f0c4aa8995108a262c8e28991122218ec3208619022e312c1a78c24822f264449a863b0fbe16fc7d78267100101fe00494210786047464783dd07b62cdc5da91bd0c8204ec6324021a84200241fe83c30042323c1e9864107ba315459483db17462f7c19082ef009e255464289911a1a322cb7f88348043) (q (ReplayFast.packedGroup 6 0xa94180807f00160064073801e8033000c00682a500164bec14c82a71aa212947de400b835e0044001800d054a0c0413f807f07f6002c00c801f86f24fc472c40199f02222c713950d06f24fc47ad401180060034152827f00fe1c3c78e8e4101ce07244458e270166543404c8f15035e3a1a006c07f00220064794823b009a3c740068e4101ce00dc387800304a60fe400781c92f5e222c230886d07d2007c8248e86803f3c740d7917d03763c547a689f51d8e058c7a3876f0c9604d4576401987da4fc4001401187da000c9f8807f003208ec124806b00220fb4006800320723964aeb902d003e3a647c080991116389cabb80b503d240a200fc07f003208ec1f682492072575c816807300220034001825307f603d418d81bb07d204a4326836c803300441f6800d00fe000c129801918d241748be870f06f24fc472c90491d310066008804b07da003403f870f0006094c1fc800f06320de49f88e59006e039c7c097af1116118443680771bea3b940b1903108e211d481695d7207100361f68011000601fc1fc800f07f60774006801927e202a400f92450051007e070800700760de48168f81111622344368df51dca085c90b90310c9e007c0d28393053500ee02c870f1e5208ec01d8051042e3d2c7638191067a45bc78a403b9e861d449918f3d0d1e470a006c1dd03764f4400683e90a4e388c1b64029abae0a1200cc00707f20fec9448c19240a085c01490090c1e065c09a88b70dfa3242008c00307f6002a006c0f904a6096405183e90819002e91b9366800701fc1fc83f107f6000c0058d51015601b4038800d1c9e00ec0089367049a0b5c43982d3046202e452080290ece3ef400c846b1f6500ee00583fb07f20fc403f8003015601b4038800d1c9e01840078f7b067600ec6a88fc1015e11c423684671f7a3ecc7dc815d081e131c271401180fe0fe400583fb00220fc400180ab00da01c40068e4f01f211846a8815f0356041c03b809f04b63ef42398fc88023002c1fd83f907e201fc00180ab00da01c40068e4f01f211846a8801126ce093416b887305a608c405c8f79148200a43b38fbd02c600647d6401180160fec1fc83f100fe000c055806d00e2003472780f900c211840078f7b067600eca66815b00ee096c7e480af08d2167c7dc400d9ef60904007833b0516003446583970fee00441d388c6815701fc1fc800f00163dec19d83fb01560d8c19497111efa4d9c0d581b51eaa02b47278b3d05165ba44b640ad81560fec1fc9465001e01fc001800b1ef60d841b183292e224d9c0dc83ed03563d540da8e93015a34847e494cd1efa0c9c1f880cd062e03742cf8fb929861a8c0eb40dd917209bc0d28197180d033607c80ab07f60fe4001800b06c20d8c194971126ce06e41f681b502b65334520833700ed02b60ad825b05be3ef44d680e52c52218c434800d121a393c28f877b148102ae1fc800f00060fc41f4923c801701fc1fc800f00160cec05680ab048205540e4888d119a0e5c3fb83e906d502b6055800b00fe0fe41fd836306c20ca4b8880ad01ba118409a8094815b0fe41fd836306525c44055807f00160904007833b02aa000c1f880cd015a41740e4888b111a227400688cd072e1fdc06e80ef021654e407e867d0d9a06acb008f7516963afa085ce591482096c81c847308de40b481484c92a8903f63fb83792a7219f436696011e9d03be82e8327036a460c07783792a721b347a740ef8fee40e43688aa681bb05540e4888f048200ec8ee9405009a01640da8f28819b0fe41fd9762815b0b6c02c80ab00fe002c120803b02aa0fe41fd836123ba118409a8106815702ac16d83f9001e000c1f883fb07d202b43eb923c815b02ac0da80e701de01fc06680ad1c820de472c40cd9e860de481640ad8156000c9e880a307d203741fc800f07e20fec27695ad0a46149c056923d2d720d8c0ca87cf240d02ae070800307f62cf49528cdd07da02e405580a88173217412682d308aa2902055c1ab00060fb466e83f90dba027e04181a10ac2029c82e8a6a801b2274713833b05160034059400b80160fa41fc82d707f61f5c001800f07e248f201ec3cb03c100d657e81e080173f3c03f815506f2002c790400387d2000a008c00f1ef60cec1e688dd113e00449de81d52e223df2008c33b048207ea005c1ab036a3d5c5a58e9680070c04186827f00fe0fe41fd801100064d9c702809e800700d403f81550022000c0d7805906220c0418683f907e20fec0d9800b007609040558e05015204d4070942b00ed002e0aa8f211d2e400c0058ff30172044470282310d5659c440d818d1fbd00d60088003035e01fc1fc800f07f60d840558f211d2e3c3c77040118356000e1888301061a09fc1fc83fb00220cccb5c836328ca38141b087cf026a01dc01a8143036a06e40018f551ef63df474993bd113648acb148fbd0f2211e42d4400387e20c040088035036a01641fd83f92d720d8409a81430ae206e41b1830d062201dc10a846100fe38149568155019a477401e803b00063fc47ab8e97024211dc7f940cda7ba4a940cb87911fbd00d6180801107f60c341fc8e0526ce0c34188801107f20fec1b0813500ee1184180807f1c0a4ab41b187c9066609fc0aa80cd007600d402683790b1e4d24bd78f431c820384156829d094a) (ReplayFast.packedGroup 6 0xd7c00b406d80da005a0a5ceb7002d05267fc8016828b2e9400b414182e2005a09ec917002d04ee51d80168273196c00b41378cae005a098c699002d04b6182801682571ec400b41298ef64d42090c68d002d04763bd912282371dec63441198ef64172089c99d002d0446b998016821f128c00b410d9742005a085c5cb002d0426bcc801680e301c400b4107aef2005a07ec3ab002d03e6b2b801680bb1dec02e40f5948e005a077d275002d03964d7801681c747a400b40e18baa005a06ec6ed002d035e3718016819f1db400b40cd8ed6005a065c753002d03263a8801681731be400b40b58dee005a059c77b0a8502be29e8016815b14cc00b40ab8a5a005a054c527002d028e2978016813f14dc00b409b8f3e005a04cc79b002d025e3d08016812b31b4875408796be010c5a840838106013e3a083d3009d020e0bb87411046001c1f483d307aa454c011871d077a068413483ff0e4a1cb439b818917161a9203fc3d3077a239c8a482a90b260edc0d194cd1e3101e68a3970b07a61004b988a9d080501ce0b08380807f190401f4071800e285a036c007285901ae003927280c318ac098405d814e29aa02cc25d05d50146003822c8093077c7254047829e559a022c7ed110500fe29f8226807b095c5df4037a25a52444c540178e82005c01b9421059d00ee1ee801e806f2fec61f8017a842005a00cc179053d005e00b8bb500322fbc1f4895107a605dc59b912d079626444c58dc7005231941c4842d193e31ec016c54926d1006600b8bb5078e026c00b8bb5078e00641358b648033005c5da8321166e0ae40b4802d074e006401b8c9f0076319401e82750276021c08e403d802e2ed41908b37057205a4a2d83e12ee900ee59b8017176a2a9c0438275193251344908c1e806f005c5da8321057205a401689912dfe44e4632402d802e2ed41e38828802f00ec01683d9006e319400b8003285900ee0169647154d00de2a3802d2c8e2fbc1ce89bb16ca1f9c1918c43193231e435682c3193d00b659b802d18ca31345f783c904c65d9c191898b28b645341f1911d18162d92016c02d189a2fba016cb3707925d9c4c8854707b6371c74440298a8e524200fc02f080d006600c801f0e82073c553401f8e82073c08980112d8a2ed45f783c70642073c63d8c650fce5b9c31283e107c618645b28f9b04dd00666478bfb116d004649f80031305001ea1080070052006430a80110bca149c45b8003004a00a400c8615000e008c00483130612007c0148527003218549a0876b00120c640168505005e05b423e8bda805f000c200402d8626001c00c80230052185430980110012035c01685e5001e0164705402d8a4e00243a983130612001c18c84c3065646ac2068e4d06d205b4071834d007e1fd2008c0290a4e001c00c80230c2a22dc00483130612000c32086950a96496c711845101ae130c04a840d019606342e1801106d653cc01b80c8803300a41898309000e00ec00c80090c8e14e402e4019807600a41898309000e000c02288b70032179437a881f0ed21004017800f192210bc01680590f2e0dac0d3828504c100660018029000e011445b8019080200b618b8319005e01e200cc0290006571c0168007008a22dc9d8803b06260c2418c81a7007a00bc200837f0032003c26497470eed00f618c861d02da00be29b824b192100b60038029008a4ec401d875306260c2418b8319000600bc0188433093209f404a80470dea00f40d081a7009259341cd8361005a1592024c007116e0c4c1848317000610048ec8c91003e376422a403d80f2100201dc0290626001c00183d3297e0ed4b8588e700920114b0287bb2976042437a40358c2e1bd2014c051007600f401a8061005200b4391897680c3018400388b7006a18dc3214061806a208401e8003080215840c283170d7100d601e80030802001c45b83190c2e0e1c296803d06262d646488c97042e4f4401a403b8076014601e800300a2018429782f480c3001c01e85e500c21bd430b88b706260c64001840100d6033c0e3816d247901ae01e80070bca018437a80658c76185a030c007116e00f418c80030936100431c8617192214b41c34059916e2c6c1e482e080a3003c01ec31300120f4c323836c80771afc42040199bee390c00c8b0a806f15d4585928107ce3b741c883cb20c100d60d881a2805b000c0a6840080530c5c18c800305d6100200fcb0b001e00661e58574802348f47cb400d82f244ccbd480650c15002e01e80348007007c086800d00160fe40d58003054a004409f80d50282094c78f81a306a200643c885a10902175c1158603016e185a00fc00b0006003415281ab231a3c7a008d4cd03390036005800307f20fec008815f003e04040068142803f002c001825300221e440da859f28ed004600581b90ede06ac1f4800307f2003c008801915da190c8c6819d0106182200cc00b03721dbc0da80590006094c03f83f107f20fec1998365026a53349b58fdf116e065c04b864311ea2cf403b82df006e11840578a110235004600581b903560fb41f4800307f21f243e187cf0232556436b819d03ba00a432182e8801b00b4b02400b8022000c00682a5060209fc03f83fb00162cf400c8e4f01be3a4a00cc2a504fe3e0400f888b1c4e02cc04c93f10151002e0088003001a)))) (q (q (ReplayFast.packedGroup 6 0x1dc06a8c8c800b05e431d8004804f02ac056816c803b144402e400b8752002a009c01302ca55f400e80132afa023c013801301c2203c40481652afa1214093814d0bce022c32380fd073e093c12a910f21ca3f1436c866b009a4f1c237940b2e11009e404801302ca12042f3815d03125c8200ed5fb011d004e0b2957d00ea049c00985e51fc2016c9f980150cb2191c0b2961f23b20ccc1ed801d299a0aac0a1819d004e17a4804916700d246149ba401d8c8e00740e0800322ce4e6c045806921fa03b44718094803b06340c8801d1f7a3d0c782870b2545007628a801d1dc63b6c2588103203a393a00ecfb31e024a8c79e4013900e01d4020839d0742203c404816500ea049cabe93e10902031c1ee80130c2603143ad801d016e047c26d94b908320122009c80f101201d430b88210db200e40098003040d00e606383dd0806059403a81271012203c30b88210db255f49cd804b22ce0e740399375029e00e49f0846107da06d4097808b1d9e5e6a063d3e1090211848a8839d0742203c404816500ea049cabe80ff0c2e208403986d9024a4dd406380132f7e07041fb834a818f4e6c081804b22ce053c01c90db0c2e20842f88015267e1804812837b00922cbc063937f1c6a5ebc258916f27ae07d417b8fd2824b50841fe839d027903fe9f0848108c205941ce880f101201d409394212afa12a409280b710fe1b6407f916726fe4dd471a939b029e012c7a88eeb05ee022a092c39d2842066c09e4075a8420494094839d100e01d49f084850f12058406280ff87fa04f203ac39d074205940a984110cca030c0f292cd09aa0ff403a80ff0362067a094c12502ca57ec2f584810f125a141c18163018a1794a10812917e22ce41df801a82c70e0c09281652bf617ac24086b3064e1c0c0b04129818a55f40b285eb09024deca1a9421071616d409493030fb62fe440041298fc259bc400898512fe210c4aa8427118e1a5c61b89270ec21f72092c165024a57ecbcb85e4824b05941d0839d024a121465c80fb0bce079432e83f71ed904960b0839d025250840b2800307fa058c09283012192059e0418ef482530054323915102523bc20b0d57d26b1054e2f08056824b003c4038aec814f16fc3ef8f2d100101fe89f8014805b2f1c016892680fb020c452407b8272190a036c6730ce2349c5898d44802b508400a8c0d00da020c0c1807b07b6219c5488991122201f41f7934f02463d841918213073a30140bc81a880fb219c548899107b63d84191839d003230142a4935d183614fc0d2407b8106060c0368b7d064256e44c5914d00f60f7458282b928d605a450e807f002a01b439f808316fa060c60695b900fa01ec4c5914d07ba2c14a358a1d06420ae40b497750426301203ec3e107da072203dc083030601ec5be406d83760c8c03e8b7d07b601b47b0407fa2720fba03ec01500fe01f41c58107160a0e9c7b0945b14f228740b08c1480ff0f1c1f083ed168e071c9bb4015839e005403f945d030600440b3804102a6029c58283e128b500560e7807f03065b1460281cd00c20fbc2a7801116fa0c84adc89912d52306c0088125002907360e7807f28b90726b198b46838f003c1ee836682ef028c04b4141819a050203fc17707d201fc31582a882cf01040b3803a8213010408441bf800e24fa0ddc083030506d622993a10bcd052e066814a835f1e0c3b187610f3906b634184b4832b007c09592ee82eb2f3c1f18b4e82e7001c20241638bc2203c404860d03c905660be83a300c5054e0b3817c827b48f400740f7885612ca074c0d7032a043205dc163016a04b2059cb672c662fc2054c73f18fa2fc46508c41064619bc3f284d91049029e0c1832116d1023e003809680d33dac0d6808a80bb054c0fe403d8e6a00f2009c1790c2d003607480ed1c9d00061fb800301525084006839d06aa068c00080d10a5206fc5cf8179036d00061aa942102da11e424285232bde082430b8a9702f20c541d98b150f820004101808e801b0fb41f480a907ee0034053852b0a621dbc02b816506e65c8c00780f306d60f1c4528927044640d2006c3f701520034852973101660acc1f4960d0952003c001808b2842004c104805d116e0dac0d788f5051203a405d8e2711163e047e383c72341004e24b83e9284201a42d584ed09d6115c0df817302ea00cc11b923c801b50841d186b5001a03dc0ac87b300d2004c3f6861710fe574207bc6b501f60e62006c3a3074216942508977152e05e400687b90f8206fc093881301ee14d2054c3e1015202ac05180cd015a50841f483ed07ee05b40da816d001e422c30b8c0727da04f491e41b78c2e3f7a0daca9702f21ee43e08005037e01cc1a541af9e3a3d343258f46809b01340258f28835b406404b41a98c761c120d2d3a1235e46da0d1c3f10346000c49f41a387d20fb4001808b013b0274819805f1d19065e20e92c8832b13a404b410b95224c249a74079800e033408540538ef601e200bc053002d008e0118016800f001c00b417b82f6005a0c4c283002d01ae0358016830f0d4c00b41858ef609ba0b3c167002d060610e801682fb06dc00b40d98ef60362031c063002d05c686a8016817f1dec05f40a78ef6029a0b1c2e7002d0016002801682c33ccc00b415d8692005a0add0cd002d0146028801682af) (q (ReplayFast.packedGroup 6 0x27600d8011013a008400d83dd003e0e8c1d08571002602a204ec73f104a2644488899312024e4c1ee8951038e017408592d50246107404e85472c9205e400a819d0a2202c425b87150fce25d204ec73f2726254402e810b024620944c591c507ba027400a80c51e3e05a49b0807280bb01d402e89df009902a62d280d8813b4b144c591c5259e1f14101813500520f1c6e34073813a050a034c01b007201ca033c0d50805017e7bf816e807b19043b886a7007d000e00d87ed00060e740d189d7018a1d6c16493a5033a155c01e405381b60fb400d862f030a178c7b6401b8036019cb62805300be006c029806727265a1c9d1801502d2335c60487af057201a2029c06700a65b140a1805d2d0e4e8c6e78014813b04bc4ef8134803702a403396c50036017e0ea87c4803702a400d806700a6077c132876300be1aec317873f1522466c4c9809d126e429c3c180150a1a29440ec87a506b902a602f86bb00ce18bc00d873f00fa1f843b1882513262644a498937126a02a202fc06700a6006c39f805f00fa017441289931322447c49a91ad124e228c0c385bb2ce63f341c5812907b6007a02fc0530036077c00d805f06461f84033873f13be0f8c9bb83c9017e013c451807500ce014cb6281e700d2016c356854f188601ca05fc2c1003502a610693ac810b049c179814680cf019c004808b07ba014c042838b080a0fb404e40858036019c1e18955132224d4029802114de021402e85c703f90216033801b078625544c88935117a002404583dd07b6014c01081c706d60d14975823f00be063403482b905f23f3408285cf0561019e029802100361cfc007801f00ce0e2c0dd808504fe171c4128c39132224d4537880503fa1aec36383c7036a4e840b24085900e01d41e3805c80cf007c1c5801b00ce2a444c889352d8e0eec02787e1224d019e626801f0716008400d8a91132224d453781eb00b5006e39f817f02a602a41dc80bf029a006c0f083db010a20944c591c500ce0084007803526c2042c0fd80c50f99019e317801f0026061200dc17f02a60f1c0608201001e006c1ee8066818302a41dc80bf029a05fc0a983210e7e51441098020817f5b1401080a9077205fc0a9873f010a07442f288250a8e381c744899081532b7c0bf81530e7e20944c5914d01520fb4313913900ce05a499840a9829a02fc010864102fe054c00d806707ba00ec00783c703c20e6c05493a101e21dc48db81b70c861a9c2c140bf82fe054c39f82010c5602fc00d815d010a16d42ed85d700ce20942a483dd01aa00ec4c8898b001e24448a683c70ad60784091816d12ae5a4c0b480c1033a0ad4099942e818303049e881a30385014e5e883e900a508362da8278816702cc0f041ef83de04d2100c20102a5082621b868f0e6625620dfc007037e025c9f68c908173206c05c8137224a185a016d4210059081ea10850e835f50840d740b3a84202ca0bad42102e902a6a1080a8840750845b141b7a84206da043d421010d0276a10809c806b508401a417fa84205fa100d421077d07f6a1083a483f7508434b402ba84200aa0f9d421067107bea10830e83d7508419a41e9a84208020f3d4210431010ea10804283c7508415b41dfa8421c9a0eed4212065075ea108fa483ab50847b841d3a8423d4a0e8d42103cd073ea108208839b508494041c9a8422c2a0e3d42116550706a1086848377508491e41b5a84224e202ad42100a906c6a108c128353508454241a5a84227f20c8d42115fd0636a108a4c831350845b04187a8422f3a0c1d42118c1059ea108b4e82cb50845c84163a84229c20b0d42114d90576a108b6682a750845f8414da84231f20a3d4211681050ea108bd4827b508450c4135a8422e62097d42116a104b6a108c4a825350845ba4127a8422bca092d42115cd03fea108b2081fb508458e40eda8422cca073d42117c9031ea108c5a816f50845af40afa84231d204ad4211755023ea108c94810b50846204075a8422e12039d421186901a6a108b0e80bb50845e3405ba8423092027d42118750136a108b488097032c067812d030e02bc04d404981ce45fc4458e272b32185a010d42100b650840248c71106a50841d3804b1dea15240108c9d0646010ca2d83db073a2ca415e8c430fce1f9462a974b1915012ea1085490646008462187e70fca315429f8c8a809350840258b2928420124010883515be013416e8c54809722dc89f801500422b7c41a836f0d76012c0098deb152d012e0108835009e012c54b404f883a10acb248014809715141b792c50d7626448949452809322dc027942117bd008645b80110092508402583dd1746008462a805d18e2153c4a88bdf078e371c744939311aa059c9cc8b5a80bb50844108ba3009605042508c2916b618b44038bde80430084025875902825d44a108ba317be508439f89df04222d6a010d4211746012c0a0873f004250846388015106a0c94645866f0fca212c4a88bde804350845d1895126a62f7c0b380208097020ca108ba3165205045ef804b28d6236c122404ba8422f7c5d18b290096050439f8ef51816051a025c04b0fd61b84042954e80975084025805b81062f7a025d42119162ca4a108ba318aa012c9b4804d93225d9a025c54710690126a108c8480730e741ed820f0d5a082c1b086f3026a) (ReplayFast.packedGroup 6 0xcc01bc30b003d00ce0018007005a025c40d954b165a05f4017c3ed04625212016c00302fa0fb40dc802baf1a5212011c003000e035c086809709da048200ec00300420074ae4841d01ca008c72b805a8047123c3a58da701ee06c200ec9010179006e00181bb002a1aec06b81e303820dbc04a80c7014a023a00cc003019e032c025809f01e90026001802306f9000e40380a900060024082400381520064004873f0036152400e8021008200ac00183a704c60c8c1e4976728b6211c4c8898b00aa453403083af009e05a40368e888007006c00c80a90086002439f8003003e0f0c1e9882d009a04a44c88d0d0059000e017801d0042006c02080a90012000c39f83c307a60ff4416812903ba364c4c5802900c2061a017c38b003a008400d804101520024001873f100e06ec0e3812903ba31bc81f8123023a069a015c0a90012000c39f8125024e277c4038190803b007400c85491522264c4808991015217c40048003003600ac0a38087005e4da4a6280be80570064054804300121cfc0158083009900ae3b1801d00321524548898b238a26444888993126e240405480030e7e006c3e9802f298a00ac3c397b3002a5b3420e92d50ad216d4324911b0e2a00cc3ed87ed12ea0c7c0b240339026006a015c0a90012000c00d808505e63d14015402f80361f4c00c95a71b2a065c00a401d9522264400c8549015217c4001801b003a049c0f486e100574da4076401d8d762a444c98937132200642a480a90be2002400d8ac5028e021c370936903110066004800300360074b62817900560e741ed80190346100c08d81190202179c0de90cf05f500ae00e913f006626444888993005e00ac00e96c5100e0084004873f002a013401b8039a5ae035201bc73f100e002402e40338006201c0dd8954805f24dc00e96c50042006c019802f0d761b8403f80090e7e076c43a8763031100ce551801c805f006c3e9802b1026004c40a402b95be007600e8c4d005604d200ec009025e050c1f1801c8057002439f8333010601ca00ec0030066050a004c01b003a018400e802f00120fb406d864100be071200ec05300422f44001802b03761cfc415898b238a4534bd8801d02d200e49b0813502864cac07f401daf6200845e88003005606ec39f882b003a04f40b181a5022e06a200ec04517a2000c01581bb0e7e0084415899311562654422802f00120fb4459825f2f625d2401e921105c6086c06d8f7f1b4a200c4c5914d238a264445e801d02c2061c0b2812d00720c840b5803f006e3bdc6de911b01d6222201bc02b02ca2f440c38321000606ec00d834703f2031c3e996772ba900765e88003005606ec39f80211056264c4558995108a00bc00483ed1166097c908898b238a007409a85fb22de042c03a401d805e00241f688b304be00845e88003005606ec39f882b1316471400e81430a9e47ac38a8036803b1cfc010882b132622ac4ca88452422264445e893d064200740fa80490b820942024c73f0a2e3bac9a4815518dd0116017800907da22cc39b8da52e9200845e88003005606ec39f801b0caa14342888b87002a2bdc1b8401d80421cfc415898b229a4cac4ca8845132222f44c988ab052a4bac3e880b102a2048c0cf80490caa194c992801c807f07c4449403d824e064407e811701fd00e60dd80fd030e4cac0b2402f80562f4400181bb001d00ae00d839d07b600bc01540339b1e03fa015c01b073a0f6c9b64003805600f400d87ed07ba0e7415e803913ae2c54320822f00661bac2ee85df00ce127c0d580032e4100f61ee801b00560e7415e803913ae4e4c5488993223e02740b380c72c62060c58a82c7006500ae9c98951013a1cfc06a804507ba00ac18882b51d864e4c4a8873f00361fb44bb8073008601343e98759040a0aec39a8271023e087c198837a805701149c98a911322254404e873f005600f489f8073007e013c04e89511522264439f9393008a00ac01e913f00e600fc00d8043009a082c21c80770fa6264c88f83dd0de204fc5ec8eab245218f435d82090246081c99a81ed0fa100fe00d8187025200fc016403d808a036401e939300422a444c9890112a20f7439f80150a2201a4078804c80d3036401080150a224e4c5488993126e4644480809d07ba09fc39f801b04161d64192823101820bbc76182b523fe0aec10283e104be01a435d877f048e336420e84b52b9212cc06f8491116a0b440eb897703e501a60d7814d0f05011606c803d272600845488993126e24044a8873f003602c406280150a2212d452d841d08561aec66c804c8057006c1d080d9007a4e4c02b845304622c540108a91132624dc480895107ba1cfc01580150a2203041778375056a01341028759047a1bcc66c81ff008a5a7430b81ce8057006c9c989510e7e1d6c89f86b50872125c26e804d008600aa01ed393007a01a44a881058e7e0172027c10502cd013604a80e713be02da01ec09d00364c844c9911f026600549a9805b009a58c401e804e826704cc3b19393009905363b1939302cd04ce06c80210396027439f81db0d76013c9d0805a820b277c0b240f18cda10ac1ba80f7096a0bbc38c87110959036600d8011013a0f7439f8061100e5c6c06ac165030e059c0ba96328183006cbd98fcb0ec61d8435d80bf9e8a0622054c0110035))) (q (ReplayFast.packedGroup 5 0x2b400581930332066c753943301020b8c11a8255011600340e48efd1f52053cbd6400d811600348688ca3153201540e6800f1dc20a1c71e400f926a244477b806f084a570a005c003000e10140028009015a143407180150e9600041e1801107b620b44c9890107a60f74066800b2866221c04082e30132095406490010116432481a910f03920b1414381ad016d002e00180070012038c00a874b00020f0c416898b1d4e062c0c787ff1f8a385c7868f4b2816040c277901d0052011a004c003000e001400083d307ba0f0c00880210012022406897bb0262056c0cd8bd7192100260018007019a026c6d28405012e09740a580c907160164443802501e607340538174800b000c00380110122024c1c78003000e0334055809708fa04ec00b40018006007c00c8013000e100c0718011000a0024319912f03560002004c641036d0016001801f00320044013800701c6005401a800f258a264449a8009000600841b583c705c2001400540198006004c00380e30042324403286428027000c00381950023000c00d83a100460fdc0088139015a1bc400940118006006c008801d074600640678007004206fc04b81490c2e18cc05d40238006006c00883a1000e008c0b8801d80060e8c00380d300ae02ac03140118006006c0088021003a06fc01583f7005a03ec0f2402d8006006c1fb8083074600840088007180e003c0d98141034220c40bd81ba8057000c041801b07460e84010801d037e04dc00a874b0022001c2018107078600c4015802f000603940a2847f1d6100ae001800708060084050801d8006006c010802d003a004c03d8003000e00aa00ec0030106006c1d083a30022001c3f681410066043c2c680c3003900ce0018097022204dc4bb8616805b006c01680318616004a016c003000e038c001802d00360fdc0cd83dd0786020c00880070042005401897bb02b100c6001803301ca051401893e880671d2c017c82d132224443a581c100720132016c0030036066c04183a10746004400387ed0282163400ec00301c204dc04b813b030202d4406843f1c3e49b200dc003000e007400d802b8006038c032401b80060074010801f0326066400d830b0c8648a405c401b8006007400f83c30076020c00880070056038c00d402b80060444628963b01c6185a00dc00301ba166c416801b132100760018021005a007405a80d7003e301c157815f0056000c1f6817c803b206c01b8003005a206c003811118a2181400f817d003a04ac2f3815f165a00ba00ec00307a60f0c00380970a1a01ac089873b105a00544c583ed229a00740e9402d8006001c074802d1036) (q (ReplayFast.packedGroup 3 0x2618f87e70012567c07f800b8a9e4552004cd030321001600080030012001403c80148013000c0848000800b0004001874b0146033435d8333000e485c07c80ef027616d49f68721019205cc00f83e107860f4c413883b0006000405180cd06660ee431487d9224214044c9859d1abe0c745f1808d03ed00060018001000a0fdc00380e3002a0f0c1ed83d307ba000c003808b07c21d2c0108011105a264449a88c500120fb46c7807d05e202cc09481c71f560e4408a87810faa13bc7c9400987c20fb40c88125038e4dda002c003000a001c07180150e9600041e1802100220f6c416899107a60f74202838b0012) (ReplayFast.packedGroup 2 0x1000e002400280032d8a03bc06481ee8013001c00080031b62055c1ed921700e20142003c003000d00160018001000a001c0bb40058002000c00380ef0192028c06680f9000a5b1435d8333242e4fb40b9801f07c20f0c1e987e7063e0024057800b01cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38990 : (runProg 6 (evenMask 217) (s38990,get4 s38990 0) p38990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h63 h64 h78 h79 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s38990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3075 u58 58) u64 64),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z892,Z4374,Z892,Z892⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5677,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2322,(R Z6674 u46 46),Z2322,Z2322⟩⟩,⟨⟨(R u68 Z164 68),Z3441,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1077,Z4638,Z1077,Z1077⟩,⟨(R u68 Z1859 68),Z5839,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2573,(R (R Z6883 u64 64) u128 128),Z2573,Z2573⟩⟩,⟨⟨Z387,Z3675,(R Z7843 u46 46),Z387⟩,⟨(R u96 Z1210 96),Z5129,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2024 103),Z6182,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2716,(R (R Z7151 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u79 Z637 79),Z3860,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u27 Z1359 27),(R Z5375 u106 106),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨Z2878,(R Z7427 u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u117 Z3148 117) 121),(R Z7601 u46 46),(R u65 Z25 65)⟩,⟨(R u27 Z926 27),Z4480,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1718,(R Z5706 u63 63),Z1718,Z1718⟩,⟨Z2428,(R (R Z6706 u64 64) u128 128),Z2428,Z2428⟩⟩,⟨⟨(R u1 Z193 1),Z3493,Z7757,(R u1 Z193 1)⟩,⟨Z1110,(R Z4670 u63 63),Z1110,Z1110⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5867 u63 63),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2621,Z6984,Z2621,Z2621⟩⟩,⟨⟨Z436,Z3727,Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5171 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,Z6270,Z2056,Z2056⟩,⟨(R u117 Z2739 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4126,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 Z1438 96),Z5400,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2225,Z6502,Z2225,Z2225⟩,⟨(R Z2910 u128 128),(R Z7455 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3327,(R (R Z7651 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4569 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1763 u106 106),(R (R Z5787 u63 63) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R (R Z6763 u64 64) u128 128),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩⟩,⟨⟨(R u78 Z268 78),Z3570,(R Z7787 u46 46),(R u78 Z268 78)⟩,⟨Z1129,Z4694,Z1129,Z1129⟩,⟨Z1957,(R Z6014 u46 46),Z1957,Z1957⟩,⟨Z2669,(R Z7038 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z532 79),Z3763,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1305,(R Z5207 u63 63),Z1305,Z1305⟩,⟨Z2076,(R Z6329 u80 80),Z2076,Z2076⟩,⟨(R u53 Z2756 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4190,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1499,(R Z5544 u106 106),Z1499,Z1499⟩,⟨Z2249,Z6557,Z2249,Z2249⟩,⟨(R u121 Z2937 121),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3382,Z7694,(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),Z4603,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R Z5810 u63 63),Z1818,Z1818⟩,⟨(R Z2502 u80 80),(R Z6825 u46 46),(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u4 Z339 4),Z3606,(R (R Z7811 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1172,Z5067,Z1172,Z1172⟩,⟨Z1976,(R Z6110 u80 80),Z1976,Z1976⟩,⟨Z2694,(R (R Z7094 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z586 68),Z3805,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1335,(R Z5306 u63 63),Z1335,Z1335⟩,⟨Z2138,Z6378,Z2138,Z2138⟩,⟨(R u53 Z2807 53),(R Z7358 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4275 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,⟨Z2285,(R (R Z6628 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7520,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3088,Z7576,(R u1 Z11 1)⟩,⟨Z901,Z4398,Z901,Z901⟩,⟨Z1659,Z5689,Z1659,Z1659⟩,⟨Z2345,(R (R Z6686 u64 64) u128 128),Z2345,Z2345⟩⟩,⟨⟨(R u68 Z168 68),Z3469,Z7736,(R u68 Z168 68)⟩,⟨Z1090,Z4651,Z1090,Z1090⟩,⟨(R u68 Z1864 68),Z5844,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2585 u58 58),(R Z6928 u46 46),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z396 1),Z3691,(R (R Z7848 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u96 Z1217 96),(R Z5150 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2028 103),Z6210,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2722 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3868,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u27 Z1367 27),Z5383,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2208,Z6454,Z2208,Z2208⟩,⟨(R Z2884 u64 64),(R Z7434 u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7611 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z956,Z4493,Z956,Z956⟩,⟨Z1726,(R Z5768 u106 106),Z1726,Z1726⟩,⟨(R u103 Z2432 103),(R Z6716 u80 80),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u65 Z208 65),Z3530,(R (R Z7762 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1116,Z4674,Z1116,Z1116⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨Z2639,(R (R Z7000 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R Z461 u14 14),Z3735,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5177 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2060 103),(R Z6278 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2743 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z742 79),Z4155,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1450,Z5405,Z1450,Z1450⟩,⟨Z2236,Z6522,Z2236,Z2236⟩,⟨(R u57 Z2922 57),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,Z7665,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4585 u63 63) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1788 u39 39),Z5792,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2459,(R Z6781 u80 80),Z2459,Z2459⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3581,(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z303 u15 15) u39 39)⟩,⟨Z1137,(R Z4705 u63 63),Z1137,Z1137⟩,⟨Z1963,(R (R Z6026 u64 64) u128 128),Z1963,Z1963⟩,⟨Z2678,(R (R Z7067 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z551 4),Z3780,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1315,(R (R Z5276 u63 63) u106 106),Z1315,Z1315⟩,⟨(R u57 Z2089 57),(R Z6338 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2760 53),(R Z7287 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4220,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u62 Z1509 62),Z5552,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2256,(R (R Z6566 u64 64) u128 128),Z2256,Z2256⟩,⟨(R u121 Z2941 121),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3390,(R (R Z7704 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),Z4610,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),Z5817,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6835 u46 46),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3627,Z7821,(R u4 Z346 4)⟩,⟨Z1179,(R Z5078 u106 106),Z1179,Z1179⟩,⟨(R u103 Z2008 103),Z6126,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2700,Z7119,Z2700,Z2700⟩⟩,⟨⟨Z599,Z3827,Z599,Z599⟩,⟨Z1339,Z5328,Z1339,Z1339⟩,⟨(R (R Z2157 u46 46) u58 58),Z6394,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2834 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z854 65),Z4290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5578,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R Z2291 u106 106),Z6642,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3026 121),(R Z7527 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3098,(R Z7584 u46 46),(R u1 Z15 1)⟩,⟨Z911,Z4403,Z911,Z911⟩,⟨(R u65 Z1692 65),Z5694,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2378 78),(R Z6692 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R u68 Z172 68),Z3475,Z7742,(R u68 Z172 68)⟩,⟨Z1099,Z4656,Z1099,Z1099⟩,⟨(R u53 Z1881 53),(R Z5851 u63 63),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2605,(R (R Z6942 u46 46) u80 80),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z418 65),Z3710,(R (R Z7852 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),Z5157,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2044,Z6226,Z2044,Z2044⟩,⟨(R u53 Z2728 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3876,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u27 Z1398 27),(R Z5389 u63 63),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2216,Z6474,Z2216,Z2216⟩,⟨Z2897,(R Z7441 u80 80),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3259 u128 128),(R (R Z7626 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R Z4512 u63 63),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1736,(R Z5775 u106 106),Z1736,Z1736⟩,⟨(R u79 Z2437 79),Z6732,(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨Z228,Z3538,(R (R Z7768 u64 64) u128 128),Z228⟩,⟨Z1121,Z4680,Z1121,Z1121⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨Z2660,(R Z7018 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z467 78),Z3741,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1282 u91 91),(R Z5182 u63 63),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u103 Z2065 103),(R Z6298 u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2748 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z746 79),Z4169,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1473 u61 61),(R Z5411 u63 63),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2240,Z6533,Z2240,Z2240⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7466 u80 80),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3357,(R Z7674 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4589,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z1796 103),Z5798,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6796,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3586,(R Z7799 u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1155,Z4710,Z1155,Z1155⟩,⟨Z1968,Z6054,Z1968,Z1968⟩,⟨Z2683,(R Z7072 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z560 4),Z3787,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1322,(R Z5291 u63 63),Z1322,Z1322⟩,⟨(R u57 Z2100 57),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2780 117),(R Z7295 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4234,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1528 96),Z5559,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2264,Z6582,Z2264,Z2264⟩,⟨(R u121 Z2945 121),Z7501,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3417,Z7718,(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z4619 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R Z5822 u63 63),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6855 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3641,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1185,Z5083,Z1185,Z1185⟩,⟨(R u103 Z2012 103),Z6146,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2705,Z7126,Z2705,Z2705⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3833,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u27 Z1344 27),Z5336,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7392 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z869,Z4294,Z869,Z869⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5585 u63 63),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2295,Z6654,Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R (R Z7545 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3102,Z7589,(R u65 Z21 65)⟩,⟨Z916,(R Z4419 u63 63),Z916,Z916⟩,⟨(R u65 Z1703 65),Z5699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z176 1),Z3485,(R (R Z7753 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1103,Z4662,Z1103,Z1103⟩,⟨(R u117 Z1903 117),(R Z5859 u63 63),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2609,(R (R Z6970 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z427 65),Z3718,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1228 96),Z5161,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2050,Z6242,Z2050,Z2050⟩,⟨(R u53 Z2735 53),(R Z7197 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3881,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1431 96),(R Z5396 u63 63),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2221,(R (R Z6489 u64 64) u128 128),Z2221,Z2221⟩,⟨(R Z2906 u128 128),(R Z7448 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3317,(R (R Z7632 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4563 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1750,(R Z5780 u106 106),Z1750,Z1750⟩,⟨(R u103 Z2441 103),Z6740,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R Z253 u14 14),Z3550,Z7782,(R Z253 u14 14)⟩,⟨Z1125,(R Z4690 u63 63),Z1125,Z1125⟩,⟨(R Z1949 u46 46),Z6000,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2665,(R (R Z7030 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z493,Z3758,Z493,Z493⟩,⟨Z1296,(R Z5191 u63 63),Z1296,Z1296⟩,⟨Z2070,(R Z6310 u80 80),Z2070,Z2070⟩,⟨(R u117 Z2752 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4185 u63 63),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1495,Z5523,Z1495,Z1495⟩,⟨Z2244,Z6546,Z2244,Z2244⟩,⟨(R u121 Z2933 121),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3375,(R (R Z7686 u64 64) u128 128),(R u4 Z143 4)⟩,⟨(R u68 Z1013 68),Z4593,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1803 103),Z5803,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2481,(R (R Z6817 u64 64) u128 128),Z2481,Z2481⟩⟩,⟨⟨(R u103 Z323 103),Z3595,Z7806,(R u103 Z323 103)⟩,⟨Z1161,(R Z4720 u63 63),Z1161,Z1161⟩,⟨Z1972,Z6082,Z1972,Z1972⟩,⟨Z2690,Z7086,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z566 4),Z3797,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1329,Z5295,Z1329,Z1329⟩,⟨(R u121 Z2125 121),Z6362,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2786 117),Z7322,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4251 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1537 96),Z5567,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2274,(R (R Z6600 u64 64) u128 128),Z2274,Z2274⟩,⟨(R (R Z2998 u106 106) u126 126),Z7512,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3424,Z7724,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),Z4624,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5832,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3647,(R (R Z7836 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1198,Z5109,Z1198,Z1198⟩,⟨(R u103 Z2018 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2710,(R (R Z7136 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3840,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u27 Z1349 27),Z5359,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2194,Z6426,Z2194,Z2194⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7401 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z882,(R Z4309 u63 63),Z882,Z882⟩,⟨(R u96 Z1634 96),Z5673,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6669 u64 64) u128 128),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3060,Z7558,Z3060,Z3060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3076 u58 58),(R (R Z7565 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z895,(R Z4382 u106 106),Z895,Z895⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5679 u63 63),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2325,Z6678,Z2325,Z2325⟩⟩,⟨⟨(R u68 Z165 68),Z3443,(R (R Z7731 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1082,(R Z4646 u63 63),Z1082,Z1082⟩,⟨(R u68 Z1860 68),Z5840,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2576,(R (R Z6900 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z389 1),Z3677,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),Z5131,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2025 103),Z6186,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2717,(R (R Z7157 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u79 Z638 79),Z3861,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u27 Z1363 27),(R Z5379 u106 106),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2202,(R (R Z6446 u64 64) u128 128),Z2202,Z2202⟩,⟨(R Z2880 u64 64),(R Z7428 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u117 Z3149 117) 121),Z7602,(R u65 Z26 65)⟩,⟨(R u27 Z935 27),Z4485,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1720,(R Z5755 u106 106),Z1720,Z1720⟩,⟨(R u103 Z2429 103),(R (R Z6708 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u65 Z202 65),Z3495,(R (R Z7758 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1113,(R Z4671 u63 63),Z1113,Z1113⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5870 u63 63),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2623,(R (R Z6991 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z440,Z3729,Z440,Z440⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5173,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u103 Z2057 103),Z6273,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2740 117),Z7220,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4134,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1439 96),(R Z5402 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2230,Z6506,Z2230,Z2230⟩,⟨(R Z2911 u128 128),(R Z7456 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3331,(R (R Z7659 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4570 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1764 u106 106),Z5789,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u79 Z2446 79),Z6767,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u78 Z269 78),Z3574,Z7788,(R u78 Z269 78)⟩,⟨Z1131,Z4696,Z1131,Z1131⟩,⟨Z1959,Z6018,Z1959,Z1959⟩,⟨Z2671,Z7042,Z2671,Z2671⟩⟩,⟨⟨(R Z543 u91 91),Z3775,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1310 u58 58),(R Z5234 u63 63),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2082,(R Z6330 u80 80),Z2082,Z2082⟩,⟨(R u53 Z2757 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4198,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1500,(R Z5547 u106 106),Z1500,Z1500⟩,⟨Z2252,Z6558,Z2252,Z2252⟩,⟨(R u121 Z2938 121),(R (R Z7483 u46 46) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3384,(R (R Z7696 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u53 Z1032 53),Z4604,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z5811,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6828 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3613,(R Z7812 u46 46),(R u4 Z340 4)⟩,⟨Z1176,Z5068,Z1176,Z1176⟩,⟨(R u103 Z2004 103),Z6114,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2697,Z7097,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z587 68),Z3806,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1336,Z5307,Z1336,Z1336⟩,⟨Z2140,Z6382,Z2140,Z2140⟩,⟨(R u53 Z2810 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z845 65),Z4279,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u27 Z1564 27),Z5574,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2287,Z6630,Z2287,Z2287⟩,⟨(R u57 Z3013 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3092,(R (R Z7577 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z903,Z4400,Z903,Z903⟩,⟨(R u1 Z1663 1),Z5690,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2346,(R (R Z6688 u64 64) u128 128),Z2346,Z2346⟩⟩,⟨⟨(R u68 Z169 68),Z3470,(R Z7737 u46 46),(R u68 Z169 68)⟩,⟨Z1093,Z4652,Z1093,Z1093⟩,⟨Z1865,(R Z5846 u63 63),Z1865,Z1865⟩,⟨Z2598,(R (R Z6931 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z398 1),Z3692,(R Z7849 u46 46),(R u1 Z398 1)⟩,⟨Z1218,(R Z5151 u106 106),Z1218,Z1218⟩,⟨(R u103 Z2029 103),Z6214,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2724 53),(R Z7168 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3873,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1394,Z5385,Z1394,Z1394⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,⟨(R Z2885 u64 64),(R Z7438 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7617 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z4509 u63 63),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1729,(R Z5771 u106 106),Z1729,Z1729⟩,⟨(R u79 Z2434 79),Z6719,(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3531,(R Z7763 u46 46),(R u65 Z212 65)⟩,⟨Z1117,Z4676,Z1117,Z1117⟩,⟨Z1925,Z5966,Z1925,Z1925⟩,⟨Z2649,(R Z7005 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R Z462 u14 14),Z3737,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),Z5178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2061 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2744 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z743 79),Z4161,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1461,(R Z5407 u63 63),Z1461,Z1461⟩,⟨Z2237,Z6526,Z2237,Z2237⟩,⟨(R u57 Z2926 57),(R Z7461 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3352,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4586 u63 63) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,(R Z5795 u63 63),Z1789,Z1789⟩,⟨Z2461,(R Z6787 u80 80),Z2461,Z2461⟩⟩,⟨⟨(R Z304 u39 39),Z3582,(R (R Z7795 u64 64) u128 128),(R Z304 u39 39)⟩,⟨Z1138,(R Z4706 u63 63),Z1138,Z1138⟩,⟨Z1964,(R (R Z6028 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2679,(R Z7068 u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z554 4),Z3782,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1316,Z5277,Z1316,Z1316⟩,⟨(R u57 Z2091 57),(R Z6342 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4222,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u62 Z1518 62),Z5554,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2258,(R (R Z6568 u64 64) u128 128),Z2258,Z2258⟩,⟨(R u121 Z2942 121),Z7490,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3412,(R Z7708 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),Z4611,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),Z5818,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2507,(R (R Z6838 u64 64) u128 128),Z2507,Z2507⟩⟩,⟨⟨(R u4 Z347 4),Z3633,(R (R Z7822 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1180,Z5079,Z1180,Z1180⟩,⟨(R u103 Z2009 103),Z6130,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2701,Z7122,Z2701,Z2701⟩⟩,⟨⟨Z618,Z3828,Z618,Z618⟩,⟨Z1340,(R Z5330 u106 106),Z1340,Z1340⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6398 u64 64) u128 128),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7387 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z859,Z4291,Z859,Z859⟩,⟨(R u96 Z1583 96),(R Z5580 u63 63),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2292 u106 106),Z6646,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3027 121),(R (R Z7530 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3099 u128 128),Z7586,(R u1 Z16 1)⟩,⟨Z913,Z4406,Z913,Z913⟩,⟨(R u65 Z1694 65),Z5695,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u78 Z2383 78),(R Z6693 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u68 Z173 68),Z3477,(R Z7744 u46 46),(R u68 Z173 68)⟩,⟨Z1100,Z4657,Z1100,Z1100⟩,⟨(R u53 Z1888 53),Z5854,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2606,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z421 65),Z3712,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1223 96),Z5158,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2045,(R (R Z6230 u64 64) u128 128),Z2045,Z2045⟩,⟨(R u53 Z2729 53),(R Z7184 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3877,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u27 Z1403 27),Z5390,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2217,(R Z6477 u46 46),Z2217,Z2217⟩,⟨Z2898,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3260 u128 128),(R Z7627 u46 46),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z4555 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1739,(R Z5776 u106 106),Z1739,Z1739⟩,⟨(R u103 Z2438 103),(R Z6733 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R Z249 u14 14),Z3540,(R Z7772 u46 46),(R Z249 u14 14)⟩,⟨Z1122,Z4682,Z1122,Z1122⟩,⟨(R Z1945 u46 46),Z5982,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2661,(R (R Z7021 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z472 78),Z3750,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,(R Z5186 u63 63),Z1288,Z1288⟩,⟨(R u103 Z2066 103),(R Z6302 u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2749 117),(R Z7253 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z747 79),Z4170,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1479,Z5412,Z1479,Z1479⟩,⟨Z2241,Z6534,Z2241,Z2241⟩,⟨(R u121 Z2930 121),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3359,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4590,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1797 103),Z5799,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6800,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u103 Z317 103),Z3589,Z7801,(R u103 Z317 103)⟩,⟨Z1156,Z4712,Z1156,Z1156⟩,⟨Z1969,Z6062,Z1969,Z1969⟩,⟨Z2684,(R Z7077 u80 80),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z561 4),Z3789,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1325,Z5292,Z1325,Z1325⟩,⟨(R u57 Z2102 57),Z6350,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2782 117),(R (R Z7303 u46 46) u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4238,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5561,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2267,(R Z6585 u46 46),Z2267,Z2267⟩,⟨(R u121 Z2974 121),Z7506,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3418,Z7720,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4620 u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z5824,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6859 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3642,(R (R Z7831 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1186,(R Z5087 u63 63),Z1186,Z1186⟩,⟨(R u103 Z2013 103),Z6150,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2706,(R (R Z7127 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3835,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u27 Z1346 27),Z5337,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2190,Z6410,Z2190,Z2190⟩,⟨(R u117 Z2845 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z873,Z4298,Z873,Z873⟩,⟨(R u79 Z1593 79),(R Z5663 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2308,(R Z6658 u46 46),Z2308,Z2308⟩,⟨(R u121 Z3039 121),(R (R Z7551 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3103 u128 128),Z7592,(R u65 Z22 65)⟩,⟨Z917,(R Z4420 u63 63),Z917,Z917⟩,⟨Z1706,(R Z5701 u63 63),Z1706,Z1706⟩,⟨Z2402,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2402,Z2402⟩⟩,⟨⟨(R u1 Z180 1),Z3488,Z7754,(R u1 Z180 1)⟩,⟨Z1104,Z4663,Z1104,Z1104⟩,⟨(R u117 Z1905 117),(R Z5861 u63 63),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2610,Z6976,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z428 65),Z3719,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1231,Z5162,Z1231,Z1231⟩,⟨(R Z2052 u39 39),Z6246,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7198 u46 46) u80 80),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z698 78),Z3954,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1432 96),Z5397,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2222,(R (R Z6490 u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z2907 u128 128),(R (R Z7449 u46 46) u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3319,Z7641,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4564 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),(R (R Z5782 u63 63) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6744 u46 46),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩⟩,⟨⟨(R Z254 u14 14),Z3563,(R Z7783 u46 46),(R Z254 u14 14)⟩,⟨Z1126,(R Z4691 u63 63),Z1126,Z1126⟩,⟨(R Z1950 u46 46),Z6002,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2666,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z515 u15 15),Z3759,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1299,Z5202,Z1299,Z1299⟩,⟨Z2071,(R Z6318 u80 80),Z2071,Z2071⟩,⟨Z2753,(R Z7268 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z751 79),(R Z4186 u63 63),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1496,Z5525,Z1496,Z1496⟩,⟨Z2245,Z6550,Z2245,Z2245⟩,⟨(R u121 Z2934 121),(R (R Z7475 u46 46) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3376,(R (R Z7687 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),Z4599,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1805,(R Z5806 u63 63),Z1805,Z1805⟩,⟨Z2482,Z6821,Z2482,Z2482⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3596,(R (R Z7807 u64 64) u128 128),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1163,(R Z4726 u63 63),Z1163,Z1163⟩,⟨Z1973,(R (R Z6098 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2691,Z7087,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z574 68),Z3799,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1330,(R Z5297 u63 63),Z1330,Z1330⟩,⟨(R u121 Z2126 121),Z6366,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2789 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4252 u63 63),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5568,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2275,Z6606,Z2275,Z2275⟩,⟨Z2999,Z7513,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3425,(R (R Z7726 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z4629,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z5834 u63 63),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3649,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z5110,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2021 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2713,(R Z7141 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R u78 Z631 78),Z3854,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u27 Z1352 27),Z5360,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2195,Z6430,Z2195,Z2195⟩,⟨Z2859,(R (R (R Z7410 u64 64) u80 80) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z885,(R Z4310 u63 63),Z885,Z885⟩,⟨(R u96 Z1637 96),Z5674,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6670 u64 64) u128 128),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3072,(R (R Z7560 u64 64) u128 128),Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3078 u58 58) u64 64),(R (R Z7566 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z897,Z4390,Z897,Z897⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5686 u63 63),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2342,Z6682,Z2342,Z2342⟩⟩,⟨⟨(R u68 Z166 68),Z3445,(R (R Z7732 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1087,(R Z4647 u63 63),Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R Z5842 u63 63),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2581 u58 58),(R Z6913 u46 46),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3689,Z7846,(R u1 Z392 1)⟩,⟨Z1215,(R Z5137 u63 63),Z1215,Z1215⟩,⟨(R u103 Z2026 103),Z6194,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2718,(R (R Z7162 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u79 Z640 79),Z3862,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u27 Z1364 27),(R (R Z5381 u63 63) u106 106),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2206,(R (R Z6448 u64 64) u128 128),Z2206,Z2206⟩,⟨(R Z2881 u64 64),(R (R Z7430 u46 46) u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7603,(R u65 Z27 65)⟩,⟨Z940,Z4488,Z940,Z940⟩,⟨Z1723,(R (R Z5760 u63 63) u106 106),Z1723,Z1723⟩,⟨Z2430,(R (R Z6710 u64 64) u128 128),Z2430,Z2430⟩⟩,⟨⟨(R u65 Z206 65),Z3501,(R Z7759 u46 46),(R u65 Z206 65)⟩,⟨Z1114,(R Z4672 u63 63),Z1114,Z1114⟩,⟨(R u117 Z1914 117),Z5954,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2634,Z6993,Z2634,Z2634⟩⟩,⟨⟨Z450,Z3732,Z450,Z450⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5174,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u103 Z2058 103),Z6274,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2741 117),(R Z7223 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z703 78),Z4135,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1444 u91 91),Z5403,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2233,Z6510,Z2233,Z2233⟩,⟨(R u57 Z2920 57),(R (R Z7457 u46 46) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,Z7660,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4578 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,Z5790,Z1765,Z1765⟩,⟨(R u103 (R u79 Z2447 79) 103),(R (R Z6778 u64 64) u128 128),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩⟩,⟨⟨(R u78 Z274 78),Z3575,(R (R Z7790 u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1134,Z4697,Z1134,Z1134⟩,⟨Z1961,Z6022,Z1961,Z1961⟩,⟨Z2673,(R Z7049 u46 46),Z2673,Z2673⟩⟩,⟨⟨Z546,Z3776,Z546,Z546⟩,⟨(R Z1311 u58 58),Z5249,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2083,(R (R Z6333 u46 46) u80 80),Z2083,Z2083⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7283 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4214 u106 106),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1505,(R Z5548 u106 106),Z1505,Z1505⟩,⟨Z2253,Z6562,Z2253,Z2253⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3385,Z7700,(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),Z4606,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),(R Z5813 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6829,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3620,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1177,Z5069,Z1177,Z1177⟩,⟨(R u103 Z2005 103),Z6118,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2698,(R (R Z7106 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z592 68),Z3823,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1337,(R Z5309 u63 63),Z1337,Z1337⟩,⟨Z2145,(R Z6386 u46 46),Z2145,Z2145⟩,⟨(R u53 Z2819 53),(R Z7366 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z849 65),Z4282,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),(R Z5576 u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨(R Z2289 u106 106),Z6634,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7522,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3093,Z7580,(R u1 Z13 1)⟩,⟨Z905,Z4401,Z905,Z905⟩,⟨Z1680,(R Z5692 u63 63),Z1680,Z1680⟩,⟨Z2347,(R Z6689 u46 46),Z2347,Z2347⟩⟩,⟨⟨(R u68 Z170 68),Z3471,Z7739,(R u68 Z170 68)⟩,⟨Z1097,Z4653,Z1097,Z1097⟩,⟨Z1871,Z5847,Z1871,Z1871⟩,⟨Z2600,(R Z6934 u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z404 1),Z3696,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R u96 Z1219 96),(R Z5154 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2030,(R Z6218 u46 46),Z2030,Z2030⟩,⟨(R u53 Z2725 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3874,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u27 Z1396 27),Z5386,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2212,Z6470,Z2212,Z2212⟩,⟨Z2892,(R Z7439 u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7622 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z966,(R Z4510 u63 63),Z966,Z966⟩,⟨Z1734,(R (R Z5773 u63 63) u106 106),Z1734,Z1734⟩,⟨(R u103 Z2435 103),Z6725,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3534,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1118,Z4678,Z1118,Z1118⟩,⟨Z1928,(R Z5970 u80 80),Z1928,Z1928⟩,⟨Z2658,(R (R Z7008 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z464,Z3738,Z464,Z464⟩,⟨(R u121 Z1279 121),Z5179,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2062 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2745 117),Z7243,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z744 79),Z4166,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1469 u61 61),Z5408,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2238,(R (R Z6530 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2927 57),(R Z7463 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3353,Z7671,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4587 u63 63) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1790 u39 39),Z5796,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2463,(R (R Z6789 u46 46) u80 80),Z2463,Z2463⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3583,(R (R Z7796 u64 64) u128 128),(R (R Z306 u15 15) u39 39)⟩,⟨Z1146,(R Z4707 u63 63),Z1146,Z1146⟩,⟨Z1965,(R Z6042 u80 80),Z1965,Z1965⟩,⟨Z2680,(R Z7070 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z555 4),Z3784,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1317,Z5278,Z1317,Z1317⟩,⟨(R u57 Z2093 57),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7291 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4230,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5556,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2259,Z6578,Z2259,Z2259⟩,⟨(R u121 Z2943 121),Z7491,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3413,(R (R Z7711 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R Z4617 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),Z5819,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3635,(R (R Z7826 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1181,Z5081,Z1181,Z1181⟩,⟨(R u103 Z2010 103),Z6134,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2703,Z7123,Z2703,Z2703⟩⟩,⟨⟨Z619,Z3829,Z619,Z619⟩,⟨(R u27 Z1342 27),Z5333,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6400 u64 64) u128 128),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u117 Z2836 117),(R Z7388 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z864,Z4292,Z864,Z864⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5581,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2293,(R (R Z6650 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u121 Z3028 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3100 u128 128),(R (R Z7587 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z914,Z4410,Z914,Z914⟩,⟨(R u65 Z1698 65),(R Z5697 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2389 78),(R Z6694 u46 46),(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R u68 Z174 68),Z3481,(R (R Z7747 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1101,Z4658,Z1101,Z1101⟩,⟨(R u53 Z1891 53),(R Z5856 u63 63),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2607,Z6951,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z422 65),Z3713,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5159,Z1224,Z1224⟩,⟨Z2046,(R (R Z6232 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u53 Z2731 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3878,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u27 Z1404 27),Z5393,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2219,(R Z6478 u46 46),Z2219,Z2219⟩,⟨Z2901,(R Z7444 u80 80),Z2901,Z2901⟩⟩⟩,⟨⟨⟨Z35,(R Z3261 u128 128),(R (R (R Z7629 u46 46) u64 64) u128 128),Z35⟩,⟨Z970,(R Z4556 u106 106),Z970,Z970⟩,⟨Z1741,(R (R Z5778 u63 63) u106 106),Z1741,Z1741⟩,⟨Z2439,Z6734,Z2439,Z2439⟩⟩,⟨⟨(R Z250 u14 14),Z3546,(R (R Z7775 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1123,Z4683,Z1123,Z1123⟩,⟨(R Z1946 u46 46),Z5986,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2662,(R (R Z7026 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z478 78),Z3756,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1293,Z5187,Z1293,Z1293⟩,⟨Z2067,(R Z6306 u80 80),Z2067,Z2067⟩,⟨(R u117 Z2750 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z748 79),Z4174,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1484,(R Z5414 u63 63),Z1484,Z1484⟩,⟨Z2242,Z6538,Z2242,Z2242⟩,⟨(R u121 Z2931 121),(R (R Z7470 u46 46) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3372,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4591,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1799,(R Z5801 u63 63),Z1799,Z1799⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z321 79),Z3593,(R (R Z7802 u64 64) u128 128),(R u79 Z321 79)⟩,⟨Z1158,(R Z4718 u63 63),Z1158,Z1158⟩,⟨Z1970,Z6074,Z1970,Z1970⟩,⟨Z2688,(R (R Z7078 u46 46) u80 80),Z2688,Z2688⟩⟩,⟨⟨(R u4 Z563 4),Z3791,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,Z5293,Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z6354,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2783 117),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z811,Z4242,Z811,Z811⟩,⟨(R u78 Z1532 78),(R Z5565 u63 63),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2268,(R (R Z6597 u64 64) u128 128),Z2268,Z2268⟩,⟨(R u121 Z2976 121),Z7510,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3420,(R (R Z7722 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),Z4621,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R Z5827 u63 63),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z3644,(R (R Z7832 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1189,(R Z5105 u106 106),Z1189,Z1189⟩,⟨(R u103 Z2014 103),(R Z6154 u46 46),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2707,Z7128,Z2707,Z2707⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3837,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u27 Z1347 27),(R Z5339 u63 63),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2191,Z6414,Z2191,Z2191⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7397 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z875,Z4302,Z875,Z875⟩,⟨(R u79 Z1595 79),(R (R Z5671 u63 63) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2310,Z6662,Z2310,Z2310⟩,⟨(R Z3050 u91 91),(R (R Z7556 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3104 u128 128),(R Z7593 u46 46),(R u65 Z23 65)⟩,⟨(R u27 Z919 27),(R Z4474 u106 106),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨(R (R Z2424 u15 15) u63 63),Z6702,(R (R Z2424 u15 15) u63 63),(R (R Z2424 u15 15) u63 63)⟩⟩,⟨⟨(R u1 Z181 1),Z3489,(R Z7755 u46 46),(R u1 Z181 1)⟩,⟨Z1105,Z4664,Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z5863,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2611,(R Z6978 u46 46),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z430 65),Z3725,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5164 u63 63),Z1235,Z1235⟩,⟨(R Z2053 u39 39),Z6254,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2737 117),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z3971 u63 63),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 Z1433 96),Z5398,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2223,(R (R Z6492 u64 64) u128 128),Z2223,Z2223⟩,⟨Z2908,(R Z7450 u80 80),Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3321,(R (R Z7642 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4566 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,(R Z5783 u106 106),Z1761,Z1761⟩,⟨(R u79 Z2443 79),(R (R Z6747 u64 64) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u78 Z262 78),Z3566,Z7784,(R u78 Z262 78)⟩,⟨Z1127,(R Z4692 u63 63),Z1127,Z1127⟩,⟨Z1952,Z6006,Z1952,Z1952⟩,⟨Z2667,(R (R Z7035 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z520 79),Z3760,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1300,Z5204,Z1300,Z1300⟩,⟨Z2072,(R Z6322 u80 80),Z2072,Z2072⟩,⟨(R u53 Z2754 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4187 u63 63),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1497,(R Z5531 u63 63),Z1497,Z1497⟩,⟨Z2247,(R Z6553 u46 46),Z2247,Z2247⟩,⟨(R u121 Z2935 121),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3378,Z7688,(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),Z4600,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z1808 103),Z5807,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2485,Z6822,Z2485,Z2485⟩⟩,⟨⟨Z334,Z3601,Z7809,Z334⟩,⟨Z1165,(R Z4728 u63 63),Z1165,Z1165⟩,⟨Z1974,(R (R Z6100 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2692,Z7089,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z580 68),Z3801,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,Z5299,Z1331,Z1331⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2805 u126 126),(R (R Z7342 u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z833,Z4258,Z833,Z833⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5569,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2276,Z6622,Z2276,Z2276⟩,⟨(R u57 Z3001 57),Z7516,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3427,(R Z7727 u46 46),(R u68 Z162 68)⟩,⟨Z1070,Z4630,Z1070,Z1070⟩,⟨(R u68 Z1854 68),(R Z5836 u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z379 68),Z3651,(R (R Z7841 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),Z5112,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2022 103),(R Z6174 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2714,(R (R Z7144 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u78 Z633 78),Z3858,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u27 Z1353 27),(R Z5362 u63 63),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2196,(R Z6434 u46 46),Z2196,Z2196⟩,⟨Z2865,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z887,(R Z4311 u63 63),Z887,Z887⟩,⟨(R u96 Z1643 96),Z5675,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6672 u64 64) u128 128),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7561 u46 46),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3086,Z7567,(R u1 Z9 1)⟩,⟨Z899,Z4393,Z899,Z899⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5688,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2344,(R (R Z6685 u64 64) u128 128),Z2344,Z2344⟩⟩,⟨⟨(R u68 Z167 68),Z3446,Z7735,(R u68 Z167 68)⟩,⟨Z1088,(R Z4648 u63 63),Z1088,Z1088⟩,⟨(R u68 Z1863 68),Z5843,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2582 u58 58),(R (R Z6916 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u1 Z395 1),Z3690,(R (R Z7847 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u96 Z1216 96),(R Z5148 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2027 103),Z6206,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2721 53),(R Z7163 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z641 79),Z3866,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u27 Z1365 27),Z5382,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,⟨(R Z2883 u64 64),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7604 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z947,Z4490,Z947,Z947⟩,⟨Z1724,(R (R Z5767 u63 63) u106 106),Z1724,Z1724⟩,⟨(R u79 Z2431 79),(R (R Z6712 u64 64) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u65 Z207 65),Z3527,Z7760,(R u65 Z207 65)⟩,⟨Z1115,Z4673,Z1115,Z1115⟩,⟨(R u117 Z1917 117),Z5958,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2635,(R Z6997 u46 46),Z2635,Z2635⟩⟩,⟨⟨Z456,Z3733,Z456,Z456⟩,⟨(R u121 Z1268 121),Z5175,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2059 103),(R Z6277 u46 46),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2742 117),Z7225,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4150 u106 106),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1447,Z5404,Z1447,Z1447⟩,⟨Z2235,Z6514,Z2235,Z2235⟩,⟨(R u57 Z2921 57),(R Z7458 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7662,Z88⟩,⟨(R u4 Z989 4),(R Z4579 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1787 u39 39),Z5791,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2454,(R Z6779 u80 80),Z2454,Z2454⟩⟩,⟨⟨Z277,Z3577,(R Z7792 u46 46),Z277⟩,⟨Z1135,Z4698,Z1135,Z1135⟩,⟨Z1962,(R (R Z6025 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2677,(R (R Z7052 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z548 4),Z3778,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1313 u58 58),(R Z5257 u63 63),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 Z2086 57),(R (R Z6334 u46 46) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2759 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z757 79),Z4218,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u62 Z1507 62),(R (R Z5550 u63 63) u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2254,(R (R Z6565 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u121 Z2940 121),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3386,(R Z7701 u46 46),(R u4 Z150 4)⟩,⟨(R u53 Z1041 53),Z4608,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),(R Z5815 u63 63),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6831,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3621,(R (R Z7817 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1178,(R Z5072 u63 63),Z1178,Z1178⟩,⟨(R u103 Z2007 103),Z6122,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2699,(R (R Z7117 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R Z595 u80 80),Z3826,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1338,(R Z5311 u63 63),Z1338,Z1338⟩,⟨Z2151,Z6390,Z2151,Z2151⟩,⟨(R u117 Z2833 117),(R Z7379 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z851 65),Z4285,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1581 96),Z5577,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2290 u106 106),(R Z6638 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7525,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3094,Z7583,(R u1 Z14 1)⟩,⟨Z908,Z4402,Z908,Z908⟩,⟨(R u65 Z1689 65),Z5693,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2376,(R Z6690 u46 46),Z2376,Z2376⟩⟩,⟨⟨(R u68 Z171 68),Z3472,(R (R Z7740 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1098,Z4654,Z1098,Z1098⟩,⟨(R u53 Z1879 53),(R Z5849 u63 63),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2602,(R Z6940 u80 80),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z415 65),Z3707,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1221,(R (R Z5156 u63 63) u106 106),Z1221,Z1221⟩,⟨Z2042,Z6222,Z2042,Z2042⟩,⟨(R u53 Z2726 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3875,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u27 Z1397 27),Z5387,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2213,Z6473,Z2213,Z2213⟩,⟨Z2895,(R (R Z7440 u46 46) u80 80),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3258 u128 128),(R Z7623 u46 46),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4511 u63 63),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1735,(R Z5774 u106 106),Z1735,Z1735⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z6730 u64 64) u128 128),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩⟩,⟨⟨Z225,Z3536,(R (R Z7767 u64 64) u128 128),Z225⟩,⟨Z1119,Z4679,Z1119,Z1119⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨Z2659,(R (R Z7015 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z466 u14 14),Z3739,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1280 121),Z5180,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2064 103),(R Z6294 u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2747 117),(R Z7244 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z745 79),Z4168,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1472 u61 61),Z5409,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2239,(R (R Z6532 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z2928 57),(R (R Z7464 u46 46) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3355,(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4588 u63 63) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1792 103),Z5797,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2472,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2472,Z2472⟩⟩,⟨⟨(R u79 Z315 79),Z3585,Z7797,(R u79 Z315 79)⟩,⟨Z1151,(R Z4708 u63 63),Z1151,Z1151⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨Z2681,(R Z7071 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z557 4),Z3786,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1320,(R Z5284 u63 63),Z1320,Z1320⟩,⟨(R u57 Z2095 57),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2763 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4233,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1527 96),(R Z5558 u63 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2261,Z6581,Z2261,Z2261⟩,⟨(R u121 Z2944 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3415,(R (R Z7717 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R Z4618 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z5820,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3637,(R Z7827 u46 46),(R u4 Z352 4)⟩,⟨Z1182,Z5082,Z1182,Z1182⟩,⟨(R u103 Z2011 103),Z6140,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2704,(R Z7124 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3830,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u27 Z1343 27),Z5334,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6402,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u117 Z2843 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z865,Z4293,Z865,Z865⟩,⟨(R u96 Z1588 96),(R Z5583 u63 63),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2294 u106 106),(R (R Z6652 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3036 121),(R Z7542 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3101 u128 128),Z7588,(R u65 Z20 65)⟩,⟨Z915,(R Z4418 u63 63),Z915,Z915⟩,⟨(R u65 Z1700 65),Z5698,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨Z175,Z3483,(R Z7750 u46 46),Z175⟩,⟨Z1102,Z4660,Z1102,Z1102⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5857,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2608,(R (R Z6958 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z424 65),Z3716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1226 96),Z5160,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2047,(R Z6234 u80 80),Z2047,Z2047⟩,⟨(R u53 Z2732 53),(R Z7191 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3879,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1420 u32 32),Z5394,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2220,Z6486,Z2220,Z2220⟩,⟨Z2904,(R Z7447 u80 80),Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3263,(R (R Z7631 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4562 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1744,(R Z5779 u106 106),Z1744,Z1744⟩,⟨(R u79 Z2440 79),Z6738,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨Z251,Z3548,(R Z7778 u46 46),Z251⟩,⟨Z1124,Z4684,Z1124,Z1124⟩,⟨(R Z1948 u46 46),Z5990,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2663,(R Z7027 u46 46),Z2663,Z2663⟩⟩,⟨⟨(R Z490 u106 106),Z3757,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1294,(R Z5189 u63 63),Z1294,Z1294⟩,⟨Z2068,(R Z6309 u80 80),Z2068,Z2068⟩,⟨(R u117 Z2751 117),(R Z7261 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z749 79),Z4178,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1490,(R Z5416 u63 63),Z1490,Z1490⟩,⟨Z2243,Z6542,Z2243,Z2243⟩,⟨(R u121 Z2932 121),(R Z7472 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4592,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z1802 103),Z5802,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6808,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3594,Z7803,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1160,(R Z4719 u63 63),Z1160,Z1160⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨Z2689,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z564 4),Z3795,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,Z5294,Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2785 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4250 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1534 78),Z5566,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2273,(R (R Z6598 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u121 Z2981 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3422,(R Z7723 u46 46),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),Z4622,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z5831 u63 63),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3645,Z7835,(R u68 Z367 68)⟩,⟨Z1195,Z5108,Z1195,Z1195⟩,⟨(R u103 Z2016 103),Z6162,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2709,Z7131,Z2709,Z2709⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3839,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u27 Z1348 27),Z5354,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2193,Z6422,Z2193,Z2193⟩,⟨(R u117 Z2847 117),(R Z7400 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z879,Z4303,Z879,Z879⟩,⟨(R u96 Z1633 96),Z5672,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2313,Z6666,Z2313,Z2313⟩,⟨Z3052,(R Z7557 u46 46),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u117 Z3142 117) 121),(R (R Z7596 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u27 Z922 27),Z4478,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1717,(R Z5704 u63 63),Z1717,Z1717⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R Z6705 u64 64) u128 128),(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩⟩,⟨⟨(R u1 Z186 1),Z3491,Z7756,(R u1 Z186 1)⟩,⟨Z1108,(R Z4669 u63 63),Z1108,Z1108⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5865 u63 63),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2613,(R (R Z6981 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z3726,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5165,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2055 u39 39),Z6258,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2738 117),Z7205,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4122,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1435,Z5399,Z1435,Z1435⟩,⟨Z2224,Z6494,Z2224,Z2224⟩,⟨(R Z2909 u128 128),(R (R (R Z7452 u64 64) u80 80) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3323,(R Z7648 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4567 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),(R (R Z5785 u63 63) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u103 Z2444 103),(R Z6760 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u78 Z263 78),Z3568,(R (R Z7786 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1128,Z4693,Z1128,Z1128⟩,⟨Z1954,Z6010,Z1954,Z1954⟩,⟨Z2668,(R (R Z7036 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z526 79),Z3762,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1302,Z5205,Z1302,Z1302⟩,⟨Z2073,(R Z6326 u80 80),Z2073,Z2073⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7274 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4188 u63 63),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1498,(R Z5542 u106 106),Z1498,Z1498⟩,⟨Z2248,(R Z6554 u46 46),Z2248,Z2248⟩,⟨(R u121 Z2936 121),(R (R Z7479 u46 46) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3380,Z7691,(R u4 Z146 4)⟩,⟨Z1023,Z4601,Z1023,Z1023⟩,⟨Z1815,Z5808,Z1815,Z1815⟩,⟨Z2491,Z6823,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z335 4),Z3603,Z7810,(R u4 Z335 4)⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨Z2693,(R Z7091 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z581 68),Z3803,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1334,(R Z5302 u63 63),Z1334,Z1334⟩,⟨(R Z2131 u106 106),Z6372,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2806,(R (R Z7352 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z840 65),(R Z4274 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),(R Z5571 u63 63),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2278,(R (R Z6626 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 Z3002 57),(R Z7518 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3430,(R Z7728 u46 46),(R u68 Z163 68)⟩,⟨Z1076,Z4634,Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z5838,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2572,(R (R Z6882 u64 64) u128 128),Z2572,Z2572⟩⟩,⟨⟨(R Z384 u80 80),Z3674,(R (R Z7842 u64 64) u128 128),(R Z384 u80 80)⟩,⟨(R Z1208 u32 32),(R Z5114 u63 63),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2023 103),Z6178,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2715,(R Z7148 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u78 Z635 78),Z3859,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u27 Z1358 27),(R Z5373 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2197,Z6438,Z2197,Z2197⟩,⟨Z2866,(R Z7426 u80 80),Z2866,Z2866⟩⟩,⟨⟨Z888,(R Z4312 u63 63),Z888,Z888⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5676,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6673 u46 46),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7562 u46 46),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38990 ok38990)
