import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s13956 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1044938479454978096) (lf 548871) (lf 548871)) (lf 1515577) (lf 3383707) (lf 102262098051100)) (node (lf 1140973581) (lf 4899528773) (lf 3342673) (lf 810743594062610478)) (node (lf 253981) (lf 6510338129) (lf 86870344859678) (lf 1144016568390123578)) (node (lf 26941055082509) (lf 17114718439) (lf 125353251864672) (lf 1153012773601722382))) (node (node (node (lf 581639) (lf 8560145035292481929272) (lf 581639) (lf 581639)) (lf 12752216234) (lf 3162391) (lf 126450683002908)) (node (lf 46732801187861) (lf 1712325) (lf 3285391) (lf 95665028513838)) (node (lf 88255274378863047984037892) (lf 108203214782563847118798886) (lf 95661135872005) (lf 139646433230932)) (node (lf 8707709976289488486540) (lf 974899) (lf 810734797835190300) (lf 1153018271562596372))) (node (node (node (lf 1646745) (lf 140751447769168) (lf 1646745) (lf 1646745)) (lf 8523341871) (lf 3375405) (lf 783713203023888414)) (node (lf 466969) (lf 114912858267791) (lf 3391869) (lf 98963563479092)) (node (lf 1384489) (lf 1049465172316979368) (lf 927840488210939956) (lf 126452159529056)) (node (lf 8781505959233624260750) (lf 17248886969) (lf 94565516541980) (lf 103364160110614))) (node (node (lf 11610988683) (lf 466993) (lf 3359035) (lf 86869741010974)) (node (lf 2080595991) (lf 52232641372183) (lf 8925921308) (lf 139646433230902)) (node (lf 1400875) (lf 7584194605) (lf 8926494774) (lf 140750105968652)) (node (lf 1482805) (lf 208915598835820) (lf 98962489376796) (lf 1153035864822644772)))) (node (node (node (node (lf 1089541) (lf 1153029268558086192) (lf 1089541) (lf 1089541)) (lf 3825639465) (lf 3260681) (lf 113255469662236)) (node (lf 401425) (lf 7047028805) (lf 3318163) (lf 1026916379263418414)) (node (lf 794655) (lf 843875) (lf 783720902088310828) (lf 113258019864654)) (node (lf 11068532859376786243596) (lf 17114718383) (lf 125353251962980) (lf 1153022669206519822))) (node (node (node (lf 1630343) (lf 104466221875262) (lf 1630343) (lf 1630343)) (lf 12685099188) (lf 3326231) (lf 7516979228)) (node (lf 12080816260) (lf 1613965) (lf 3457393) (lf 1144009971320225838)) (node (lf 99517413531813) (lf 130857454854310) (lf 927837189676056622) (lf 139646433362004)) (node (lf 91277957943850287122169894) (lf 8389566549) (lf 86867055984668) (lf 1153035863748902932))) (node (node (lf 1006739467) (lf 69823216705591) (lf 3359023) (lf 86868935229470)) (node (lf 14563877015) (lf 130855844044942) (lf 3506557) (lf 102260219002934)) (node (lf 7046766629) (lf 909411) (lf 1035926879268028468) (lf 139646433460320)) (node (lf 3288719377) (lf 17181769912) (lf 95663149137948) (lf 96763331870746))) (node (node (lf 43433863667727) (lf 11953940559313576148996) (lf 3522875) (lf 783720898934194220)) (node (lf 2080563215) (lf 12691792317210304249880) (lf 113254932381703) (lf 102261024522298)) (node (lf 3959775267) (lf 1941733) (lf 102263507877946) (lf 140746884366348)) (node (lf 11363716796102272647188) (lf 14093884496544902398014) (lf 1144013269854748700) (lf 828753597209968678)))) (node (node (node (node (lf 565253) (lf 1153035865627951152) (lf 565253) (lf 565253)) (lf 101716906541208) (lf 3195149) (lf 5772050460)) (node (lf 14026940559) (lf 14027399367) (lf 3457381) (lf 837765195719196718)) (node (lf 10625756948515482959888) (lf 128108474179749) (lf 927836090164428844) (lf 1144027563506270286)) (node (lf 103915460059277) (lf 13577312605488510992432) (lf 126452763689062) (lf 1153030365788028942))) (node (node (node (lf 1187973) (lf 17181409374) (lf 1187973) (lf 1187973)) (lf 4228341815) (lf 3178785) (lf 126451354222620)) (node (lf 84022336846697872777953286) (lf 44535523139655) (lf 3424627) (lf 98962489393204)) (node (lf 1368103) (lf 62129454243941) (lf 1026916381478387758) (lf 125351842578518)) (node (lf 97318524510351) (lf 7852433461) (lf 86868935032860) (lf 936831191234068502))) (node (node (lf 9597722763) (lf 69823216672799) (lf 3375413) (lf 86867861733406)) (node (lf 32437673631771) (lf 62128917192783) (lf 3408255) (lf 113256140750902)) (node (lf 12416524455) (lf 109412288176133264657432618) (lf 102263507337270) (lf 140749300326448)) (node (lf 7583703057) (lf 1024123) (lf 95665028186140) (lf 114355518177306))) (node (node (lf 113810124972175) (lf 56630687948871) (lf 3547567) (lf 94565516623916)) (node (lf 6375596047) (lf 53332690001951) (lf 8926494748) (lf 102262098280506)) (node (lf 11611234443) (lf 8523751535) (lf 6443139077) (lf 7010438366023221690382)) (node (lf 103366442524820) (lf 17181958382) (lf 7516635164) (lf 7010591507102250238000)))) (node (node (node (node (lf 1613957) (lf 1153049059767681072) (lf 1613957) (lf 1613957)) (lf 11585104751532957843482) (lf 3244303) (lf 8322187292)) (node (lf 1543675923) (lf 14564270277) (lf 3457383) (lf 95665028497454)) (node (lf 93469629776035) (lf 127558718357668) (lf 94566926385196) (lf 125351037239380)) (node (lf 130304812884133) (lf 974965) (lf 139646903238768) (lf 1153049057485979662))) (node (node (node (lf 1253521) (lf 1153035867104346182) (lf 1253521) (lf 1253521)) (lf 4228309039) (lf 3195173) (lf 139646433460252)) (node (lf 1677910037) (lf 44535523106831) (lf 3449251) (lf 927840485727911988)) (node (lf 88859811120682653817520134) (lf 13282160193960214593576) (lf 95666438111278) (lf 125351842578528)) (node (lf 105015105872015) (lf 7986798679) (lf 94563771711516) (lf 846773497035620374))) (node (node (lf 1155085) (lf 140200551768223) (lf 3408183) (lf 1035914782559698974)) (node (lf 1946378253) (lf 48933972254741) (lf 86870344319004) (lf 6443155510)) (node (lf 15637749925) (lf 15973843114) (lf 6442893319) (lf 792710503452590092)) (node (lf 97318323159184) (lf 1711436586065756268) (lf 837768490630152220) (lf 846773497975144484))) (node (node (lf 6420178585566483398790) (lf 113263121064070) (lf 3211591) (lf 94565516967980)) (node (lf 10671538318) (lf 69825364418639) (lf 774706006252159006) (lf 102262903668794)) (node (lf 12550758563) (lf 7449927759) (lf 8926494804) (lf 855761998686928910)) (node (lf 93694038668630720082395158) (lf 2105598) (lf 102260219002908) (lf 891816092124102704))))) (node (node (node (node (node (lf 1335429) (lf 140750106263600) (lf 1335429) (lf 1335429)) (lf 3825655861) (lf 3178761) (lf 102262903357468)) (node (lf 139279) (lf 5436416071) (lf 3424597) (lf 95663149203502)) (node (lf 6509813789) (lf 6510288977) (lf 86870344990750) (lf 113256140800078)) (node (lf 11068262641749675245580) (lf 16040911055) (lf 8926396512) (lf 846773496498749454))) (node (node (node (lf 1171591) (lf 1153025970560024632) (lf 1171591) (lf 1171591)) (lf 103916399665325) (lf 3211543) (lf 7516897308)) (node (lf 83417800140907063963435012) (lf 14027366541) (lf 3375473) (lf 95665833820206)) (node (lf 88255274414891845003001860) (lf 108203214782563297027211302) (lf 95666437537838) (lf 125351842578516)) (node (lf 8707709976289488437388) (lf 811059) (lf 86865042718748) (lf 1153022669609173012))) (node (node (node (lf 1646761) (lf 1153049061915164752) (lf 1646761) (lf 1646761)) (lf 8523341855) (lf 3440941) (lf 783713204097630238)) (node (lf 729113) (lf 131405666967695) (lf 3416479) (lf 98964368785460)) (node (lf 2751782949) (lf 909421) (lf 98964972666932) (lf 1144040757645852768)) (node (lf 1450033) (lf 17248755897) (lf 810743593928343580) (lf 140750106050582))) (node (node (lf 11611021453) (lf 175926021652528) (lf 3391803) (lf 1144001175227334686)) (node (lf 2080595983) (lf 12618104422856315822150) (lf 3624108039) (lf 125351842578486)) (node (lf 3154485291) (lf 8389501029) (lf 139646903238710) (lf 1153029266142167052)) (node (lf 31339638464533) (lf 2089087) (lf 1026919677798285340) (lf 792724800190939174)))) (node (node (node (node (lf 106501) (lf 7674737344151785357360) (lf 106501) (lf 106501)) (lf 11511025036863824265240) (lf 3293449) (lf 113256140750876)) (node (lf 663569) (lf 7047094345) (lf 3408225) (lf 1035923578652377134)) (node (lf 794653) (lf 57731139018789) (lf 810742499852582956) (lf 1035941170838765646)) (node (lf 103915728511147) (lf 16040714415) (lf 125353252061284) (lf 103363623239694))) (node (node (node (lf 79791760605869320014184452) (lf 140750240579646) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12685099180) (lf 3162395) (lf 8322285596)) (node (lf 98966248267908) (lf 1941645) (lf 3482023) (lf 1026916380874407982)) (node (lf 125905692598437) (lf 127558852591782) (lf 95666437783598) (lf 7516979286)) (node (lf 91277957943850287122169870) (lf 8389566517) (lf 86867190202396) (lf 1153049057888632852))) (node (node (lf 1812045835) (lf 34638576082975) (lf 3408175) (lf 837756398552432670)) (node (lf 12416393365) (lf 130855776862350) (lf 3539325) (lf 102261024309302)) (node (lf 7046897705) (lf 909355) (lf 98964972896308) (lf 125352647983204)) (node (lf 7583703087) (lf 17181638840) (lf 95663283355676) (lf 140749299908634))) (node (node (lf 81604190059559036492267526) (lf 125357748953220) (lf 3350935) (lf 783720899605282860)) (node (lf 4228112407) (lf 14564262040) (lf 5771591685) (lf 102262098264122)) (node (lf 11745468587) (lf 15906676909) (lf 1144016568860000314) (lf 1153049057351761932)) (node (lf 103916265447589) (lf 14093884496544365527102) (lf 102258474139676) (lf 1153035864956862502)))) (node (node (node (node (lf 1155205) (lf 972874282844225584) (lf 1155205) (lf 1155205)) (lf 1531963) (lf 3244301) (lf 6443139100)) (node (lf 11879456909) (lf 14564270279) (lf 3359079) (lf 927837187193028654)) (node (lf 2617548835) (lf 129757943210180) (lf 94566926155820) (lf 9371981930616901648462)) (node (lf 130304812916909) (lf 13577312605488510795824) (lf 8322416645) (lf 1153035863346249742))) (node (node (node (lf 1253509) (lf 1153030369009254462) (lf 1253509) (lf 1253509)) (lf 4228341807) (lf 3211553) (lf 126452159528988)) (node (lf 84023517438318590189256710) (lf 52232238784587) (lf 3473779) (lf 98963563135028)) (node (lf 56628540203047) (lf 62129454243913) (lf 1035923580733145134) (lf 126451354222678)) (node (lf 105015240155279) (lf 8523800679) (lf 86869740339228) (lf 82469680529430))) (node (node (lf 11476770955) (lf 105015911243935) (lf 3424565) (lf 86867861749790)) (node (lf 85231410240267290920763402) (lf 12396644407632502259728) (lf 3441023) (lf 6443139126)) (node (lf 15637749927) (lf 1958125) (lf 113258623778870) (lf 1152999579327774732)) (node (lf 97318457409704) (lf 1040507) (lf 95665833492508) (lf 140751447654426))) (node (node (lf 113810124955787) (lf 98530627489893313900199942) (lf 3227973) (lf 94564443127852)) (node (lf 17044242358287) (lf 69825498701903) (lf 139646432673797) (lf 1026922976333529146)) (node (lf 11745452195) (lf 7584211023) (lf 8926265428) (lf 675618015739559950)) (node (lf 101167217803412) (lf 17181958334) (lf 8321941532) (lf 8560118009296671146032)))) (node (node (node (node (lf 122887) (lf 936852088934760504) (lf 122887) (lf 122887)) (lf 104466222637226) (lf 3195157) (lf 139646433132572)) (node (lf 1812111379) (lf 14564335817) (lf 3260777) (lf 95665833803822)) (node (lf 1351717) (lf 129757741613220) (lf 94566926483500) (lf 126450683084884)) (node (lf 130304812884109) (lf 958563) (lf 139646903238780) (lf 792714901499101204))) (node (node (node (lf 1384593) (lf 140750776680518) (lf 1384593) (lf 1384593)) (lf 4228309023) (lf 3227941) (lf 6420241643651337650206)) (node (lf 204823) (lf 52232238784527) (lf 3187075) (lf 98962489638964)) (node (lf 783718705347707014) (lf 15638257893) (lf 1144009971790233646) (lf 125352647884896)) (node (lf 8781505959783715651750) (lf 7986798647) (lf 94564442800156) (lf 792716004097916950))) (node (node (lf 80999653353768227677749252) (lf 105015844126878) (lf 3424567) (lf 86868935573534)) (node (lf 15944730714125) (lf 1531287650886656020) (lf 86863432089607) (lf 7516897334)) (node (lf 12416589993) (lf 1941613) (lf 125353251864630) (lf 103363488464908)) (node (lf 3691421747) (lf 208915598884980) (lf 927840484519739420) (lf 1153018272636338212))) (node (node (lf 7600770206283894702214) (lf 126457260597382) (lf 3227975) (lf 94566322274348)) (node (lf 12751986838) (lf 52232641437727) (lf 783713205506916382) (lf 1144016568389992506)) (node (lf 12550758539) (lf 7449927727) (lf 139646903238740) (lf 78071634018318)) (node (lf 93696104730989123407855654) (lf 3416479) (lf 102260353220636) (lf 936852088397889584))))) (node (node (node (node (node (lf 1335435) (lf 8560145030894435418160) (lf 1335435) (lf 1335435)) (lf 3825655849) (lf 3211529) (lf 1144016568389681180)) (node (lf 5435957263) (lf 7047028807) (lf 3424599) (lf 95663283421230)) (node (lf 253977) (lf 1585320401457315920) (lf 86870345089054) (lf 113257214541902)) (node (lf 11068532859376786292772) (lf 16040911023) (lf 8926494816) (lf 7305703364793423233038))) (node (node (node (lf 1237127) (lf 1153035866164822072) (lf 1237127) (lf 1237127)) (lf 103916332548268) (lf 3227927) (lf 8322203676)) (node (lf 83418980732527781374738436) (lf 1941713) (lf 3408241) (lf 95665028595758)) (node (lf 125905692565667) (lf 128108608413863) (lf 95661135872007) (lf 126451354222676)) (node (lf 1433647) (lf 13651140118578578866226) (lf 837756396002066460) (lf 1044938477575929876))) (node (node (node (lf 7379454317793767374980) (lf 140751984640088) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 34638576148527) (lf 3457325) (lf 810734800788160542)) (node (lf 10268893333) (lf 130855844044998) (lf 3441021) (lf 1144013269855109172)) (node (lf 7046766631) (lf 893027) (lf 98964972765236) (lf 8322416736)) (node (lf 3288719405) (lf 15638143161) (lf 95661135872028) (lf 936831192174034966))) (node (node (lf 774698310208405636) (lf 4765294659) (lf 3440955) (lf 783720896786710572)) (node (lf 4228112411) (lf 12618104422856315822102) (lf 102263507337244) (lf 8322416694)) (node (lf 3959791659) (lf 7315693613) (lf 102263507648570) (lf 1153035863212032012)) (node (lf 11363716797751741530148) (lf 14093884496544902529118) (lf 98963563118620) (lf 8560081975002093977638)))) (node (node (node (node (lf 172037) (lf 891809489551409200) (lf 172037) (lf 172037)) (lf 12416622761) (lf 3326217) (lf 113258019799068)) (node (lf 9731956877) (lf 7047159881) (lf 3490145) (lf 95665028251694)) (node (lf 794649) (lf 107598678076773038304280644) (lf 94566925910060) (lf 113257214640206)) (node (lf 97318390292621) (lf 62129454063665) (lf 1144039658604183652) (lf 140750105985038))) (node (node (node (lf 1253511) (lf 140751448539216) (lf 1253511) (lf 1253511)) (lf 12685050028) (lf 3244315) (lf 139646433230876)) (node (lf 1237015) (lf 129756332327052) (lf 3359091) (lf 95665834033198)) (node (lf 125906229502117) (lf 130857387475110) (lf 95666437799982) (lf 8322285654)) (node (lf 91277957943850287122137102) (lf 7852564565) (lf 86867861291036) (lf 792716001010728982))) (node (node (lf 1812062219) (lf 69823216705583) (lf 3440943) (lf 927828391100006430)) (node (lf 14563877013) (lf 1712209) (lf 3359103) (lf 102262098051126)) (node (lf 11342766245) (lf 811051) (lf 98964972994612) (lf 126452159610982)) (node (lf 7583703085) (lf 15571026104) (lf 95663954444316) (lf 140749836845082))) (node (node (lf 81605370651179753903570950) (lf 1630279) (lf 3375425) (lf 783720901484331052)) (node (lf 6375596055) (lf 53332690001999) (lf 5771591687) (lf 1144016568389894202)) (node (lf 11611234467) (lf 1941677) (lf 1026933973664432206) (lf 675618011176157198)) (node (lf 103916265447573) (lf 115457101795695841518534718) (lf 5771804700) (lf 972868785286086694)))) (node (node (node (node (lf 1220741) (lf 1153040263674527792) (lf 1220741) (lf 1220741)) (lf 11585104751532957909034) (lf 3162383) (lf 126450682986524)) (node (lf 14026940557) (lf 15638012103) (lf 3408231) (lf 95663954755630)) (node (lf 11208532131) (lf 129757943210148) (lf 94566926254124) (lf 6443155540)) (node (lf 130304007577741) (lf 13577312605488242360368) (lf 8926494832) (lf 1153040261392826382))) (node (node (node (lf 1384581) (lf 1153040264614051902) (lf 1384581) (lf 1384581)) (lf 4228341791) (lf 3244321) (lf 8322416668)) (node (lf 86871620378758) (lf 44535523139599) (lf 3539315) (lf 837768493180338228)) (node (lf 88858040197222780681601030) (lf 62129454227529) (lf 1035923578652311559) (lf 8322416726)) (node (lf 131404458762415) (lf 8523800663) (lf 1144001175226662940) (lf 1044917583901573142))) (node (node (lf 11476787339) (lf 140200551866543) (lf 3522869) (lf 86868935491614)) (node (lf 10404098780955983101962) (lf 14027448465) (lf 3473791) (lf 7516880950)) (node (lf 11879653541) (lf 1941675) (lf 8926167094) (lf 6493920523659648335884)) (node (lf 97318457409680) (lf 1007675) (lf 1144009971319816220) (lf 127550328913946))) (node (node (lf 113811198697611) (lf 98531217785703672605851654) (lf 3342661) (lf 94565516869676)) (node (lf 105014031999119) (lf 53332689936415) (lf 139646903238684) (lf 1035930175722487866)) (node (lf 12550791339) (lf 7584210991) (lf 125353251864660) (lf 1153003977508569102)) (node (lf 103366241058964) (lf 140754603065534) (lf 139646432886812) (lf 1153022671488221232)))) (node (node (node (node (lf 188423) (lf 1044938479991849016) (lf 188423) (lf 188423)) (lf 12752224443) (lf 3227925) (lf 6443155484)) (node (lf 1812127763) (lf 15638077641) (lf 3309929) (lf 95663954772014)) (node (lf 55528894341157) (lf 1892455) (lf 1144008872278605868) (lf 7516979284)) (node (lf 6936768500368374268044) (lf 958515) (lf 774706000279355420) (lf 103364025335828))) (node (node (node (lf 1646737) (lf 972891875030270032) (lf 1646737) (lf 1646737)) (lf 8523341879) (lf 3227943) (lf 774706003769131038)) (node (lf 204821) (lf 52232104501263) (lf 3219847) (lf 98963563380788)) (node (lf 1035920284480454790) (lf 15638257865) (lf 98964972421172) (lf 1144039658134208608)) (node (lf 8781442908838841073806) (lf 7986667575) (lf 1026915279751708700) (lf 1153018271696814102))) (node (node (lf 9887580933094851559428) (lf 516153) (lf 3473719) (lf 86869740879902)) (node (lf 1946329101) (lf 52232775721031) (lf 86870478536732) (lf 7516979254)) (node (lf 15637815465) (lf 7584194661) (lf 126452763508790) (lf 1153018271025725452)) (node (lf 3959857203) (lf 208915598884972) (lf 98961684070428) (lf 1044938478649671716))) (node (node (lf 7600842263877932630150) (lf 1035941177416278150) (lf 3342663) (lf 1144008871808598060)) (node (lf 12751986830) (lf 69825364418591) (lf 810734803271188510) (lf 1026922977138868282)) (node (lf 6862972516324592599178) (lf 8523735119) (lf 8926396502) (lf 1044913185855062030)) (node (lf 93696104730989123407855638) (lf 3514795) (lf 102261024309276) (lf 972880885416919088))))) (node (node (node (node (node (lf 89069703970948) (lf 1153025970023153712) (lf 89069703970948) (lf 89069703970948)) (lf 3825655833) (lf 3227913) (lf 113255335444508)) (node (lf 139277) (lf 5436416069) (lf 3277145) (lf 95663954509870)) (node (lf 253969) (lf 827491) (lf 1144001175697211422) (lf 113257214558286)) (node (lf 11068532859376786292748) (lf 17114718415) (lf 139646903238752) (lf 1153018271159943182))) (node (node (node (lf 1368199) (lf 140749837156408) (lf 1368199) (lf 1368199)) (lf 103916332548268) (lf 3277079) (lf 139646433148956)) (node (lf 10201768068) (lf 1712269) (lf 3441009) (lf 95665833902126)) (node (lf 125906229436579) (lf 130857454854342) (lf 837765197128482862) (lf 8322416724)) (node (lf 34637770711055) (lf 8389566565) (lf 927828389891653660) (lf 140750106034196))) (node (node (node (lf 1138699) (lf 140753058463838) (lf 1138699) (lf 1138699)) (lf 34638576148511) (lf 3522861) (lf 86867861487646)) (node (lf 12416393367) (lf 1071971074416623758) (lf 3473789) (lf 1144013269855240244)) (node (lf 3825541157) (lf 892971) (lf 1026919680013271092) (lf 139646433362016)) (node (lf 62125695688749) (lf 17181769944) (lf 837765192095219740) (lf 1044917583902130198))) (node (node (lf 1171471) (lf 11953868501719538221060) (lf 3473723) (lf 783720898799976492)) (node (lf 6375596059) (lf 53332287348821) (lf 113254932381701) (lf 927843784262795322)) (node (lf 3959808043) (lf 8389500973) (lf 102263507779642) (lf 1153040261258608652)) (node (lf 11363716797751741530132) (lf 14093884496544902529086) (lf 98964368424988) (lf 1153018272770555942)))) (node (node (node (node (lf 303109) (lf 1153030368069730352) (lf 303109) (lf 303109)) (lf 12416622745) (lf 3178765) (lf 1144027563506122780)) (node (lf 11879456911) (lf 13490512069) (lf 3424613) (lf 837765194645454894)) (node (lf 794641) (lf 107598678076773038304280612) (lf 837764097616855084) (lf 113258019946574)) (node (lf 103915460059301) (lf 13577312605488510992464) (lf 1144039658738401380) (lf 1153029266276384782))) (node (node (node (lf 1646727) (lf 140751985410136) (lf 1646727) (lf 1646727)) (lf 1564735) (lf 3277083) (lf 125352647884828)) (node (lf 47832447049751) (lf 1695823) (lf 3391859) (lf 1144009971320356910)) (node (lf 6641602578041397330052) (lf 1908841) (lf 95666437881902) (lf 139646433230934)) (node (lf 105015240155307) (lf 7852564533) (lf 1035914782559158300) (lf 855766396733440022))) (node (node (lf 2885902347) (lf 69823216672815) (lf 3457327) (lf 927828392173748254)) (node (lf 14564139161) (lf 53331750412361) (lf 3383707) (lf 102262903357494)) (node (lf 11879653543) (lf 614443) (lf 1144013270325116980) (lf 139646433460336)) (node (lf 7583703081) (lf 140753059381432) (lf 1035923578652311580) (lf 17181409306))) (node (node (lf 96217938927759) (lf 56630687899719) (lf 3522881) (lf 9371729710346070769708)) (node (lf 4228112399) (lf 69825498701911) (lf 8926265372) (lf 102261024538682)) (node (lf 12550774955) (lf 7584211047) (lf 8926183508) (lf 846759202847375374)) (node (lf 846777897163456660) (lf 141304358887615) (lf 6442893340) (lf 846777896827027504)))) (node (node (node (node (lf 1351813) (lf 140749300285488) (lf 1351813) (lf 1351813)) (lf 11585104751532957909018) (lf 3211535) (lf 7516880924)) (node (lf 14027202705) (lf 14027399365) (lf 3424615) (lf 1026916379263664174)) (node (lf 11476967587) (lf 1062977070777794724) (lf 1026915281966759980) (lf 7516897364)) (node (lf 103915460010125) (lf 13577312604388730732592) (lf 8322416647) (lf 140747018584078))) (node (node (node (lf 1646725) (lf 140750239809598) (lf 1646725) (lf 1646725)) (lf 8523341883) (lf 3277089) (lf 139646433361948)) (node (lf 10201784454) (lf 52232238784583) (lf 3252619) (lf 837768494254080052)) (node (lf 88859811084653856798556166) (lf 13282128667113555558440) (lf 95666438012974) (lf 139646433362006)) (node (lf 131403519221903) (lf 8523800631) (lf 783720896249823260) (lf 140747554897942))) (node (node (lf 93468018966667) (lf 140200551866527) (lf 3359031) (lf 1026907583170740254)) (node (lf 1946378261) (lf 114912791167120) (lf 86863432089605) (lf 139646433132598)) (node (lf 12416524453) (lf 1958059) (lf 6442893317) (lf 846758103201513484)) (node (lf 97318457376912) (lf 1711436586065756268) (lf 98959670804508) (lf 140753058463770))) (node (node (lf 113811198828687) (lf 127007486189767) (lf 3162439) (lf 1026915279752134700)) (node (lf 104464276177038) (lf 69825498701855) (lf 139646432673799) (lf 102262098362426)) (node (lf 11745452171) (lf 8523735143) (lf 8926396500) (lf 792711602964217870)) (node (lf 34638307581975) (lf 17114710206) (lf 927843783054671900) (lf 855787295105073200)))) (node (node (node (node (lf 319495) (lf 140750106329144) (lf 319495) (lf 319495)) (lf 12617998506) (lf 3277077) (lf 125351037157404)) (node (lf 1220629) (lf 15638143177) (lf 3457387) (lf 1035923578652639278)) (node (lf 88253503491431971867082756) (lf 108203214782563847118798918) (lf 810743599364210734) (lf 8322285652)) (node (lf 8707655931444491223180) (lf 974947) (lf 783713199668314140) (lf 846773496901402644))) (node (node (node (lf 1384601) (lf 1153040265822011472) (lf 1384601) (lf 1384601)) (lf 4228243487) (lf 3309863) (lf 7600842271570151194654)) (node (lf 5972893717) (lf 100949364644900102929465414) (lf 3375485) (lf 98962489655348)) (node (lf 1035923583082487942) (lf 15638241449) (lf 837768495663366196) (lf 126451354222688)) (node (lf 8781505959783715651726) (lf 17248887001) (lf 1035922479140667420) (lf 855787293360242710))) (node (node (lf 9887652997286160605188) (lf 516145) (lf 3277113) (lf 1144001175227203614)) (node (lf 1302559) (lf 52232775720983) (lf 94566925828124) (lf 8322285622)) (node (lf 15637881001) (lf 8389533805) (lf 8926396470) (lf 1153022669072302092)) (node (lf 3959873587) (lf 1711436586065756268) (lf 98961818288156) (lf 140750106165284))) (node (node (lf 7600842271574581174406) (lf 1646665) (lf 3457359) (lf 1144008871808729132)) (node (lf 104464276177038) (lf 6510338137) (lf 86870344515614) (lf 102262903799866)) (node (lf 1417261) (lf 8523735087) (lf 139646903238742) (lf 140747018027022)) (node (lf 93696104730988573316399126) (lf 3547567) (lf 1035930175722176540) (lf 103365904941104))))))
set_option maxRecDepth 524288 in
private def p13956 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x59c0d548f9851e09ea47bc88507b5108e051841b0845079e22981e691eb0ec410181db0142079a477c23b11dd23ce1d4885691e300e40eb48ef815e0ef410181db03f923b6050863691d70dfc1f548e987520f6a0dfc16b037d239e08481010c5123961ec888507d1238e1d583a90d7923861b381848e670eec1de873291bf031405a48dd825a0c5246dc8970981236618483bb0961235e197832891ab0eac1ed48d3880e1062468c1df042d115622a83a49183054409f48bf81a2085a0ccc19906b122de033888c913f04b444dc36b0635086e0b7821a912b0e041f842e5913e0b92195c33b064e0cac1a983851136225409d48af910a0f6244ac115062922061ec88b3042d11ae0a9813a84cf099c235802a90cf031c05a485786ce0f62428c38907e1213e1c383f0899f002c46044b987a20f7a25bc3d110ad12d61e9884e89670ee445744ab87aa2142254c01d117d11be1ea846e89430f4445b449d86ea2202246c3d30919126e0ab886684330f5410c430d860e0c32051c00d01450c7e184831e8243003c0904123801e048a08fc00f023d09a6008826884cf0044133405b8016016a02ec00b00b9017e005805e8167007405940b1803a02c2035c01b00d501b600d806c826f007c09b4139803e04e209ac01f0269029600680a484eb008413a4273804209ca1f4c3d307d10c861848320881b133c2064493899e124a22bc4cf08ad11ee250849a88e712dc239443d896e10f2212c4b70849107625b841c88e312dc23d445588e21152223c471088d0d462558350890712ac25444538972114a23ac4b9090511ae2358474890311ac240447d88d611f2244c489093910fe244843e874b12d41d244ad89660e92206c4ad074900ae206802a8817102c0154405880a00aa201c403005508561ea8214842f0f5410b43dd87a20f721f6c3d307d90c3e183830e90eb009443a413d804e04f242ac37d112904ee013813a84f700a413d4279805209e213ec02904f904fe013813e814f0054053407d804601f2054c015015102de01280b680ff008c03f4079804601e203dc02300f502d601280b481570054055412f802e04ba135c01904d519261e8885482071b7432481030be1233e40f82611005209e18a83c902ae233a1b2c365023a0612384c261104d0bce46882f305de1c22468c70f05f21cb23d1c7a304c21f363e580d90eb91e8e3d180d70f99233e1e383c9019e0842453c8a702022336084862a914f197408585b2899b0f4445344c186120dec1dd84cc8917122c26044cd82660c82230c3d109991006200846091970e9c1b183d987a20f62464c23d046e1542283c1010a0d231e12183d6888b12ac22241f5802a005c0fa44e189fe0404270487982ce21ea1edc3d107b521460b388508317062c1ac44cd87b221e4266447f895611fa3adc0d701ba1d6a453c8a708c1123e26583ff04c50ebe08e83ae8887059443d43af875e0c1c1b281c502c60c3c0c2848f0972110a25ec1c5097923160ed820303f5230e227846690c321841d248c18056230402f44c382f611b225ec163035112462558490880f12dc203802a887300ac21c811e8977123c25c84c4884312ec21044af898612bc1d24435822210d4212441b897a106a460c58f080922fe04c80b290eb032405a441190ea104222dc4b908b522f61d784b1897212c41d248bb8862105625d8414886b12dc21a46cf846e08f4367458f897a1042243c02b024210e621c84048813118c22c42e985d200ac2048486887712dc21d458d8b1a163c02248b981220112426c84d04c522de1b383dc890b12e4242446988e211a224cc4ab093122d60e281aa899b133423083e787a60f9c1d08214916705ec25f487b87aa08c443d448b8986122a43fc30910fd22c61d9837707c922be138831e915b0cc41c848ab886210ae25d842a9153102401544018802110224fc37107c90d4624f835087f70fec26048a7880212fc1ec48a584aa0e241fb48a380ee0b2244fc89f09090fae1e983ea891b0edc1f443fd87fa1232224c25707ed075643c844883a7075401d81d291430dfc1e983b7049e0f9a44fc4b909a50f5e1e983d7110a22761e983b306ee0f9a191c30906450f861d483e09137054c0a68314913307341c84897892e134a44ac3b505f20f92449c3911123130426184a4911f212c251487386da21ca446c2cd0591222e1b8888987a60f9a443c1c70725221643c84cc889b113424bc4b9092d220e0b381a89103058c0e381a890ff09c4191487d8126075a43dc1df04290f961e983e490f3133c25f444f8956113a09ec13b070a04f243bc02b08be1026250840890eb12f4219487382de0d62438c38306b121be013827a90db009c0a8804490d705ac434c36d06b1219e0f5821080cb004c0324439897a10e2431c02710c521960a68027022a04f2431c13d0006011223bc4bb08ed09461e983b704a20fb21efc86307be12fc2008461095a08541a683a490c70d141a383a5042a218625884b908c9217e01c82ea90bb0e2c165417b899e11820bcc17902f6001a318c10b0c61216e07d81b301f10c16173830490b3109425b841888df059410c43ff87fe11ba42bc3dd068e085242ac3ab06ce0f62429c4d108c7130c231485183ba0852427c1c506fe090413183e7109b11b4425c4cf0999212601c803f03b1) (ReplayFast.packedGroup 6 0x6ec14e832890cf0cbc1c840c590ce02d406281f0923f0edc425817b11120d2c43d491d86c60e9c187478186ea1e0248dc371039a06c21b2c1c502c60d92486c167119622cc43d490587b212fc0bd8237076e21ec1a584c2915b072c456464982c6071c3248365088f111c2654901921a22cc25548bf86621302457c1dd117d0fd60ee83f491330d7c45742678502099a41fc29105ad20961af88988f030d7c41240f381e61e0221ac09d086920e604e8838834702ec0d142bf86fa0afa1a4c349120117261b885c88f13021441f45c7810a1e22036c08500d90206040890480b7036402d44b386f212ca254c0b9095106560ca85c68ed701443b5412180360482147c28f04d51d4e046875292330a3c13c41c1871601dc0e049178396240a485c1cb091e243a457c8af0b91242638e835f0e3d240e119841707cd23fe23484cb07b523c61a1834711fd1166257845903f52376483826a858f0e2c16348c1822a242244cc1cd10ae22464488392904b072c1c847818f020274412412586ea06aa08cc12502310bce179874890df04743ec478f850e099415b878e90bf02e4485485984f2069c13d479584ca1e52423c011050e22a2422c0bb01c2240a208c41100b9210e1498044907f01343c4483981b2012c005808b0176038400e84030856035221bc291058209e21aac8a9086e04420d1c0d701c204420cec19d06aa068a412c859016118c631881108fd7036c3cc47e185320baa3ccc04b00b91e561418272886b02ec070843501651e4e14982788f1f0b8413942678042099413341a787060ca202fc0bd00bd014e029835880db0aec078806c80d7069c0354789857201b23c0c0f309111dae046806485870b0c1ac4769870e0fda1f3c233095506de11b816507cd06c61db823d040621344444189836206dc1ac418383060d1c0c4476781760274070843501611d9606680a6828700f442f41238286044c0914763809a01aa02dc0870096016a3afc25907ed1d4e028807c88231044088407180e20b22065c10b0b6102ae06580aa8e7f08dc11e86ca8bab010401f8340824300743ba8021003e1e443c085d5064a04841e445d5803e1e0401087910baa02da384c0c9016d18c6219841b01451756020886e8ba3031405b446b865a11ac19340ff804a008c07f45cf82f208822e4c3b7111106560ca85d089670c242594195832a17542e482570b3e04242e645c9832a17542dbc3f706ae088229ac3870891133e42b889108a906560ca85cc898722bc44443e5915e0f920cac19506e2130c1f284d107f6056c2e944c385de172a24dc23d1111121e444834b042911fe0e6818488ab0d8444c41e583ca076c22a447d86760f3215fc27110aa0be426a847f057d10a62e983a90b91105e261826287eb059410a429d865e070c1c84195876e17120aec88f07c9056e1af83dc82ab0dac46e414f8c621cfa09ac1a70269048606380b6823f0144046806500f601e4086c38b10d5025e1a982ac812b0aac1ac405f8136035c052404788fa10a201cc38107ed000601c8001012a205c023884100be0c0c42240958002010c01e85b6800300e4087810b021a0424427885107e20d4c1ab809505ae244c40b81cb039e07341308000812b2104181884500be205c048c4cf05d5017e09083c50e1100e601c8261021604340848095039a07440e781cb03862254427885107e20d4c1ab805f00020b5a02fc2ff0602042c08681cd03a2073c0e5805f105a20fc06783c51182024204ac039039a07440e781cb112a01040218047021a042c18082ff00be20b441f829f10a204fc048c49b012a1faa023c29d05360f1a01cc19505a200e4428841680730654157889504fa00e416b80970122203c15e87868073065416882af102220e4085810f05fe0af43c9808f07ea01f40eb81d30072011c0a0815d02aa053c0ad817f0eca016c42187e10fd6209408f8412882f00f402181d710220bfc14d8814832b105c18082ff10a200e60ca8039007a010c14d81d7102100e6175803f0072075c1538810832b205441f81d3122606540c68534882f043c20b8486899f00fc4784417899e0424085830105fe105a2dbc85103ad105e2db89050f26105c3ca45b78eca1d9c20bc0970536105a29ac38706b1047e21d843d0226047a267c08f07ea075c01f804306020bfc427891305d620fa1fac38903660fd2243c75d0212042c18082ff1022205414d89050f0e024420bc84f05ad0cce1c382c884d30e2412c83f4824321041c68846812b007c18088430fc2044c2e7800f06660cc4243405f84c2209418087088003225401c809500020484024875f0ec216dc24d819e8003025404887970ea61e2417f805f0f2a104c15084730f1e0f143cc8289099e000429a8139866209a2090c095003601ac20c84170b1e017c3b4875f05fe1d9c15087630022101c14483c50ed5047e090811f0662080c09c489386be224a48ac81706022042489c09705ae244602181d6921f0d7c486c3ab07b1242e04c80a49213053409d490786d20c52482c04900da01742c784169207027406a80b3084a10b203dc051011a01ea1f3c84b02f60f9a480c39f074623fe444885390a60852449c89307b107960ed820303c912ee43084aa861b12ec18643a18742085247ec09d01611226026806c8673102c244833891f7)) (q (ReplayFast.packedGroup 6 0x156e19285890b16141c2ad890e8aab0dc422a4513802e006444d431b8ade141c00b80190aaa15d42bb831906360cbc1b5851306e2115444786ec8adf15bc46585788adf141c25f884b0aaa261c2b982ef0add156e25f884b0dda156a2c3c307117915ee1ad836306be25042c444ef8212040427745078af6141a2bfc3a907bd122e1af848a8af715ec277875f021213622bdc75f0a03042c08085008ac70db40cf44f58b0e042c27a45078b3615ec2b185070ad620ec49a857e8a0f05d428384f48eaf1d5c06c879c89170bb4245451786c60d9c28b41f5844607d2192c36912810a561af83d682a7054c14a832506811e9640e81e30f49220e202858f0f3303643cc485d813602f405146d7874e24e2122c3bb06f6091436b48438082010c108484183da02aa41dc2310ad5123e24788ca8e270dbc1b9871285af0a6c16b46c78d8e1ca23cbc29b1171087649f821c8e9f0dac19d8314859707140e6853683cf079c1ec40298052008c165470d908220ec15c87968cab0e04013458385260a6c16243ed91460fb442e457d82c622d21d2c3b7047a231217bc36704820e9426883fb07b90bc617882f70e9e1cd4177874485ef0bc42be85830e1a195417b872a8e1b0bbc17e865a8e0f0ea44a645838cc6040431b457d85e215f431b810b0e8d15f6383870d01fe173c2be80ff0b9e0bbc2c1470d8e0e094c42184d107f61c32421c84305de1b6c45086a090871a9445086dc8e1b0f6c1ee88e307520d9c10f86748e0f0bc438086f705de1bc2178c2f105ea095c421464f8676220a17ac8e70197032c32d42f192160bc417a864f05f61caa327c2f10cb60bd617a82ed0ca90bc638687690c9e0bc4383470d8ed21c32485c5b710871bdc0858600892b00a4421437982660de424a846310f121fe1bd887e899b0dfc1cc44b9849224d2165c38705950fb6148827a877307741d584cc87470ed417e83ec86f30ee41bc4349876a0d221cfc3bb12b10e6e1cd839f074612e2429c3a71209118611b839988c20e641ce8852873322241cc846091af09242e448af846a22ba43fc24510f204cc46181a886f30de443f463b8472242a16ac017002a07ca038c2d500e105360e6863a814f05340534883870225c4194449d86ea0d7c1ec84c7089e071c24e88d711250346068861283570dd4441801b03550c2e404830b0fb5183e176860e931308dc261491d828e24724c3c23d0919261612088ea87d70d8c1f042db85ce0b6a1d0c3eb07d20d2c1d041d586e20faa0d5c1670396232c0ea81aa93070cc4259448b85a20f84245830492db0cc44b648d385ce2052441c1cb06ea0f441ae83070466059c46584c7097e132c227848306a205ec1ff888311f6250c240821904c6051404282b5066a122406088d293030b444a14487876e121a4bfc35f07c10dde010801f06ed25f611b897b9112221447446f5898e120c3c045ff8bfe1bd24bcc3870589127e17783b5093d25de0ed83b1095d126e1db849a92eb080c48545ff821617fa4b9c2430c090b6640a87a105b22022411c25f104524e649c844286ef0ecc1bb495983be256443c49719182241a42ec07710b922ce459887892df0dcc168838e92db0dbc1c7496b82ce08524b4c1550e75221e168888692cf0b441c9496586e20e3a4b1c01f003a07fa4b0c3d506fe059c1a841bd871606f2203c28d080d06f603b81bc890f077c124848692bf059c266c4cd042925761af83d892b704cc32c41e783ce13124acc13308ca116c0fd489986e222624abc921098125561ab81a092a7131423a82da86ef0ddc1914441836e11024a8c23d0bdd19ae3358679038a1a921a4c3d30691121e4788904874b0dfc444434d86e20d7c261434986920e94258846909a6121a1a4c34d0691253e120868e91ff23fc255494d86fe090447b888892970d9c261491184661aa201ec03d122125261c4886a927f24fc11045b784ae16da335c1cd039619aa211c0990172108a4a3c2590ed125161c083268903072c240494383960dd41c949418032005c18d475f87121d7a318c0d70c61105e1b38857038a058c20b84c687bf0f4411881df077a0f7a49ac1df075224d249fc16f045911361d483d1089924f6197893b84020f320d6c01f003606b249cc8b310ad24de43b820a925312240608928926b0ef425c432d82ca073423780d902a1009e0138029065924ce0e583750432038c47d493182661272208c04b010e0364208492f86d20c4a496c09b0145108e21180b08c63026c05e8630862f0da418b492b870a21aa494c28b11a51136184844c90c30f540ef8443077a218210cc23302ce0862493c23111a12496184837906a1105e222818687eb105c1fa47f784661fda226c3b909610c860d4844d0641248e227848303520e4446bc13111ad248619781548f830e04194478b802e004c0ce476f8f161f04078876e8f1703b4074878a843f05bc111821e91db088c10d46af853209aa240c37507210b4e19d8328824f0da40938314805700ac24082d28cff0cec483466f8d5e19bc33f44938926128a357c1cd038a1aba363c8ed0d8d19be0e5866e82a30d840c340a7807e054405381f2824f049c00348a38716228a376c23d0b9105d60ba825304411b5e0b381df026611760fd81a9089e1172364c6c9046e08c436b46c98dda08f4364429d870a) (q (ReplayFast.packedGroup 6 0x4940d489430902086411f8263010a0ad40a28928862f08dc44484d108c60fec1ed839d096d060e0e6800b001e060a172c4b3112e2152128c2fd015e0b9412842d584020f3a128c2fd04a1000e00187968597000c24a41278006049a14ac0030b9d05e6001817884f3000c43640078006001a022c0030089099e3fd87f905721e0a0c0c76103021f7a0d5c233035508b61ae822c81730d8c42940a38172028a125c0d710b908fe1258932845b0dbc456419d875623fa0bbc36108fd047611e891e80db0044133403380da0c0445d80328147026405140b392fe221424f407585c210d201bc00b110500d607080b2806703c40884031819a1f8200cc0870f31005e1308822802b0db40b88061033d004e32f86470492192a004c17700ea015a001c0130012047400b8019002a149c29180030a620c6444f80310a1214dc221833b08ce14cc241836f06b5000e009811d002a149c2918003074e0f7c29640158006002400c8033002a072c018855f113e24342c440158466000c2bd801507b900ce00985650216139200ac00909960ffc131820105a9004e00a801309e900c608e82cb07a61462009c5b70a0213bc26c4003864a165408e853903960474018803503ae00542cd858b023a000c01a803700260d041c0846b002a166c019819d0782213a0cec2d5001100ce01b82788027158401a811d000604ec29c80150b361f042c8833102661f92004c11d000600d4019819d065e00242ca83170b160cc41d9859080130674197811d0026002418b83650a2e08b428c85090a22243c263848313021452116c00907560474009822d0a6e14a41b9882505a214ba116c19d065e0c5c004822d06ea0eac00988250c9215b41688580845b0d940ce832f062e0474018803503ae002400b8589059608b4437419d8012067411f83650a320ebc14a423f833a002411f83650a360ebc1eb4365823a00c401a81d706fa133211fc6f5121d067608e8013001214e429b852907560dcc267850906fa08a40ce421186da0ab2009c01300670054004811d0a76166c2cc890f097e05ec1f3856b098e120c3c0832f088a00cc0188035006e0c5c1be858d06ca1472009c11d0422004c27d81090a5d084610881cb047d004e11f8211023a004c0e585388027047411f821103860e1c0048013002e0d7c2db83f7045e137c0e5852707a6243c25f817b10f605842b1423f891e165408e85370422002416585190a2616241b189010ace14d427785028423002408e8033006200d40eb823f0a72165427082110ac2080c11c87f104ae245c2b444e1847e14140848584847f002411f835f121e132c1ff848f04c6080c27084df870e0474224852312021542247c22f0ed108fe004811d0a6e137c481848f0ace08fc29a850289bf0024101855e891f123c14a4009823a147c26f80150a9e13c429e8239006a000c09d838701be152c0e5854d001214d429f81ab06fe151c169854889e3152c08e851f0a9a0d7c2a0854505a2250c25283fb12fe150a26fc4fd02121512266c2290f150e7e118839e87a7047416581cb0a11037606e80d70eb10ece09d87c086ff059c43f424f86ba09041bf88ad111e227200ac24f0b2a0ecc0e583d300260474018803503ae1d7400a87a1049e13c4257c0db0f950f5e192858a86b7005c00c894106320d6c43343d387c60fe21d9c11d049e14e218bc01700320c5a0cec36d06be004c00b8019033a070c15682cd066f22444ae424f87660f5c19b811d049e149c29182491131093e1d9833706be093c1bb8550849f0f5c12743b387ae0df41d983d3049e14321ebc3a9074e0c942ba43d3866e0ecc0e3816306be0dc40098019049e090442b882507ae131c166855d012e248a127c337049e22621d9c33706fa0dc408e852b0a4614241d483b7047a252a1d2c3a911310df608e80310026005c01a836d02de075c0cf4377849a059c26643378aee157c08e8537075223dc450431f82660e9218dc88512b90a56192858883eb0ddc19b41c189aa120c4b2411d8636141c1e98019023a070444f81f5052a15842ca858b0ad20edc3768307075a077c25784d0852b04740e081f50636141c1d4857b052a159c482855e852b070408e850703ea232418d897f097e212c376889d125615720e0c1c1023a0c6c2838295075215842ca82d504020c7a14ac5070382047416a8201052a15842ca831f847a073442686ec852b215c25f8295063e15440ba84e0863f05ec4258507006608dc23781b70742039c1be84ff0aa602dc03b80f8852b215c25f884b0a0e0edc11e893911320bc41f441c18a0e143428d831b0752121c28784df02ea040427c411d823a142c2ca81c109a215842a68507076e0c6c18383d312ed070628386ed0ac1047618d850b075a141c0198031006a00dc1b188cb098e12fc24c8483109604740b5855b06e21bb4495855d10c60ecc14a88c711620cc411784ff12ca0c7c0e082b70aa5156e283855f076e08f448f82f111c90476285811d119612fc42585070a321bb428641e586e20e4208ec55b0a1604742b7831b075a0c1c28383d30abe0edc0f24573909611422b7c17f0a0e0f8c0188017006a07340ec83f90fb5156e2a6850b0a960c6c1d68857097e212c28386ed0a79142e18d8507002e00642ad85470632144c2a6854b065e142c1d48371099d) (ReplayFast.packedGroup 6 0x1c240318041000a2144049837d03ad010603182a7000a213c031805100aa22540cc885100fe01042d785ab0b4e167c13881cb0f0a203415d880a80830014427806300a222540cc885100fe0154020863f03960022020c461008102461158229032e07ca03fc00504d2018c427875301f101f6043805c80c7018c067800507e2213c3f0809480c70014427806307e201f40f783c9112a0a7c0ac834106220252031c0dd000a214404881d3109e0fc4384809502860b5c03f806281bb001404883f304ae08aa048c005109e0fc403e809505320d5c1a9889510a202440cf81eb025204b41a083c881b70d7c19b407d800a213c03e83f1012a0a64428809080fb00141f8807d109e025414c82eb019e233a03ec005109e0fc404a80dd02860fcc427885101ca0fc41a9807d0d5e036c00a822481cb095c0a1807e812b0d4c04a82ac81bb0a84002870900c7015403140db8622209a04ac14305ad018e38480f9053200141f8835706a62254428847f05d600bc2ea831100c6067c0a6407b918623ea029c0d70f9d00be1e0802f01ae014a03cc25d0fe901ce06d876080ab01543bf80e90f6d0196185881880af22ac06a405581c603843ba40538f420e343d540418f52035c3e9402f8782035c3d440098f42035c3e54005800a0a941538053070e0fdc017802d06b205e412d800902e6001a002c053070e0efc1fb806500820ccc1628005037201ea002c053070e00bc1df814307ee0194020825b06fa0e1c4528333058a01e40028126805f015402b876b005d0156029838700aa0334032c58305d50156029838700ae0df40a183bf078613940ec825704b2019414d82a505d60a8418980c901f20b04039894506b205f408b81f3044e12bc181805503c5019602984e504b2095c02b814306fa07641e183bf070e08ac25782c50b0607c413d88590c9e230404a405589be07342df833104f9014e3b2870900ae03741f7814300aa0aac029806480ab0f0c02b83bf01ba0fbc0a1837d03b20b5c02a80e500fe229411584af032209aa072c057077e0f0c06e83ef00aa050c1be81d905ae0e540a1837d03b209ac23881cd00c501560a182d706fa076407c84490ebe03940028055045612bc0f88359025e0da404ac495012a0c0a072c4d901f1037602b83bf07ee0d5c06e8051055203f4497887501fa0394110826b021613ba06ec14305ae0fdc02b838906ae025c14c82eb019203ec03f80e5044209ac11584ae812b089c0f1838d09f1018e1e980dd01b21d52030c7ff01da1ee202bc765033600b402b838700c1015e02b83ef033600b4030c06109fa025202bc19b00a20f0c1df805707ee00e41c4837d10fa066403182d70436097c24a838d0ffe07c4180826708d500be38480f8805b00bc01682ea83370df40a1819b05ae068408681d68343015c0cd829b05d600b41b681a102e305b40b880068337015c0a1837d03360db4156829906b20bac0b8816d005a001a0cdc38903ae066a0c8c4cf09ea13c209dc29911b9049e09d885880af0f0c02b812707de1d940cb821c824f064402bc21100ae050c1c382d7012d015e1ab814307120e1c1f783bf05320bac01680c901f601fc02b812684d7169c2d485ab0b5a122c2d94127852a09ac093822884230df40a1821105360b5c175836d021a00b40eb818f06b2005427ec16d000d084627e821089e313c407680e10f91062e0c9818a89fb0efc14c818f11b90f4e06e879a8607175c2f185c30bb224342f3421d83e60874114427d860620720cdc35312a906460cd819106b10666149827c831f063c0cc425f84be0f4a27dc3710e25078e3ec87ef03c61e7a27cc7a50fb9097e12f82611041133e26780e101ce1f1a267c7b501da1f521cac48f072a133c27ac38d09e9133e267877c80f71f0413d4051811a014426c807a89eb13d407080e70f8903c6078876c892b125440d414d8396053227ac7d101da1ec2278c7ad01ce1eea24ac2610ff50c0e130880081df0c041818812811f008c04740eb8f9600643ae40e581ca125407780eb0ed913be31e865d0c96195c36b864689cb1da41fc44e1841a0f321e9c7f304ba20121cbc023011a01121cac48f07a50d0e1cb834307290c3646583a70619009e1c2802689bf07341b244d98ebe01f2267c0f101d21f1a266c1b9118112ce1b5831284a30ed412844af8eb61d5a24ac7af01d21de2072c0e501c603843b8448f81c60384073877288ff16b400085b088e711cc322810b0b4111ce08481010bc111c631e810b0b3911ae368846b04061ae2235c70b0dce1a4c1cf86d085731e1c15c880e88c31c3415d82b70f2106060c08802888312bc3ae440182ca110c2008176886b073433343e782ca0e6213ac8db1141000e0118002827309942388473027209d215fc2bf071a0b921ebc38505a50f4e3bb80e90f59023e047804487831f2c3e9838d0fad092636882490e21093612689110df509364a7824d04921a1a1d9c3b703f50b5619782d4875f052c41c439b8f6603a43bd437d808600fc17543658cee042c2de435b83ba085208ec23d076e077c08e88f1097e0f721a8c16508c10c9644f873c86370c6c24f411982da046218cc14b123908661b5831482a305941b881cd088205420d4c39d12b902161cd816707a20d7c1ba81cb07ba131c25f84cb089e120c1a8817b07fe)))) (q (q (ReplayFast.packedGroup 6 0x5460cc8612828f0dc41b0816502a20734237817704c60e4c0a3828b018200da0d4c46307f606a409441958b9606542e2842907be174a0dac605046217d20d8c3a9074e1c8a0c5c375031506be0e5843483430f7c2fa4193846e17aa0c8c88b07460642093c193024d01fe03f82370b49038e1d4834c81b303640714139851204e20cfc08b108d066e06782ea8333042c013418b838e045a0bcc373110d056632a8387029f05c41ac414d80aa1a82095c30903b604cc101823908b103fe1c18277067a0c9a07ec1df11a210240ff40b987aa07741d884ba81430cec0ec832a812708dc241844f02ce072c4a18961056a0492042c12d0e9d00b62538480804f009c2db802c805f080c31d402d804e00b43af802f0df21d14353808503960d740cf864f0e7500be3af80930dee00bc35240938ebe024c09580b90ed208bc0a680a101fe11a426588e901d303a438d40938dd21a3c0dc83a906ea072c4ae889309960cbc1ff809281731d7c07e822f025602e40a6c6870d3a24d434a412b86be193c0e083d9097e05ec07f868707be1a7207fc879014103f601c80b90d0e1a742bf86948173028443c8469099623a438a870306f21c6a050c5590aae01ba049c93b04c5021636f86f90ebe1a9c0e5823302ce21e40cf846707020252037c2330109009e013862b0c520d7c316802d012601bc30e83b502ea087c1fc85cd0cd602e42dd4093804e17f4315862d0c3a0ed43148371062d01be013862b0bc2009c0ac85ef004e0eac31688990c51009e0378027005a024c05087490cfa0d9c0ba87210d5207144798163098e1114241818711c2016408d867d0d5207143a4874707f2074c3c0818101fa0cbc0f683ce814301bc049867d0e5e1b143a4872111e6028426284530e420eac1e886e1077a076c22681e90b0e1d0c08d867f0e79024e03780270126087c362409380de1cbc3a483ab07a21c8437080a1077a23d410181db08a2024c1a2840c81570534444406f80de1cac3968715075204ac4ae406f876a01bc013821f01fe00b4013806f043e0ed40ba83f90cd602ac33d86a706c202e612084b505aa018a055c37106be02ac1d4814e81571a5417b867280df02ac395802702f201ba055c0b90e8a1c7436088d5098a114c05540b9804e0ed4037c06f0dbe1b0c05c871e80df0dc4037835f029f130c0a6c22f01f504ae25f884b0dda1b6207fc7450cf205d417b86a481f703fc14a40b98dda15cc47a40b7869e0afa055c8f50db9009e01680270e5e02dc37d87470dc21d0c0ef80aa816f1d2437d86e1016e066a013c027045e02e437b86ef0df20dc41da814d111102e6013822f01721d1439683b511161344231814f01f61d04117872d076a222c268846309aa111436f832d10f619ec1a7812b07da1c3a095c37105ca0afc09581b10d85053e013822f01721d1439683b51116134423184d5088a03ec196892b0cf503ee35388790dbd02e6013822f031602e40a7889d09a20fec474871c8173062c01686dd017203ea0c5c027045e06d40a6c4d107f6056a095c32f066225a207dc739016f0cec1fc83c681571d24390844d098a25fa013c027005a0fe4055872f0df61d243708231105620dc41a822b04520b7441983df11f20e9c19240ab87f21cfc4158837045608a405b80ab05e60e2c03b818b037d02de0bc81a106e20d7c0da84c309a20e741d4846307f612dc37440ab833224840a6406f875204aa013c02d07f2078c05b8027070a02ac1e3832f067a0cec022806f035e03ec3a386f70dba02e439c41af8e5a1d2437c86df0e761b3c0ef81d50e3d03ee07d872f0df61b840cdc73d074e0f7a07dc35f02f20dc40d783a70de608dc1f3806306ca070c0df40ab845220ac05586c90f4e02840cd86c30d6a1b1425c86b0816f0fe40f1824d105608a410780b701f5078e1fc802d0795076648c84b283ab0eb41a441c187520e9c38c41af86e205e41af84c312ba0f940d784c709060e3c16688a283731b2c11c868e833f1b7c3a0837f0d4d014e02987a6812311a4265815a805b00b43af80050d4a16dc37b802f8466067a016c02d02860df40eb870910b500b6016802f0c5a187430986290c560dc41da835f075226242fe8295045e130a017c3f9005a1d94004802f02ea0a5411780910e561d1c38e87450d4a0ed4383409183961a9c34a86a9074a1a1a017c3f90122233c25783c5054e00bc0d0409187f2050c016822901220f1402281a1053600ba048c0910f4506d644585c9076a1b620cdc19b0e2906be0d786ef05f21b9a0d7c249090e0be436c41a18e8e1cac3a2871d0dba12e437b419f8e561d1437b86dd126a1c72071c0e30101066e05086be83331d143a0814d06621cea0cbc3b503230edc2f6417d838207520bcc3b5076e1b620b9c9870d9905761b38350808b083c022415992a218b20a6c6df0e8209d4353412f8d321c8c48686d482570eac35d4129846625aa022c20d0089049e0d781b506b1045e1af889102b500ce026803281fb11043d040f1891e0e6c07680f0806b027401a40e983960dfa072c10b0ba500ce045803281bb0d8c1864035817600d2028c33f00a102561ba8922806f021c01b40938756079a03fc23512e501e61ee83a912a5005e00b8079100d018e445888f03c901560e581cd0cd101460958218808305741c940058eca) (q (ReplayFast.packedGroup 6 0x3c32581650c8e21ec23484cb02b61972007c00f0cbe191c1db865d0cb60dc411e897b01d1003e32e865b06c207340bf83d1114a19040e9816306ea000c07483a911e6036c20b80fd1126131c166805902360cbc227800f0ed200e41fb864d0cb20d4c04b892505620c5414782b31019003e32d8375045e0fbc24e84bd12b6191a006c371046e051c22a400b838a03f2004c0270b59000e3e5800b102a000c3b2800880070034005881503360044006800b102a0f1440c80b905360a6414988111012203c001811f0b621e1c15c878902721062006c00b102a000c00688750f79003600b87f5003a004400588150006028c05c87650f4200342d6811f054e1e1c408800f003e108c079842704120b3c454400f8022000c0518203040a24b4007841e8023002c40a80030eba004406688df0f7a006c3fa82eb0016205413f829b053e20441d788188037000c00588150022237c3de875d0056010c13f829b053e0a4c4088819107205240a287db022a1f9a008c75d0096002c40a8003014602e43d0809b00361ef4010802b04fe0a6c1498811101e03ac41c8413081e109420a842b0162171c06980110f0d00ae005819b1029008600d87bd0f421d7400b80b90fea1fac00cc4130032109400f401b801601f200cc413083a080c12540178116021c01a88108023081411887f5100e039c1e288188017000c40b800b05be1ef446f80090006205c17f80b90b59002e05c881705fe194c001c02b00222454008801b0f0e002c00180cd002e1ef43e582a70eba006401084128023005c3de801b0f0e002c06f80311022000c06687a1006610dc2548011101d00ce3d08421086200cc0438035854e1d72019c0170f7a068c3e54031902e005c3de80310f42022c06f87cb001218c43b38075101e0a4c0cd82030fe900c640b87cb019a005c3de80bb01be00c400b87bd00361e1c005808d072e0b2c14c880f10120b843c780470069005e00b80488057205440b82ff004d005e40b809f002e022c04388110eba0a8c015881505b20bfc074402b8016032409e40178056006c3c387cb01ae02f440b80f50016037c088801705fe0c04063881500062042015c0bd013e205c3e580df0866106c02f802b102a0b6417f82a9006310443ae402b80361e1c40b800b0192000c4088301004d006e01587ca801f006c007402b80ce03e42e8802b0f7a1e8404d80bd0012020c06f8031091210542188817022200cc17f8811102a029401b40318f4202f4004802b0f7a020c06f80310222205c01982bd05fe20444078815052200de06482ea80631e84004809b009a037c02b402b8f420024041806701be1d4405680f7045e00ac21884210132007a015c7a1013602f4004804d0106037c0888021085a0352010c7a1017a002406f841d084a017c4968035003e0b9c0f08203102a1fd4067884305d5007e05d88fc80171f2c00582a7122a009a007c2a7055220440cf88088017003c10080df0eba012c00587cd0032103c215801701ea1ef404e80d480171e1c090875d0016003c0a0803b01be030406c8411006e0abc167883f102100461708816801700443ae880f0042003c0a080c1001620441508809050200dc3e5400b810e002c4078021050600c4054802a8023203c00782a70552204440480c10116007c0084031901e007e15b88168023008414380110282100c23b806d007e010c3ca802b05d6234a007c7f502be00c402d81570fb6003c01d8043007e09e43f3801f00d62044045814100ca037c0cc835501530c0440b407d8e122052035c2a70061016e40c828b051206fc40840318f9a205c3fa875d010e055c3ed800f0076010c01f82790fce007c0af88190282037c03e881500620a2409d88088063037c0a087f50076010c01f82790fce007c0ab87db001e1d74043803100ca08bc4548405083e10bc2c787cb0eba1fd4025805b030221043d0809b04960fd40694065817602f43de80498ba21e82018c75d010e055c3ed800f0076010c01f82790fce044c00f815f1032050406f880700921e1c40b87cb0f9a01f440a80c3017e02f43d0803100ca01ac209843b0246078405440c385160a14408880f05821e4a05fc7e7003e00da03ec0c3051a0bfc1aa406b8eba012c03e4049810e1f9c00f8819009201ac20c843d026a07dc3de8709102a030c20340a58f4209fc14d82970522205440482d9101e02fc13282bd05ba09cc23c841b033202920dfc2a3101100ce05e80d7006504f604580831022000c3c340e7829205143ed84cd0fcd02e640b80e70f95028e05d80bd0f7a237c3d04099809a02642188433082a1084215841b0ec612a406980a310be0ef405c411590ca045409e832683730dec0998320830b0c04418415192ba131c25f844f02f608fa07ec36710ae111c0c2407b846601ec09440e982a2040430940d1804e1944068871f004e19443698715015e0ef438e8005048e077c484821701fa2204233846502620e9c241845b0e3207f407483d704020e2438d83cd03720dbc197870308aa043433941b98e3a119c241837303720cbc22a886b0ce506e6369871d03721aec23484cb11961c640aa86730802046c48341ab8e3a15c434a80e903561c620a8c1510ca106e60a886510372119422d86d311de1c520dcc8af0c2503a634a86d30c9e03a20bbc3a712b9) (ReplayFast.packedGroup 6 0x90c01f804f81f617aa022c361039a0794251884b00c60ed4026402b8c46013c2fd8625008a00ac2f6404f80a2188a022c4bf00ad00ae11881df0c4a189c22b817b10f2249c43d8443032a013c0b0834b02d20e24022815b099601541ff862104c60eec0e181fb03fa04c407081bb04b200aa022c625008a015e4bf8610808b0804002861d079a0cbc2dc862506be131c241896f008901562638483092218941af800509d613b402a820104060814103847d0c3e0e9c1e6832f07220e3c06e830f03a20a1c21c4055863a132c1ff84c709060694312835f09d613b413181cf03a2015409881370f820f5c14e843f065e187c12c838f01ba00fc14381050815015642281f88093012430e40518bf618941b8819712fa1842026c6ed0bd90126084803e808b0434304401f87f2007a012c101004900a61b88028807f16c42d9803f097e212c01580450b69011e1c28328808b1bb42d1403f91d216a201ec10d032900ae022822f001e00fc2ce85b3007a0e742d88005008e229401585a4808f07340ca81d301de062a01ec5b1007e16742d98857098e120c0078367039a00842d3803d0b5101163b485a90b4e003c2d9803f0b3a0d9c47484c709060fdc1c485b102f2065201fc03f043e16cc2d085b1007e168c021c02f008100fe01f8949032900fe2d285b10b66135c26d806e807b00f401f85a50b6615fc2d5403f807e01064528194807f0e1c11c803f0b5e16cc1d4849d10e6167201fc2390b6625fc01784c70b42113c10f89310b39008e0118170807b168c012c10b001d008e0118025021600e201dc76503e100e6013800e80630dc4020402d86ba25b2014c1b709461552012c02909ba008e011802501e100a6011802501f100861b98966803f074c3378002803707142e0401383960652005c12f0dd5001e00385b70ed20964009864f00161ab437f86e50e6a1c9c3a583d503be0ef418383ad0962119443c400b8ed20964009864f000e16dc00586cd0de21bac37b86fd077a0bc417383eb098a132424283fd05c6007c182400b8ed20964009864f000e04bc00586a10db62434398400b8ed20964009864f000e06c407f822f00520e1c00d86dd0d1a1b8c173816706c6067403c86b3013e01c4022800a803706c41ef40138ed2096400385b700261ab437f85970b261b9439a874d0e4e1ccc099837b0612077c1ea8879073e0dfc2338465040a081c0e484990962130419183ad04de0ce2009c76904b2001c2db80130042006c35086db116623a2010c6d50e4a1a644868879073e0dfc39184670406071424c86bd12ae19d200dc3a907be005e36e810b0be1002e0f881f30236063c005867080270f4436686910de217fc37586f70e660bc41738133075204ac35b884f00260f0c0a1837d027e075c3f482610fc5004e09987ed014e04fa003c947070e004c00b8007002b072c0164007802a004c00b80070062131c24181d3006212fc0bd81c3070e00e41af839100360cc4010401b80361a22010c3870036008201cc34b06de21ec010c0210d1500c64bf81770d2d001e1c383f7045e005400b801301be001c018897f098e12fc2658491090605ec1ff8263018200f434485210a4a1a1c18c810f0072045c1a1834b066a21dc01d403d86be21ec1a58393004e00e600280ee806306ac0858194800f0e1c00a80170026073400386970d06199c46584bf02f6006e01c887a800f005c00981cd000e006c0108664803725fc25f817b070e21ec2bf816110d20532003c017002625fc25f817b098e12441d481cd00520e1c00a835f000e21ec2bf816110d20152003c6890cca1a2c198830f023600c40034015802e004c1c3801b039607344a3864f00520054333836b029d00560e681cb038600f4332868b00a204fc01f81dd02321a040968007802a001a01fc97f098a1134342403d92fe13141d481cb07aa077c2bf88d90d3d00ee1ad887b041500b61af8375046600b200dc01700260d7c1c383f7045e006c1ba802d805a0f641ce807b0252019c2338483111a250a016c167098e113c2418125116e250a00dc75f0332065200bc013070e001400b80270ed208bc00d837502ce072c085802d03be00ec319862505a611f41de81310402117201dc1cb003a24f4122402d807a009a00dc76904b200b200bc01307aa0e1c1fb875f045e00ec36f86a70e761cb400d80d103be059c0e5830706ba0ef41d68016807700ec01ec10b0be500ee009838703be00ec1ba81cb10f201ec233806709060b24166810b006a250a01dc01303be0e1c1fb822f0ebe0f54351869b0d560ef418383ad09622184232866d042a00e60b08868806b0d7431740338ffe0bfc3fe403186da05b41ac401b8dbe1a9c3a0801b0e7500b607286a68057059404882148027009c085801280430db40ac401f84da0b344bc401d8776072c26081b9092e0d1c01640138b6e004c301401b917e124c1164017812a12b2009c76904b216dc00985d9032a00bc2f54013804e0d7c3b482590b6e0e1c00285f907c2131c241819506be072c3c08943065e0b3427083cd041e03bc01e808f0591003e32e86470026003c31e80e90b5a23a4262845311ea087c322401381d2196c00b865f06e2004c32e897b076a194a00bc64b0c8e003c31e8017097e05ec43c89490c81005e32e865b002325fc074400f8cb6))) (q (ReplayFast.packedGroup 6 0x4c129801b02de065431c802903961354241836d002a18cc43880a10c1a00140108008802b000400386390052134c22d800f002617cc00582530036065418f821f0045004e00a800e801b00c4027801080170fe400080078b6e003a001c8e70032001c10982f1002e003406585b70e52261c26883fb02ea0fe400188d5043e00da003c00f0032005c00687170dd6047439480070ebe1c1434c800b06f2193c392400383a6000a006c01d0426004c006401d85ea242c00c83a907b612fc42582f1004e00641d483db097e212c2628475003e05d4473801d0cc5007e473801f0c862614331401f803e03ec11788eb091a1a3200fc019001a0ea439b801f05b6087c363402782e61c0200ec84b130e040a006c00d0071006600c8661033218d200cc1010c69005607d80008007012c001401382160002002c35f0069000600083f90056004c45380070c6a002430682d105da00143af81950c32072c1738813122620f2000c009002600540008634802b009c00985f30026002431c8051046e229c0ef802b076a0bbc1f484d308b6135424180430c6a005416682d10c1a0064197801d0c660214317835d090207940ca81c302d601dc0de8153058d007600e88a3032900661e48155040218bc1d98131034e18cc127803c802b077c11b83b505de0fa4269845b09aa126400a860d00320cbc1e48155040218bc1d9830706ba260c09880930c66011c0ca401985de05f4172835d0c6602143174015846e0fa426a8483002a0f1c1978343039600f200ac1df046e0fa4269845b09aa120c00a83c9065e23c40be401584020f141d98155026218bc0d3802d0c65004e004801500a20d7c00c8013032a08cc0e583750352042422584a5007e06b4010800709ce01ba009c0191292004a00cc051006600640ca403386be0ddc27984f700dd0066028801307f2043401580190092010441b4019925613ec1fc801106be08bc0938003009a02cc1cc8615016e181a00ac61700a223a425f817b021200fc00a85f110f2011200ac17b1096014431b801500320e82009c03b001200cc115805100a6065400981d30fed00ee1fc80428067010c1fc8043045e08ac028803304b2003a019c1950026074c02a84ab004600ec019405588d2132c0ad84a10b81014e3af800e80a30024028860500a6001c00740538bee180c30085f9091600aa028c6030bf20ea4015831b0c01012e0d7804a809f088c011404d8c72186c1d481a08017002c39340158c6e08dc300400f804a0054007404b8d32071433a403b878600ea024c2ef0c1d010e1158010808306d411e8192806f0664011c5e5001217742f380230bd202cc2ef402784520042011c5dd0012177c2f285e70916176c00384728037074c0018013832a004c00d401d8472007200cc2ef00550046008882f004e0bfc418401582120022008c7cf006e1e9c06b8011105a061400440118536005400887cf00461f0c07082a70ec2012c01b87a70336207c00c805c802b1f3c01b80150f4d00de418802705fe1d94417402780461f0c41880ed0071008e0118037004e237a01bc05300460022008c08700221d82011c83106020bfc416882f053600da00ac2a700e500460458089010620b4401878d0ed60db40c682c303121d4a006c101001300440068009004608aa004c00d008616ec004861d004e17f431481cd046a005430582fb0ffe20a442481d3036602d43b74015801a17f40048235008616ec31481cd004e187400880410c560e1c00a81950bde0314057876f00c206cc3df40438022008e0218387004621a2021c0090c1618a41b98011001a17f43158949032a054403481cb073a01ea008c5ef0c5218b400685fd0c56235c26883fb0021010600685fd008206542f081dd0c560eac314835f0466257a020c0410b76252431585e1075600342fe862d090e17ba020c00d0bfa05942f0862b0c520d7c1dc85ef001a17f41238008801b17bc00480430b7618ac314835f001a18b400284a1039a08ec26384cb09060ffc1318201079a0cbc2408040801b010c2dd800d0c51010e021862d0c5218ac10f8048808717bc314862b008608bc12a819512ea087c2f040438c5623b42f085ef008618a2007c00f021600fa024c0310bc101163af81948063243c25f884b00531bb401486ed06e20f8c01583b5111208bc11b804f00fd00a61b88029007e090c1d185ec80530dc40cb80aa801b00c42688371001a05740268029076a0114024803e806300c4006404586e20112026c00d06e217b4022c49b09a200c61fd84a0801b18940148009093e134423184d50906113c2228361039a0ed4177803105a20b34022803f009a06540ba8029007e228c274800d0bed0136014800905a20d840e683710482058c2be8081030d0116014803f06e211b442581b70dda01141da8049911208bc027404588da212c026402986e2090c014846d10960642014c02901be0122014c243076a00a448d88cd01c604240224029805217cc1218371074613441fd84d5093211141b081cd076a0bf4018828b121e232c1318183020a041c0a5820b08be11ec0fa88a8808b090c1b883a309aa11140148361039a0ed417e803105160d341318183073a0414083814b008a138c49b40458746134c22d83b504a2258c174402986c207340f284a310961bb40148045045e) (q (ReplayFast.packedGroup 1 0x66401240018006002c0008007001e004c12981950036001400485f5002200bc0274009800a0004005800f0026094c006801a800b0004003800b001e) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13956 : (runProg 6 (evenMask 217) (s13956,get4 s13956 0) p13956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h77 h78 h91 h96 h102 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u110 := (R (R (R u109 (R (R Z2345 u77 77) u101 101) 109) u111 111) u125 125)
  have u105 := (R (R (R u109 (R (R Z2347 u77 77) u101 101) 109) u111 111) u125 125)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u102 Z2376 102) 109) 110)
  have u106 := (R u110 (R u109 (R u102 Z2379 102) 109) 110)
  have u126 := (R u110 (R u109 (R u102 Z2382 102) 109) 110)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u109 (R u105 Z2121 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2126 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2128 105) 109) 121)
  have good : Claims4 f s13956 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7650 u30 30),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1394,Z3341,(R (R Z4822 u78 78) u120 120)⟩,⟨(R u4 Z335 4),(R u4 Z1822 4),Z3696,(R Z5193 u91 91)⟩,⟨(R u32 (R u16 Z761 16) 32),(R u16 Z2463 16),(R Z4094 u112 112),(R Z5583 u120 120)⟩,⟨Z1088,(R u117 Z2843 117),(R Z4650 u112 112),(R Z6970 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7703,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R (R (R Z1499 u77 77) u89 89) u125 125),Z3422,(R (R Z4871 u78 78) u107 107)⟩,⟨Z459,(R u110 (R u102 Z1961 102) 110),Z3823,(R (R Z5281 u107 107) u120 120)⟩,⟨Z887,Z2635,(R Z4193 u91 91),(R (R Z5773 u106 106) u112 112)⟩,⟨Z1126,(R u57 Z2922 57),(R Z4735 u78 78),(R Z7117 u64 64)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7841 u64 64) u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1562 32),Z3527,(R Z4930 u112 112)⟩,⟨(R u16 (R u4 Z563 4) 16),Z2010,Z3874,(R (R Z5399 u112 112) u120 120)⟩,⟨Z970,(R Z2715 u120 120),Z4270,(R (R Z5845 u112 112) u126 126)⟩,⟨Z1181,(R u124 Z3096 124),(R (R Z4764 u78 78) u120 120),(R (R Z7254 u30 30) u111 111)⟩⟩,⟨⟨(R u102 Z264 102),(R u32 (R u16 Z1623 16) 32),Z3589,(R (R Z5052 u120 120) u126 126)⟩,⟨(R u16 Z706 16),Z2207,(R (R Z3990 u78 78) u91 91),(R (R Z5493 u91 91) u112 112)⟩,⟨Z1023,(R u53 Z2757 53),(R (R Z4362 u91 91) u126 126),(R (R Z6847 u30 30) u64 64)⟩,⟨Z1288,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z4792 u78 78) u112 112),(R Z7556 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7666 u64 64),Z35,Z35⟩,(R u32 Z1405 32),Z3355,(R (R Z4850 u78 78) u107 107)⟩,⟨(R u16 (R u4 Z351 4) 16),(R u4 Z1834 4),Z3756,(R Z5216 u91 91)⟩,⟨(R u32 (R u16 Z768 16) 32),(R u57 (R u53 Z2518 53) 57),Z4122,(R (R Z5723 u107 107) u126 126)⟩,⟨(R Z1102 u30 30),(R u117 Z2847 117),(R Z4678 u120 120),(R Z6991 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7738 u30 30) u111 111),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),Z3430,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩,⟨(R (R (R Z491 u73 73) u78 78) u106 106),(R u110 (R u102 Z1968 102) 110),Z3829,(R Z5297 u112 112)⟩,⟨Z901,(R (R Z2661 u113 113) u123 123),Z4210,(R (R Z5785 u106 106) u120 120)⟩,⟨Z1151,(R u57 Z2952 57),(R (R Z4741 u78 78) u106 106),(R Z7162 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z1566,Z3536,(R (R Z4962 u91 91) u120 120)⟩,⟨(R u68 Z581 68),(R (R Z2027 u101 101) u111 111),Z3878,(R (R Z5421 u91 91) u106 106)⟩,⟨(R u4 Z986 4),(R u53 Z2726 53),Z4294,(R (R Z5852 u112 112) u126 126)⟩,⟨(R u32 Z1190 32),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z4774 u78 78) u106 106),(R (R Z7340 u77 77) u111 111)⟩⟩,⟨⟨Z301,(R Z1735 u38 38),Z3596,(R Z5064 u107 107)⟩,⟨(R u16 Z710 16),(R Z2268 u60 60),(R Z4007 u78 78),(R (R Z5544 u106 106) u112 112)⟩,⟨(R u53 Z1041 53),(R u117 (R u102 Z2785 102) 117),(R Z4414 u126 126),(R (R Z6882 u64 64) u111 111)⟩,⟨(R Z1313 u30 30),(R Z3234 u64 64),(R Z4798 u78 78),(R Z7585 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7677 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1441 u91 91) u96 96),Z3373,(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨(R u68 Z367 68),(R u68 Z1851 68),Z3780,(R Z5231 u120 120)⟩,⟨(R u16 Z780 16),Z2602,Z4146,(R Z5737 u112 112)⟩,⟨Z1110,(R Z2881 u64 64),(R Z4702 u126 126),(R Z7021 u64 64)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u32 Z1554 32),Z3469,(R (R Z4894 u78 78) u120 120)⟩,⟨Z514,Z1978,Z3837,(R (R Z5320 u91 91) u112 112)⟩,⟨Z917,Z2667,Z4230,(R (R Z5803 u107 107) u120 120)⟩,⟨Z1158,(R u57 Z2956 57),(R (R Z4747 u78 78) u120 120),(R Z7182 u77 77)⟩⟩,⟨⟨(R u65 Z202 65),Z1572,Z3563,(R (R Z5014 u106 106) u112 112)⟩,⟨Z602,Z2038,Z3882,(R (R Z5457 u91 91) u112 112)⟩,⟨(R u68 Z1004 68),(R u53 Z2736 53),(R Z4314 u91 91),(R Z6489 u64 64)⟩,⟨(R u32 Z1202 32),(R u57 (R u53 Z3110 53) 57),(R (R Z4780 u78 78) u120 120),(R (R Z7385 u77 77) u111 111)⟩⟩,⟨⟨Z316,Z1782,Z3620,(R (R Z5098 u91 91) u120 120)⟩,⟨(R u16 Z714 16),Z2408,(R (R Z4042 u78 78) u126 126),(R (R Z5555 u107 107) u120 120)⟩,⟨(R u117 Z1059 117),(R u53 Z2808 53),(R (R Z4561 u106 106) u112 112),Z6908⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z4809 u78 78) u91 91) u120 120),Z7634⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7687 u64 64),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1471 u30 30),Z3385,(R (R (R Z4866 u78 78) u106 106) u126 126)⟩,⟨(R u1 Z389 1),(R u68 Z1859 68),Z3789,(R (R Z5273 u106 106) u120 120)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2610 u113 113) u122 122),(R Z4174 u120 120),(R (R Z5768 u106 106) u112 112)⟩,⟨Z1120,(R u57 Z2914 57),(R Z4718 u120 120),(R Z7036 u64 64)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7822 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u32 Z1558 32),Z3489,(R (R Z4903 u78 78) u126 126)⟩,⟨(R u4 Z548 4),Z1984,Z3861,(R Z5366 u112 112)⟩,⟨Z941,(R Z2692 u60 60),(R Z4246 u126 126),(R (R Z5839 u112 112) u120 120)⟩,⟨Z1172,(R u57 Z3013 57),(R (R Z4759 u78 78) u107 107),(R Z7228 u30 30)⟩⟩,⟨⟨Z228,Z1599,Z3574,(R Z5037 u112 112)⟩,⟨(R u16 Z654 16),Z2151,(R Z3974 u78 78),(R (R (R Z5474 u91 91) u107 107) u112 112)⟩,⟨(R u68 Z1012 68),(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),(R (R Z4343 u91 91) u112 112),(R Z6767 u77 77)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z3180 u30 30) u64 64),(R Z4785 u78 78),(R Z7502 u30 30)⟩⟩,⟨⟨Z328,(R (R Z1813 u97 97) u107 107),Z3644,(R (R Z5174 u112 112) u120 120)⟩,⟨(R (R (R Z753 u77 77) u80 80) u111 111),Z2418,Z4050,(R (R Z5570 u112 112) u126 126)⟩,⟨(R u117 Z1067 117),(R u53 Z2818 53),(R (R Z4582 u106 106) u126 126),(R Z6923 u77 77)⟩,⟨Z1362,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R Z4816 u78 78) u106 106),(R Z7645 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7651 u30 30) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1395 32),Z3351,(R (R Z4824 u78 78) u126 126)⟩,⟨(R u16 (R u4 Z339 4) 16),(R u4 Z1825 4),Z3710,(R (R Z5212 u91 91) u106 106)⟩,⟨(R u16 Z762 16),(R u16 Z2472 16),(R Z4106 u120 120),(R (R Z5710 u106 106) u112 112)⟩,⟨(R Z1097 u30 30),(R u117 Z2844 117),(R (R Z4658 u112 112) u120 120),(R Z6972 u30 30)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7704 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1531,Z3424,(R (R (R Z4872 u78 78) u107 107) u120 120)⟩,⟨Z461,(R u102 Z1963 102),Z3826,(R (R Z5283 u107 107) u126 126)⟩,⟨Z888,Z2639,(R Z4194 u91 91),(R (R Z5775 u106 106) u120 120)⟩,⟨Z1128,(R u57 Z2927 57),(R (R Z4736 u78 78) u91 91),(R Z7127 u64 64)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7842 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u32 Z1563 32),Z3530,(R Z4933 u120 120)⟩,⟨(R u16 (R u4 Z564 4) 16),Z2013,Z3875,(R (R Z5401 u112 112) u126 126)⟩,⟨(R u4 Z973 4),(R u53 Z2721 53),(R Z4274 u106 106),(R Z5846 u112 112)⟩,⟨Z1182,(R u124 Z3097 124),(R Z4768 u78 78),(R (R Z7256 u30 30) u64 64)⟩⟩,⟨⟨(R u102 Z270 102),(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3591,(R Z5053 u120 120)⟩,⟨(R u16 Z707 16),(R Z2210 u41 41),(R (R Z3991 u78 78) u91 91),(R (R Z5495 u91 91) u120 120)⟩,⟨(R u53 Z1027 53),(R u53 Z2758 53),(R Z4366 u91 91),(R Z6862 u64 64)⟩,⟨Z1302,Z3211,(R Z4793 u78 78),(R Z7575 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7667,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1418 u60 60),Z3357,(R (R Z4852 u78 78) u112 112)⟩,⟨(R u16 (R u4 Z352 4) 16),(R u4 Z1837 4),Z3759,(R Z5217 u91 91)⟩,⟨(R u32 (R u16 Z774 16) 32),Z2576,Z4126,(R Z5733 u112 112)⟩,⟨Z1104,(R u117 Z2848 117),(R Z4686 u126 126),(R (R Z6998 u30 30) u111 111)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7740 u30 30) u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),Z3441,(R (R (R Z4887 u78 78) u112 112) u126 126)⟩,⟨(R (R Z492 u78 78) u106 106),(R u110 (R u102 Z1970 102) 110),Z3830,(R Z5301 u126 126)⟩,⟨Z903,(R (R Z2663 u113 113) u123 123),(R Z4214 u106 106),(R (R (R Z5798 u107 107) u112 112) u120 120)⟩,⟨Z1153,(R u57 Z2953 57),(R (R Z4742 u78 78) u107 107),(R Z7172 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z1567,Z3538,(R Z4972 u112 112)⟩,⟨(R u68 Z586 68),(R (R Z2029 u101 101) u111 111),Z3879,(R (R Z5424 u91 91) u112 112)⟩,⟨(R u4 Z990 4),(R u53 Z2729 53),(R Z4298 u120 120),(R (R Z5858 u120 120) u126 126)⟩,⟨(R u32 Z1191 32),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z4775 u78 78) u107 107),(R (R Z7342 u64 64) u77 77)⟩⟩,⟨⟨Z302,(R (R Z1762 u97 97) u106 106),Z3613,(R Z5066 u112 112)⟩,⟨(R u16 Z711 16),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R Z4013 u78 78) u107 107),(R (R Z5547 u106 106) u120 120)⟩,⟨(R u117 Z1053 117),(R u117 Z2786 117),Z4418,(R Z6883 u64 64)⟩,⟨Z1325,(R Z3235 u64 64),(R (R Z4799 u78 78) u91 91),(R Z7622 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7679 u111 111),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1447,Z3375,(R (R (R Z4861 u78 78) u106 106) u112 112)⟩,⟨(R u68 Z372 68),(R u68 Z1853 68),Z3784,(R Z5261 u112 112)⟩,⟨(R u1 Z814 1),(R (R Z2607 u113 113) u122 122),(R Z4150 u106 106),Z5746⟩,⟨Z1117,(R Z2883 u64 64),(R (R Z4713 u120 120) u126 126),(R Z7026 u64 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7781 u64 64),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 Z1555 32),Z3470,(R (R Z4896 u78 78) u126 126)⟩,⟨Z515,Z1979,Z3839,(R (R Z5323 u91 91) u120 120)⟩,⟨Z935,Z2672,Z4234,(R (R Z5807 u107 107) u120 120)⟩,⟨Z1163,(R u57 Z3010 57),(R (R Z4749 u78 78) u126 126),(R (R Z7185 u77 77) u111 111)⟩⟩,⟨⟨(R u65 Z207 65),Z1593,Z3566,(R (R Z5022 u107 107) u112 112)⟩,⟨Z620,(R Z2052 u38 38),Z3883,(R (R (R Z5466 u91 91) u106 106) u112 112)⟩,⟨(R u68 Z1006 68),(R u117 Z2737 117),(R Z4326 u91 91),(R Z6730 u64 64)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u57 (R u53 Z3116 53) 57),(R (R Z4782 u78 78) u126 126),(R (R Z7387 u64 64) u77 77)⟩⟩,⟨⟨Z322,Z1787,Z3635,(R (R Z5150 u106 106) u112 112)⟩,⟨Z716,Z2409,(R Z4045 u78 78),(R Z5566 u112 112)⟩,⟨(R u117 Z1062 117),(R u53 Z2809 53),(R (R Z4562 u106 106) u112 112),(R Z6914 u111 111)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R (R Z4811 u78 78) u91 91) u126 126),Z7641⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7691 u30 30),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1495 u89 89) u125 125),Z3413,(R (R Z4867 u78 78) u106 106)⟩,⟨(R u1 Z392 1),(R u68 Z1862 68),Z3797,(R (R Z5275 u106 106) u126 126)⟩,⟨Z864,(R (R Z2611 u113 113) u122 122),(R Z4182 u126 126),(R (R Z5769 u106 106) u112 112)⟩,⟨Z1122,(R u57 Z2916 57),(R Z4730 u126 126),(R Z7056 u77 77)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7831 u64 64) u111 111),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u32 Z1559 32),Z3491,Z4904⟩,⟨(R u16 (R u4 Z551 4) 16),Z1986,Z3866,(R (R Z5375 u106 106) u112 112)⟩,⟨(R Z964 u91 91),(R u124 Z2694 124),Z4250,(R (R Z5841 u112 112) u126 126)⟩,⟨Z1177,(R u57 Z3014 57),(R (R Z4761 u78 78) u112 112),(R Z7235 u111 111)⟩⟩,⟨⟨Z249,(R (R Z1600 u91 91) u96 96),Z3575,(R (R Z5038 u112 112) u120 120)⟩,⟨Z657,(R (R Z2159 u41 41) u46 46),(R Z3975 u78 78),(R (R (R Z5477 u91 91) u107 107) u120 120)⟩,⟨(R u68 Z1013 68),Z2753,(R Z4346 u91 91),(R (R Z6769 u30 30) u77 77)⟩,⟨(R u57 Z1239 57),(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4788 u78 78),(R Z7511 u64 64)⟩⟩,⟨⟨Z329,(R (R Z1815 u97 97) u107 107),Z3645,(R (R Z5176 u112 112) u126 126)⟩,⟨(R (R (R Z754 u77 77) u80 80) u111 111),Z2419,Z4054,(R Z5571 u112 112)⟩,⟨(R u117 Z1069 117),(R u53 Z2819 53),(R Z4586 u106 106),(R (R Z6929 u77 77) u111 111)⟩,⟨Z1363,Z3331,(R (R Z4817 u78 78) u107 107),(R Z7646 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z7658,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1399 32),Z3352,(R Z4825 u78 78)⟩,⟨(R u4 Z341 4),(R u4 Z1828 4),Z3719,(R (R Z5213 u91 91) u107 107)⟩,⟨(R u32 (R u16 Z764 16) 32),(R (R Z2475 u46 46) u64 64),(R Z4114 u126 126),(R (R Z5713 u106 106) u120 120)⟩,⟨(R Z1098 u30 30),(R u117 Z2845 117),(R (R Z4666 u112 112) u126 126),Z6975⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7722 u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R Z1547 u78 78) u96 96),Z3425,(R (R (R Z4874 u78 78) u107 107) u126 126)⟩,⟨Z462,(R u110 (R u102 Z1964 102) 110),Z3827,(R (R Z5294 u112 112) u120 120)⟩,⟨Z897,Z2649,(R Z4195 u91 91),(R (R Z5779 u106 106) u120 120)⟩,⟨Z1129,(R u57 (R Z2929 u41 41) 57),(R Z4737 u78 78),(R Z7135 u30 30)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7847 u64 64) u111 111),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1564,Z3531,(R Z4945 u112 112)⟩,⟨(R u68 Z574 68),(R (R Z2024 u101 101) u111 111),Z3876,(R Z5402 u112 112)⟩,⟨(R u4 Z980 4),(R u53 Z2722 53),(R Z4286 u112 112),(R (R (R Z5848 u112 112) u120 120) u126 126)⟩,⟨(R u32 Z1184 32),(R u124 Z3098 124),(R (R Z4769 u78 78) u91 91),(R Z7280 u111 111)⟩⟩,⟨⟨(R Z275 u78 78),(R u1 Z1663 1),Z3593,(R Z5058 u91 91)⟩,⟨(R u16 Z708 16),(R Z2212 u41 41),(R Z3994 u78 78),(R (R (R Z5504 u91 91) u120 120) u126 126)⟩,⟨(R u53 Z1032 53),(R u53 Z2760 53),(R Z4394 u112 112),(R Z6873 u64 64)⟩,⟨(R Z1310 u30 30),(R Z3232 u64 64),(R (R Z4795 u78 78) u120 120),Z7576⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7670 u111 111),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u124 Z1435 124),Z3359,(R (R Z4857 u78 78) u126 126)⟩,⟨(R u68 Z361 68),(R u4 Z1838 4),Z3762,(R (R Z5218 u91 91) u120 120)⟩,⟨(R u32 (R u16 Z777 16) 32),Z2581,(R Z4130 u91 91),(R (R Z5734 u112 112) u120 120)⟩,⟨Z1105,Z2878,Z4690,(R (R Z7000 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7758 u30 30) u64 64),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R (R Z1552 u78 78) u96 96) u126 126),Z3445,(R (R Z4888 u78 78) u112 112)⟩,⟨Z493,(R u102 (R Z1973 u101 101) 102),Z3833,(R (R Z5308 u120 120) u126 126)⟩,⟨Z908,(R (R Z2665 u113 113) u123 123),(R Z4218 u107 107),(R (R (R Z5800 u107 107) u112 112) u126 126)⟩,⟨Z1154,(R u57 Z2954 57),(R (R Z4744 u78 78) u112 112),(R Z7176 u77 77)⟩⟩,⟨⟨(R u1 Z186 1),Z1568,Z3539,(R Z5005 u112 112)⟩,⟨(R u68 Z587 68),Z2030,Z3880,(R (R Z5427 u91 91) u120 120)⟩,⟨(R u68 Z999 68),(R u53 Z2732 53),(R Z4306 u126 126),(R (R Z5864 u120 120) u126 126)⟩,⟨(R u32 Z1197 32),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z4777 u78 78) u112 112),(R (R Z7352 u64 64) u77 77)⟩⟩,⟨⟨Z303,Z1765,Z3614,(R Z5071 u126 126)⟩,⟨(R u16 Z712 16),Z2406,(R (R Z4015 u78 78) u107 107),(R Z5550 u106 106)⟩,⟨(R u117 Z1056 117),(R u117 (R u102 Z2789 102) 117),Z4530,(R Z6901 u77 77)⟩,⟨Z1326,Z3237,(R (R (R Z4804 u78 78) u91 91) u107 107),(R Z7624 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7681 u64 64),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1469 u30 30),Z3382,(R (R Z4863 u78 78) u106 106)⟩,⟨(R u68 Z373 68),(R u68 Z1854 68),Z3786,(R (R Z5270 u106 106) u112 112)⟩,⟨(R u65 Z840 65),(R (R Z2608 u113 113) u122 122),(R Z4162 u112 112),(R (R (R Z5754 u106 106) u107 107) u112 112)⟩,⟨Z1118,(R Z2884 u64 64),(R (R Z4714 u120 120) u126 126),(R Z7030 u64 64)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z7790 u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1556 32),Z3471,(R (R (R Z4899 u78 78) u120 120) u126 126)⟩,⟨(R (R Z540 u73 73) u91 91),Z1981,Z3841,(R Z5333 u112 112)⟩,⟨Z938,Z2678,Z4235,(R (R (R Z5812 u107 107) u120 120) u126 126)⟩,⟨Z1164,(R u57 Z3011 57),(R Z4750 u78 78),(R Z7186 u77 77)⟩⟩,⟨⟨(R u65 Z213 65),Z1594,Z3570,(R (R Z5025 u107 107) u120 120)⟩,⟨(R Z621 u45 45),(R u102 Z2060 102),Z3884,(R (R (R Z5469 u91 91) u106 106) u120 120)⟩,⟨(R u68 Z1008 68),(R u117 Z2741 117),(R (R Z4330 u91 91) u106 106),Z6736⟩,⟨(R (R Z1232 u96 96) u120 120),(R u57 (R u53 Z3123 53) 57),(R Z4783 u78 78),(R (R Z7395 u77 77) u111 111)⟩⟩,⟨⟨Z323,Z1788,Z3641,(R (R Z5153 u106 106) u120 120)⟩,⟨Z748,Z2410,(R Z4046 u78 78),(R Z5567 u112 112)⟩,⟨(R u117 Z1064 117),(R u53 Z2810 53),(R Z4566 u106 106),(R Z6916 u64 64)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z3261 u111 111) u125 125),(R (R Z4812 u78 78) u91 91),(R Z7642 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7695 u30 30),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R (R Z1496 u77 77) u89 89) u125 125),Z3415,(R (R (R Z4869 u78 78) u107 107) u112 112)⟩,⟨(R u1 Z398 1),(R u68 Z1863 68),Z3799,(R (R Z5278 u107 107) u112 112)⟩,⟨Z882,Z2613,Z4186,(R (R (R Z5770 u106 106) u112 112) u120 120)⟩,⟨Z1123,(R u57 Z2918 57),(R Z4733 u78 78),(R (R Z7058 u30 30) u77 77)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7834 u111 111),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u32 Z1560 32),Z3501,(R Z4914 u112 112)⟩,⟨(R u16 (R u4 Z557 4) 16),Z1995,Z3868,(R (R Z5378 u106 106) u120 120)⟩,⟨(R Z967 u91 91),(R u124 Z2700 124),(R Z4254 u91 91),(R Z5842 u112 112)⟩,⟨Z1178,(R u57 Z3015 57),(R Z4762 u78 78),(R Z7237 u64 64)⟩⟩,⟨⟨(R Z250 u38 38),(R u32 (R u16 Z1612 16) 32),Z3577,(R (R Z5040 u112 112) u126 126)⟩,⟨(R u16 Z663 16),Z2194,(R Z3976 u78 78),(R (R (R Z5490 u91 91) u112 112) u120 120)⟩,⟨(R u68 Z1015 68),(R u53 Z2754 53),(R Z4350 u91 91),(R Z6828 u64 64)⟩,⟨(R u57 Z1242 57),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4789 u78 78) u106 106),(R Z7529 u30 30)⟩⟩,⟨⟨Z330,(R Z1816 u107 107),Z3651,(R Z5177 u112 112)⟩,⟨(R (R (R Z755 u77 77) u80 80) u111 111),Z2420,Z4058,(R Z5573 u120 120)⟩,⟨Z1070,(R u53 Z2820 53),(R (R Z4606 u107 107) u120 120),(R Z6930 u77 77)⟩,⟨Z1364,Z3337,(R (R Z4819 u78 78) u112 112),(R Z7647 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R Z7659 u64 64),(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,(R u32 Z1400 32),Z3353,(R (R Z4849 u78 78) u106 106)⟩,⟨(R u16 (R u4 Z345 4) 16),(R u4 Z1831 4),Z3729,(R (R Z5215 u91 91) u112 112)⟩,⟨(R u32 (R u16 Z766 16) 32),(R u57 (R u53 Z2512 53) 57),Z4118,(R (R Z5721 u107 107) u120 120)⟩,⟨(R Z1100 u30 30),(R u117 Z2846 117),(R Z4670 u112 112),(R Z6981 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7731 u64 64) u111 111),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R Z1548 u96 96) u126 126),Z3427,(R (R Z4875 u78 78) u107 107)⟩,⟨(R (R (R Z488 u73 73) u78 78) u106 106),(R u110 (R u102 Z1965 102) 110),Z3828,(R (R Z5296 u112 112) u126 126)⟩,⟨Z899,(R (R Z2660 u113 113) u123 123),Z4198,(R (R (R Z5784 u106 106) u120 120) u126 126)⟩,⟨Z1146,(R u57 Z2951 57),(R Z4740 u78 78),(R (R Z7136 u30 30) u64 64)⟩⟩,⟨⟨⟨Z175,(R (R Z7852 u64 64) u111 111),Z175,Z175⟩,Z1565,Z3534,(R (R Z4959 u91 91) u112 112)⟩,⟨(R u68 Z580 68),(R Z2026 u101 101),Z3877,(R Z5414 u120 120)⟩,⟨(R u4 Z984 4),(R u53 Z2725 53),Z4290,(R (R Z5849 u112 112) u120 120)⟩,⟨Z1186,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z4770 u78 78),(R Z7290 u111 111)⟩⟩,⟨⟨Z281,(R Z1734 u38 38),Z3594,(R Z5063 u106 106)⟩,⟨(R u16 Z709 16),Z2243,(R Z4005 u78 78),(R Z5535 u112 112)⟩,⟨(R u53 Z1038 53),(R u53 Z2762 53),(R Z4406 u120 120),(R Z6877 u64 64)⟩,⟨(R Z1311 u30 30),(R Z3233 u64 64),(R (R Z4797 u78 78) u126 126),(R Z7577 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7672 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u124 Z1436 124),Z3372,(R Z4858 u78 78)⟩,⟨(R u68 Z366 68),(R u68 Z1848 68),Z3778,(R Z5228 u112 112)⟩,⟨(R u32 (R u16 Z778 16) 32),Z2582,Z4134,(R (R Z5736 u112 112) u126 126)⟩,⟨Z1107,(R Z2880 u64 64),Z4692,(R Z7015 u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7762 u30 30) u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1553,Z3446,(R (R Z4892 u78 78) u126 126)⟩,⟨Z512,Z1977,Z3835,(R Z5309 u120 120)⟩,⟨Z911,Z2666,(R Z4226 u112 112),(R (R Z5801 u107 107) u112 112)⟩,⟨Z1157,(R u57 Z2955 57),(R Z4746 u78 78),(R Z7179 u77 77)⟩⟩,⟨⟨(R u1 Z192 1),Z1571,Z3540,(R Z5008 u120 120)⟩,⟨(R u68 Z592 68),Z2035,Z3881,(R (R Z5429 u91 91) u126 126)⟩,⟨(R u68 Z1002 68),(R u53 Z2735 53),Z4310,(R (R Z5871 u120 120) u126 126)⟩,⟨(R u32 Z1200 32),(R u124 (R Z3103 u123 123) 124),(R Z4779 u78 78),(R (R (R Z7361 u30 30) u64 64) u77 77)⟩⟩,⟨⟨Z315,Z1773,Z3619,Z5072⟩,⟨(R u16 Z713 16),Z2407,(R (R Z4022 u78 78) u112 112),(R (R Z5552 u107 107) u112 112)⟩,⟨(R u117 Z1058 117),(R u53 Z2807 53),(R (R Z4554 u106 106) u107 107),(R Z6907 u30 30)⟩,⟨(R Z1335 u89 89),Z3246,(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z7633 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7686 u64 64) u111 111),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1470 u30 30),Z3384,(R (R (R Z4864 u78 78) u106 106) u120 120)⟩,⟨(R u68 Z379 68),(R u68 Z1857 68),Z3787,(R Z5271 u106 106)⟩,⟨(R u65 Z843 65),(R Z2609 u113 113),Z4166,(R (R (R Z5757 u106 106) u107 107) u120 120)⟩,⟨Z1119,(R Z2885 u64 64),(R (R Z4715 u120 120) u126 126),(R (R Z7035 u64 64) u111 111)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7795 u64 64) u111 111),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u32 Z1557 32),Z3472,(R (R Z4900 u78 78) u120 120)⟩,⟨(R (R (R Z543 u73 73) u91 91) u107 107),Z1982,Z3854,(R Z5336 u120 120)⟩,⟨Z940,(R Z2690 u60 60),(R Z4238 u120 120),(R (R Z5813 u107 107) u120 120)⟩,⟨Z1165,(R u57 Z3012 57),(R Z4751 u78 78),(R (R Z7187 u64 64) u77 77)⟩⟩,⟨⟨(R (R Z225 u77 77) u101 101),Z1595,Z3572,(R Z5036 u112 112)⟩,⟨(R u16 Z653 16),(R (R Z2081 u112 112) u120 120),(R Z3973 u78 78),(R (R Z5472 u91 91) u106 106)⟩,⟨(R u68 Z1010 68),(R u117 Z2745 117),(R (R Z4341 u91 91) u112 112),(R Z6738 u30 30)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z3179 u46 46) u64 64),(R (R Z4784 u78 78) u91 91),(R (R Z7397 u64 64) u77 77)⟩⟩,⟨⟨Z327,Z1797,Z3642,(R Z5172 u112 112)⟩,⟨(R (R Z752 u77 77) u80 80),Z2411,(R Z4047 u78 78),(R (R Z5568 u112 112) u120 120)⟩,⟨(R u117 Z1065 117),(R u53 Z2817 53),(R (R Z4574 u106 106) u120 120),(R Z6920 u77 77)⟩,⟨Z1358,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4815 u78 78),(R Z7643 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R (R Z1498 u77 77) u89 89) u125 125),Z3417,(R (R Z4870 u78 78) u107 107)⟩,⟨Z440,(R u68 Z1864 68),Z3806,(R Z5280 u107 107)⟩,⟨Z885,Z2634,Z4190,(R (R (R Z5772 u106 106) u112 112) u126 126)⟩,⟨Z1125,(R u57 Z2920 57),(R Z4734 u78 78),(R Z7108 u30 30)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7836 u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1561 32),Z3505,Z4926⟩,⟨(R u4 Z561 4),Z1998,Z3873,(R (R Z5383 u107 107) u112 112)⟩,⟨(R Z968 u91 91),(R u124 Z2707 124),Z4258,(R (R Z5843 u112 112) u120 120)⟩,⟨Z1179,(R u124 Z3095 124),(R Z4763 u78 78),(R Z7248 u30 30)⟩⟩,⟨⟨(R Z254 u38 38),(R u32 (R u16 Z1614 16) 32),Z3585,(R Z5041 u112 112)⟩,⟨Z705,Z2196,(R Z3978 u78 78),(R (R (R Z5492 u91 91) u112 112) u126 126)⟩,⟨(R u68 Z1016 68),(R u53 Z2755 53),(R (R Z4354 u91 91) u120 120),(R Z6838 u64 64)⟩,⟨(R u57 Z1248 57),(R (R Z3183 u30 30) u46 46),(R (R Z4790 u78 78) u107 107),(R (R Z7530 u30 30) u64 64)⟩⟩,⟨⟨Z332,Z1818,Z3684,(R Z5189 u120 120)⟩,⟨(R (R Z757 u77 77) u111 111),(R u16 Z2461 16),(R Z4062 u91 91),(R (R Z5582 u120 120) u126 126)⟩,⟨Z1076,(R u53 Z2821 53),(R Z4618 u107 107),(R (R Z6931 u64 64) u77 77)⟩,⟨Z1367,Z3339,(R Z4821 u78 78),(R (R Z7649 u30 30) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13956 ok13956)
