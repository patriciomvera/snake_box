import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26710 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 98962489638964) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015844192430) (lf 1022418281489170468) (lf 105015844192430) (lf 105015844192430)) (node (lf 16712016073) (lf 8560289137286418513952) (lf 16712016073) (lf 16712016073))) (node (node (lf 1138699) (lf 11678031918) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 17046683726) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698520779) (lf 6936615359831718608908) (lf 14698520779) (lf 14698520779)) (node (lf 1941681) (lf 8191327255104513048646) (lf 1941681) (lf 1941681))) (node (node (lf 12013707411) (lf 112159246368844) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 1026940568519524430) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881991) (lf 7969822180245194080270) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959)) (node (node (lf 12684894349) (lf 125355869110316) (lf 12684894349) (lf 12684894349)) (node (lf 101717107974297) (lf 1022408384407977998) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909938767) (lf 7674566193072293806102) (lf 52232909938767) (lf 52232909938767)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 12214599734) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 1044959919260631078) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056429) (lf 6789194543922755797030) (lf 2056429) (lf 2056429))) (node (node (lf 9887797105876965343236) (lf 1144013269854748677) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 14630518874) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027697860) (lf 8191327223218675843084) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023669)) (node (node (lf 5838921751) (lf 126452897726542) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447589) (lf 1117012562409111636) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 8191327224318187470862) (lf 66526963769431) (lf 66526963769431)) (lf 16712114393)) (node (node (lf 6375612431) (lf 1135001672419541036) (lf 6375612431) (lf 6375612431)) (node (lf 94905178124558541550600218) (lf 1022420479438716948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690018385) (lf 7674701301061115166742) (lf 53332690018385) (lf 53332690018385)) (lf 3260709))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 1044959920468590648) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 7969849224932702535736) (lf 8389500973) (lf 8389500973))) (node (node (lf 783705509597364358) (lf 12483354682) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 138553901154406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396576851988690042896) (lf 7231799294908138962958) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007157)) (node (node (lf 5972893717) (lf 119855827910746) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 1144031961552781398) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 6493992585651732906004) (lf 6376087579) (lf 6376087579)) (lf 14020088513050675347516)) (node (node (lf 10805772432) (lf 1135002771931119662) (lf 10805772432) (lf 10805772432)) (node (lf 33539064504365) (lf 1022424877619511318) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 8191183115727181119514) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260721))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 13690896460) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 1022439174357893188) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 8191291220809935880252) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 1106016) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 8486484170782192386124) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369429) (lf 7231844330904412749838) (lf 48933972369429) (lf 48933972369429)) (lf 16443547829)) (node (node (lf 12550627475) (lf 7527082324569524437036) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 1022407284762116108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389353549) (lf 8191210134026410508308) (lf 8389353549) (lf 8389353549)) (lf 2089209)) (node (node (lf 125905692565667) (lf 117659824472116) (lf 125905692565667) (lf 125905692565667)) (node (lf 1135011022429913260) (lf 1022407286104293408) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394278) (lf 7674674284960909033504) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244349)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 9150548929844295155764) (lf 127005875364007) (lf 127005875364007)) (node (lf 139650796011694) (lf 1022425978070679588) (lf 139650796011694) (lf 139650796011694)) (node (lf 893027) (lf 8191147092427720228900) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 819754097153851444) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 15301640276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981896882577490058) (lf 6493974566855176880140) (lf 981896882577490058) (lf 981896882577490058)) (lf 15638077617)) (node (node (lf 14161207443) (lf 1026932871938015239) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 138546787385422) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 7969840194643703595022) (lf 122609976631447) (lf 122609976631447)) (lf 16577650871)) (node (node (lf 103364831690900) (lf 139649520484396) (lf 103364831690900) (lf 103364831690900)) (node (lf 136901614280873) (lf 1022425976594284558) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364418639) (lf 6936714444521079078934) (lf 69825364418639) (lf 69825364418639)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 138550679928886) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 1022431476434206768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056431) (lf 7010609516003201613862) (lf 2056431) (lf 2056431))) (node (node (lf 9731940491) (lf 837769595309211702) (lf 9731940491) (lf 9731940491)) (node (lf 97318524477583) (lf 138553095848026) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062962225558880396) (lf 6124985643284297842702) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007219)) (node (node (lf 819738705199775878) (lf 117656804573268) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702591025301) (lf 136347495694420) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769369) (lf 6936651393026784149524) (lf 66526963769369) (lf 66526963769369)) (lf 16711884985)) (node (node (lf 6375563287) (lf 1135001672419639340) (lf 6375563287) (lf 6375563287)) (node (lf 105016045559979) (lf 1022431474555158548) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288929) (lf 8191237156723686408214) (lf 6510288929) (lf 6510288929)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 119859250413626) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 1022431477239513148) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941709) (lf 8191291218610912624696) (lf 1941709) (lf 1941709))) (node (node (lf 1187857) (lf 13691297868) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 8559964868217642598414) (lf 114912656949392) (lf 114912656949392)) (lf 8121131061)) (node (node (lf 10268893333) (lf 126452897726560) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 1135026961187078234) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 7010510426915794632724) (lf 122610245001371) (lf 122610245001371)) (lf 14093884496544902529086)) (node (node (lf 12013838499) (lf 9298194936729743179822) (lf 12013838499) (lf 12013838499)) (node (lf 1423205656064114732) (lf 1130525562327777302) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 128108474179749) (lf 7969849208440028119066) (lf 128108474179749) (lf 128108474179749)) (lf 3473717))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 125358016593996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 1022439174492110918) (lf 15638012103) (lf 15638012103)) (node (lf 1958063) (lf 8191237178713918963774) (lf 1958063) (lf 1958063))) (node (node (lf 11879456909) (lf 15436128358) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 1135019264605683788) (lf 3557187603) (lf 3557187603)) (node (lf 5973385237) (lf 8560009904213916385294) (lf 5973385237) (lf 5973385237)) (lf 8121147479)) (node (node (lf 14698373275) (lf 8412526040109193527340) (lf 14698373275) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 1022420478901846028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389304397) (lf 5903651740395191353366) (lf 8389304397) (lf 8389304397)) (lf 3547567)) (node (node (lf 125906229502117) (lf 126455917625396) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705591) (lf 1022420480244023328) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 7674692299359418548256) (lf 66527500755045) (lf 66527500755045)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3539291) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 9372062981116543303732) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161584323) (lf 1022413883576811558) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 8191183121224739258404) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 12080021511) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 17046683732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 8191093036038052151308) (lf 44535388872717) (lf 44535388872717)) (lf 958563)) (node (node (lf 1220629) (lf 1135019265344110668) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1135043453861691470) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 8191210130727875624974) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872496543863466164312)) (node (node (lf 2214813719) (lf 1026915279751987244) (lf 2214813719) (lf 2214813719)) (node (lf 1116994424628740248) (lf 1044959917650018318) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 140202699612375) (lf 6936768487716607623190) (lf 140202699612375) (lf 140202699612375)) (lf 3162391))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 1035927976699134006) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649892996) (lf 855785090914435128) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859755) (lf 8560118009296671146032) (lf 1859755) (lf 1859755))) (node (node (lf 11611021453) (lf 100064484245558) (lf 11611021453) (lf 11611021453)) (node (lf 96218744414351) (lf 16643981408) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784527) (lf 8191020979543525720078) (lf 52232238784527) (lf 52232238784527)) (lf 2023603)) (node (node (lf 963870385950048390) (lf 125353251864660) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759972) (lf 1135032458745249876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 5903651739295679725588) (lf 136903762043081) (lf 136903762043081)) (lf 1040507)) (node (node (lf 4228046863) (lf 117659421818926) (lf 4228046863) (lf 4228046863)) (node (lf 105015911211163) (lf 1022401787874983958) (lf 105015911211163) (lf 105015911211163)) (node (lf 827491) (lf 8560289131788860375062) (lf 827491) (lf 827491)) (lf 3457325))) (node (node (node (lf 335879) (lf 3375485) (lf 335879) (lf 335879)) (node (lf 11745452195) (lf 136351925076026) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 1022424880303865918) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 7674701321951836094524) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 1089620) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 1026932871938080844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 7231817309306648477710) (lf 6107619411) (lf 6107619411)) (lf 7852564565)) (node (node (lf 10805780629) (lf 139647037456480) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091735) (lf 9298276025712291807322) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331803290) (lf 7969822183543728963604) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17114783967)) (node (node (lf 8338730055520019054755) (lf 9297978767246163886132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021045) (lf 1022413882771505178) (lf 139100906021045) (lf 139100906021045)) (node (lf 8707908163813707907236) (lf 6936714450018637217824) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227961))) (node (node (node (lf 1646725) (lf 11543814188) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 139651667968076) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 1130525566220091472) (lf 14564335817) (lf 14564335817)) (node (lf 1958121) (lf 8191291221909447508030) (lf 1958121) (lf 1958121))) (node (node (lf 14027202705) (lf 16912449541) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 119852807913550) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 6936723447322287325198) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 10805797013) (lf 102266124582956) (lf 10805797013) (lf 10805797013)) (node (lf 66524279136309) (lf 1022431474018287628) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 7969687076654419230742) (lf 69825498701915) (lf 69825498701915)) (lf 3227913)) (node (node (lf 8412526040113556504708) (lf 918833285667848244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 1022431475360464928) (lf 4228309039) (lf 4228309039)) (node (lf 66527500738633) (lf 7969849211738563002400) (lf 66527500738633) (lf 66527500738633)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 12214452278) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 1022424878693253158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 7969840206738331500580) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 126458199326806) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 8191201122429109239820) (lf 114912724082829) (lf 114912724082829)) (lf 974899)) (node (node (lf 12147925139) (lf 119855827861582) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447603) (lf 1135024762163740756) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 8191237152325639897102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496542763149099064)) (node (node (lf 2214780943) (lf 94564443127852) (lf 2214780943) (lf 2214780943)) (node (lf 1531963) (lf 1022407285298987028) (lf 1531963) (lf 1531963)) (node (lf 17047478486) (lf 7010609507207108591638) (lf 17047478486) (lf 17047478486)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 9298122883533751631926) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 1022425979412856888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 7969930285327948841008) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 1026920779524898870) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 136354743648356) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 6124994650483552600078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1859795)) (node (node (lf 3825410071) (lf 139647037456468) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 1144052852273938516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354006220952) (lf 6936696429023057936404) (lf 136354006220952) (lf 136354006220952)) (lf 2089211)) (node (node (lf 10551960982613844508686) (lf 138550143057966) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 9224227824150619963546) (lf 1022413882503069718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 7231844337501482516506) (lf 1859779) (lf 1859779)) (lf 3522863))) (node (node (node (lf 598033) (lf 3473789) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 1026922976333381690) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1044959920871243838) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 7969876248729490063420) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 14630469639) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 1144026463994544204) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 6493974567954688507918) (lf 14698569923) (lf 14698569923)) (lf 16712114405)) (node (node (lf 14563942553) (lf 1144040758250029158) (lf 14563942553) (lf 14563942553)) (node (lf 105015642841239) (lf 1022398488668962828) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510305357) (lf 7969840197942238478356) (lf 6510305357) (lf 6510305357)) (lf 17114587327)) (node (node (lf 88255274378863047984037892) (lf 9371783757939645825076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 1022425977399590938) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798918) (lf 7010555469509138186272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803))) (node (node (node (lf 1384601) (lf 94567060373548) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 786510) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1044959922616074328) (lf 1663051) (lf 1663051)) (node (lf 1941737) (lf 8191246189211708604484) (lf 1941737) (lf 1941737))) (node (node (lf 3422724115) (lf 17046683653) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 117654187327566) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 7010555459613533536270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130791)) (node (node (lf 12684845205) (lf 11543412780) (lf 12684845205) (lf 12684845205)) (node (lf 94300641405253634983526424) (lf 1022399588314824718) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338135) (lf 6493974572352735019030) (lf 6510338135) (lf 6510338135)) (lf 3195149)) (node (node (lf 88858040197222780681601030) (lf 1035926877187457076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 1130525562998865952) (lf 105015911309487) (lf 105015911309487)) (node (lf 16712016103) (lf 8191246169420499304480) (lf 16712016103) (lf 16712016103)) (lf 3211601))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 100617059360931) (lf 1026919677798547508) (lf 100617059360931) (lf 100617059360931)) (node (lf 1144019321196298414) (lf 1022420480512458788) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16712016041) (lf 8560036937906308562980) (lf 16712016041) (lf 16712016041))) (node (node (lf 1006739467) (lf 95666571952174) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 14362001492) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 7969633027961332547596) (lf 13758980235) (lf 13758980235)) (node (lf 15906513073) (lf 8560262136579375169606) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161191059) (lf 112159246417996) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1135026961187029070) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 8191183109130111352846) (lf 122610110881943) (lf 122610110881943)) (lf 17114783927)) (node (node (lf 12684796045) (lf 126455380754476) (lf 12684796045) (lf 12684796045)) (node (lf 136901614297269) (lf 1022413881966198798) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451415) (lf 7969714098252183502870) (lf 69825364451415) (lf 69825364451415)) (lf 3211535))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 125356540198966) (lf 7046766629) (lf 7046766629)) (node (lf 112713432342723) (lf 1022420481317765168) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941707) (lf 6936768496512700645414) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 1144013270325116980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 125358956118106) (lf 105015240155307) (lf 105015240155307)) (node (lf 936861435992506508) (lf 5534689832924518449166) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056437)) (node (node (lf 84023517546404981246148614) (lf 138547525812302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 1135026961187029076) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 8560289127390813863950) (lf 66526963769429) (lf 66526963769429)) (lf 16712114361)) (node (node (lf 6375858209) (lf 9150548925446248644652) (lf 6375858209) (lf 6375858209)) (node (lf 94905178115550791936065562) (lf 1022421578950361108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690018337) (lf 7969849206241004863510) (lf 53332690018337) (lf 53332690018337)) (lf 3309861))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 12482887738) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 1022421581634715708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 8191210153817619808312) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174434898054) (lf 102263641718842) (lf 79174434898054) (lf 79174434898054)) (node (lf 8781505959783715651726) (lf 139653412798566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 7674521152677973508110) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8389599349)) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 9298185951520720978006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 7674584206371291693076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1139548161054703804)) (node (node (lf 2617548835) (lf 1135002771931168814) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 1022425977131155478) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 7010609509406131847194) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 117661435084876) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 1044959921273897028) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 8191327249606954909756) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 15301910628) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 9150566957436944203852) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 7674566188674247294990) (lf 5704933397) (lf 5704933397)) (lf 1135043461982748852)) (node (node (lf 14698111123) (lf 810742496161595436) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 1022408384273760268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256205) (lf 8191246162823429537812) (lf 6510256205) (lf 6510256205)) (lf 2072825)) (node (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 1022408385615937568) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 7969822190140798730272) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277117)))) (node (node (node (node (lf 286731) (lf 3211609) (lf 286731) (lf 286731)) (node (lf 6715398561535624495238) (lf 981883681256456244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294659) (lf 1022431475628900388) (lf 4765294659) (lf 4765294659)) (node (lf 1007725) (lf 8560081973902582349860) (lf 1007725) (lf 1007725))) (node (node (lf 10403029131) (lf 819754097288069172) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 15435874388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 7969714092754625363980) (lf 1679437) (lf 1679437)) (lf 1712305)) (node (node (lf 12013756563) (lf 1035940073541779532) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 139646433230926) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 8191201123528620867598) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 103364831690892) (lf 918828887621337132) (lf 103364831690892) (lf 103364831690892)) (node (lf 136901614280857) (lf 1022431474152505358) (lf 136901614280857) (lf 136901614280857)) (node (lf 6376054863) (lf 8191093041535610290198) (lf 6376054863) (lf 6376054863)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 139650191573046) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 1022435874480783408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958091) (lf 8191201136722760400934) (lf 1958091) (lf 1958091))) (node (node (lf 95117487743115) (lf 12214902838) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155279) (lf 139652607492186) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027648652) (lf 6493920524759159963662) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056439)) (node (node (lf 963853893275631750) (lf 119855827861588) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996881045) (lf 138546787385428) (lf 103915996881045) (lf 103915996881045)) (node (lf 103971162662587912732344344) (lf 7010438369321756573716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136904835801273)) (node (node (lf 4228079631) (lf 100067235512366) (lf 4228079631) (lf 4228079631)) (node (lf 105016045559963) (lf 1022435872601735188) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510223393) (lf 8191246163922941165590) (lf 6510223393) (lf 6510223393)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 12483035194) (lf 11611234467) (lf 11611234467)) (node (lf 1035945575395639430) (lf 972880880249536572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941677) (lf 8191327247407931654200) (lf 1941677) (lf 1941677))) (node (node (lf 1140973581) (lf 13691314252) (lf 1140973581) (lf 1140973581)) (node (lf 26941189365777) (lf 963882476215369804) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 5903651735997144842254) (lf 1728595) (lf 1728595)) (lf 8389566565)) (node (node (lf 10805780631) (lf 138547525812320) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 1144034160576036954) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 7010555462912068419604) (lf 120410684874907) (lf 120410684874907)) (lf 14093884496544902398014)) (node (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (node (lf 1423205656064065580) (lf 1044959918186889238) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 130307497435301) (lf 8191210137324945391642) (lf 130307497435301) (lf 130307497435301)) (lf 3408183))) (node (node (node (lf 1187973) (lf 810742499852582956) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 126457528238156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 1044959921408114758) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 7969885257028256448574) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 1144026463994642508) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 6936714440123032567822) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447)) (node (node (lf 120409073868947) (lf 8486313016404165951532) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 1022421578413490188) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 6936669408524805292054) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 1022421579755667488) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498697) (lf 7969840204539308245024) (lf 57731273498697) (lf 57731273498697)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9372080995515052818484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 1022418281623388198) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 8560118002699601379364) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 12080701492) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 119861129461846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448781) (lf 6936768482219049484300) (lf 5436448781) (lf 5436448781)) (lf 958515)) (node (node (lf 10182836929063844724740) (lf 1144026464464650316) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 981902372551442516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 8560145012202737745934) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164280)) (node (node (lf 2214813711) (lf 1035922479140945964) (lf 2214813711) (lf 2214813711)) (node (lf 9150418326558640242840) (lf 1022399588717477908) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967062742) (lf 7010555464011580047382) (lf 14967062742) (lf 14967062742)) (lf 3211543))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 1116992771199762486) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 1022421581366280248) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 7010609521500759752752) (lf 2056395) (lf 2056395))) (node (node (lf 13758734477) (lf 100064618463286) (lf 13758734477) (lf 13758734477)) (node (lf 105015105904783) (lf 16912449632) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104501263) (lf 5682272792713718054926) (lf 52232104501263) (lf 52232104501263)) (lf 2056419)) (node (node (lf 1253401) (lf 125351037140999) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 1144040757645852756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043033) (lf 8191048004439824875540) (lf 136903762043033) (lf 136903762043033)) (lf 1007707)) (node (node (lf 6375530511) (lf 119858445107246) (lf 6375530511) (lf 6375530511)) (node (lf 102816351084699) (lf 1022405086409916438) (lf 102816351084699) (lf 102816351084699)) (node (lf 843875) (lf 6789122479731647971354) (lf 843875) (lf 843875)) (lf 3522861))) (node (node (node (lf 598023) (lf 3391869) (lf 598023) (lf 598023)) (node (lf 12550791339) (lf 138550948364346) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 1022431477373730878) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 7969849227131725791292) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 1106004) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842846736) (lf 1035940071327039564) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698602707) (lf 7969687072256372719630) (lf 14698602707) (lf 14698602707)) (lf 7852564533)) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 135802505339063) (lf 9298194966416557129828) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020317460381850) (lf 7010609506107596963860) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17114783935)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 1022418280818081818) (lf 12685107373) (lf 12685107373)) (node (lf 9003056068993060733092) (lf 7969732118148251156512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277113))) (node (node (node (lf 1253521) (lf 11543830572) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 688206) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 1044959922079203408) (lf 15638077641) (lf 15638077641)) (node (lf 1958097) (lf 8191327250706466537534) (lf 1958097) (lf 1958097))) (node (node (lf 1204243) (lf 16912523388) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 126450682986574) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 7010510423617259749390) (lf 48934106587159) (lf 48934106587159)) (lf 7986798679)) (node (node (lf 10805797005) (lf 837764094328520748) (lf 10805797005) (lf 10805797005)) (node (lf 66524279119897) (lf 1022435872064864268) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510338139) (lf 8191048005539336503318) (lf 6510338139) (lf 6510338139)) (lf 3260681)) (node (node (lf 8412526040113757855876) (lf 8043699249423435006004) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216672815) (lf 1130517866417356832) (lf 69823216672815) (lf 69823216672815)) (node (lf 13282196222757367775272) (lf 8191210140623480274976) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 12214501430) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 1022425978204897318) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 8191201135623248773156) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 1026919680147488820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 136353804124246) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 7969849200743446724620) (lf 114912724033677) (lf 114912724033677)) (lf 811059)) (node (node (lf 12147957909) (lf 9060483150) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 119853210615892) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 8191246159524894654478) (lf 1777753) (lf 1777753)) (lf 16712130777)) (node (node (lf 4228128791) (lf 1026915279752036396) (lf 4228128791) (lf 4228128791)) (node (lf 34638710399003) (lf 1022408384810631188) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338137) (lf 7674692293861860409366) (lf 6510338137) (lf 6510338137)) (lf 3178789))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 8486529194683838267446) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 1022431476971077688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 8191327243009885143088) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301985295) (lf 1035927978779656246) (lf 5301985295) (lf 5301985295)) (node (lf 131404458745999) (lf 138553766936676) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 6493929531958414721038) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 5972893719) (lf 117656804655190) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 9371927891819419615318) (lf 1499191) (lf 1499191)) (node (lf 1117012018962432152) (lf 7010483405318030360596) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2056411)) (node (node (lf 6509830169) (lf 139649654702126) (lf 6509830169) (lf 6509830169)) (node (lf 9224218816401005428890) (lf 1022418280549646358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 7969714100451206758426) (lf 1859747) (lf 1859747)) (lf 3178801))) (node (node (node (lf 335897) (lf 3539325) (lf 335897) (lf 335897)) (node (lf 6862972516324592599178) (lf 102261024522298) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 1022425980218163268) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 8191237177614407335996) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 14630838362) (lf 5436088337) (lf 5436088337)) (node (lf 11879702673) (lf 9150548943038434689100) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 6789122473134578204686) (lf 14698569875) (lf 14698569875)) (lf 16712114357)) (node (node (lf 14564139161) (lf 1144052852743716988) (lf 14564139161) (lf 14564139161)) (node (lf 105015642742935) (lf 1022399588180606988) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402715) (lf 8191201126827155750932) (lf 8389402715) (lf 8389402715)) (lf 9408965512754617893054)) (node (node (lf 88255274414891845003001860) (lf 112162266251316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100905971885) (lf 1022431474957811738) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 7674638256163890004000) (lf 128108608413863) (lf 128108608413863)) (lf 3440955))) (node (node (node (lf 1646745) (lf 1026915279751708679) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 15301640270) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 1044959923018727518) (lf 5302231115) (lf 5302231115)) (node (lf 15906709713) (lf 8191291225207982391364) (lf 15906709713) (lf 15906709713))) (node (node (lf 5570207763) (lf 17046741118) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 1135024762163740750) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 7674638246268285353998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130775)) (node (node (lf 12684845197) (lf 117659287601196) (lf 12684845197) (lf 12684845197)) (node (lf 11511308765289750265880) (lf 1022401787338113038) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825498701903) (lf 6936696430122569564182) (lf 69825498701903) (lf 69825498701903)) (lf 3244301)) (node (node (lf 88859811084653856798556166) (lf 1116991671688085556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 1044959918857977888) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638257865) (lf 7969930276531855818784) (lf 15638257865) (lf 15638257865)) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 1135006070466052148) (lf 127005338427555) (lf 127005338427555)) (node (lf 139650796044470) (lf 1022421580024102948) (lf 139650796044470) (lf 139650796044470)) (node (lf 9150634525732254580904) (lf 6789194542823244169252) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812045835) (lf 95666572099630) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884133) (lf 14630469716) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504387) (lf 6051198665889813790732) (lf 14698504387) (lf 14698504387)) (node (lf 1908945) (lf 8191327260602071187536) (lf 1908945) (lf 1908945))) (node (node (lf 10403111059) (lf 963882479503720524) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579237) (lf 1144034160575987790) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 7010609502809062080526) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 846764701211852940) (lf 136350985551916) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 136901614297257) (lf 1022420479036063758) (lf 136901614297257) (lf 136901614297257)) (node (lf 6376087631) (lf 8191075027137100775446) (lf 6376087631) (lf 6376087631)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 126456051843126) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 1022424879364341808) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 8560081975002093977638) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270128132100) (lf 1144013270459334708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524510351) (lf 126458467762266) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 5682263785514463297550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267)) (node (node (lf 118209782161559) (lf 139646903238734) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 125351037239380) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 5682272796012252938260) (lf 66526426865737) (lf 66526426865737)) (lf 16712016089)) (node (node (lf 1812127759) (lf 981879283209945132) (lf 1812127759) (lf 1812127759)) (node (lf 94905178124557991190806554) (lf 1022424877485293588) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689952801) (lf 8191210135125922136086) (lf 53332689952801) (lf 53332689952801)) (lf 3162407))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 12482936890) (lf 3959791659) (lf 3959791659)) (node (lf 1035937878814244998) (lf 1022424880169648188) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941733) (lf 7969876246530466807864) (lf 1941733) (lf 1941733))) (node (node (lf 95667176464518) (lf 102263641767994) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781505959783715618958) (lf 138555109113976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 7969669057857863204878) (lf 14027432137) (lf 14027432137)) (lf 8121131109)) (node (node (lf 5972959257) (lf 1144034161180262490) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 1026940568519573594) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066955) (lf 7969732111551181389844) (lf 122610245066955) (lf 122610245066955)) (lf 2089087)) (node (node (lf 11208532131) (lf 1144009971320127534) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 1022431474689376278) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076771388835266596) (lf 7969840201240773361690) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375413))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 119860458373196) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 1022431477910601798) (lf 14027399367) (lf 14027399367)) (node (lf 1958119) (lf 8560289152679581302844) (lf 1958119) (lf 1958119))) (node (node (lf 14026940559) (lf 15301927012) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 9298140910026889052236) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 7969714093854136991758) (lf 46734814781461) (lf 46734814781461)) (lf 8523817079)) (node (node (lf 12550627467) (lf 810742496564248620) (lf 12550627467) (lf 12550627467)) (node (lf 9076626847213796245654) (lf 1022413881831981068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402709) (lf 8191291198819703324692) (lf 8389402709) (lf 8389402709)) (lf 17047716088)) (node (node (lf 99517413531813) (lf 12080382004) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148527) (lf 1022413883174158368) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 8191183119025716002848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 8486529193584326639668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 1022435873675477028) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 7674674287159932289060) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 837768495663366196) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 16643981396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 6493992581253686394892) (lf 42336231399437) (lf 42336231399437)) (lf 1071986469257216176)) (node (node (lf 14161240211) (lf 1117004866700378188) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 1135032458745249870) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 7674701296663068655630) (lf 135804653068439) (lf 135804653068439)) (lf 66528440295481)) (node (node (lf 103364428988556) (lf 9298077842039919706156) (lf 103364428988556) (lf 103364428988556)) (node (lf 833265998702641304) (lf 1022435872199081998) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523604055) (lf 6936723451720333836310) (lf 8523604055) (lf 8523604055)) (lf 3293461))) (node (node (node (lf 106501) (lf 3441003) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 8486421108292781178934) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 1044959919931719728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958059) (lf 7969849215037097885734) (lf 1958059) (lf 1958059))) (node (node (lf 11610988683) (lf 12214919222) (lf 11610988683) (lf 11610988683)) (node (lf 131404458762415) (lf 15301640288) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232238784583) (lf 7010429358823966933006) (lf 52232238784583) (lf 52232238784583)) (lf 2023651)) (node (node (lf 7896026202252887867526) (lf 8926265428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 139646433230932) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048106303450790821912) (lf 7969669061156398088212) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 9187586568371679461560)) (node (node (lf 6375563279) (lf 102266258800686) (lf 6375563279) (lf 6375563279)) (node (lf 103916399648923) (lf 1022439171136667668) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 8191291199919214952470) (lf 53332287299617) (lf 53332287299617)) (lf 3375405))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 125356808634426) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 1022435875286089788) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 7231979464182001549372) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 1089614) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 981896874993287244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 6936669404126758780942) (lf 5839167571) (lf 5839167571)) (lf 8389566549)) (node (node (lf 12416393367) (lf 139646433230853) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 8486529214475047567450) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868874) (lf 7231952420594004721684) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 14093884496544365527102)) (node (node (lf 12013854883) (lf 819754093865517108) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665325) (lf 1022405086678351898) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 8191327230915257237530) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424567))) (node (node (node (lf 1253509) (lf 810742494416699399) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 136353133035596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 1022435876628267088) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 8191246185913173721150) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 16644087928) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 9298276018015710412876) (lf 3959840803) (lf 3959840803)) (node (lf 5704818709) (lf 7969732108252646506510) (lf 5704818709) (lf 5704818709)) (lf 8523800679)) (node (node (lf 120409073868939) (lf 9371756731943835041836) (lf 120409073868939) (lf 120409073868939)) (node (lf 31339772813353) (lf 1022424876948422668) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690034775) (lf 7010456384819777716246) (lf 53332690034775) (lf 53332690034775)) (lf 3178761)) (node (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705583) (lf 1022424878290599968) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 8191201133424225517600) (lf 57731273498665) (lf 57731273498665)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 1022420480646676518) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 7010609514903689986084) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 98965106835508) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 14362083414) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 8191147079233580695564) (lf 5167947789) (lf 5167947789)) (lf 974947)) (node (node (lf 10182981044251920580612) (lf 9060384846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025196665124454420) (lf 1026938369496236116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 7305793436785970806798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466033208)) (node (node (lf 4228128795) (lf 963864884029325356) (lf 4228128795) (lf 4228128795)) (node (lf 1116994424628641944) (lf 1022401787740766228) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139652943790294) (lf 8191147084731138834454) (lf 139652943790294) (lf 139652943790294)) (lf 3408159))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 1144014369366638646) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 882806688678707256) (lf 56630687899719) (lf 56630687899719)) (node (lf 1663147) (lf 7969840213335401267248) (lf 1663147) (lf 1663147))) (node (node (lf 7527046280383705464964) (lf 981884783251111990) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 17046683744) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 5903633721598635327502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056403)) (node (node (lf 1677910037) (lf 138547525812308) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 1135043453861691476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006221000) (lf 6051252713483388846100) (lf 136354006221000) (lf 136354006221000)) (lf 1007675)) (node (node (lf 6375858199) (lf 11677728814) (lf 6375858199) (lf 6375858199)) (node (lf 9224227824150620029098) (lf 1022407285433204758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 6936696432321592819738) (lf 1876195) (lf 1876195)) (lf 3440943))) (node (node (node (lf 204817) (lf 3416479) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 139650460008506) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 972881979761164350) (lf 7047028807) (lf 7047028807)) (node (lf 16980484269) (lf 8191210156016643063868) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227708629008) (lf 1117004865827668044) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430134467) (lf 8191048001141289992206) (lf 14430134467) (lf 14430134467)) (lf 7852433461)) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 101717107859607) (lf 124807724097604) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 7231970434992514236436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114718431)) (node (node (lf 55528894341157) (lf 837768491972378676) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 1022420479841370138) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 8191093047033168429088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309881))) (node (node (node (lf 1384593) (lf 918828887084204039) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 14362001486) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 1022439175700070488) (lf 15638143177) (lf 15638143177)) (node (lf 1958065) (lf 8560262132181328658494) (lf 1958065) (lf 1958065))) (node (node (lf 1543675923) (lf 16912449543) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 138546787287118) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 7969741115451901263886) (lf 52232775721031) (lf 52232775721031)) (lf 7986798647)) (node (node (lf 12684894363) (lf 112161729380396) (lf 12684894363) (lf 12684894363)) (node (lf 11511025036863824265240) (lf 1044959917515800588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690001999) (lf 6051252714582900473878) (lf 53332690001999) (lf 53332690001999)) (lf 3293449)) (node (node (lf 1368103) (lf 981883680853704756) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 1022435873407041568) (lf 8523341879) (lf 8523341879)) (node (lf 13282196222757233557544) (lf 8560145022098342395936) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 117659958689846) (lf 7046766631) (lf 7046766631)) (node (lf 55531042054213) (lf 1022431475763118118) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 7969849213937586257956) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 138552827412566) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 8191237151226128269324) (lf 130306155323533) (lf 130306155323533)) (lf 679987)) (node (node (lf 810731505810817156) (lf 125353251864654) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 1026940568519524436) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 8560181040999756775438) (lf 53332287348821) (lf 53332287348821)) (lf 16712130745)) (node (node (lf 6375612439) (lf 1035922479140995116) (lf 6375612439) (lf 6375612439)) (node (lf 94905178124558541550665770) (lf 1022413882368851988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338129) (lf 7969840199041750106134) (lf 6510338129) (lf 6510338129)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 9150620988537844842550) (lf 15637881001) (lf 15637881001)) (node (lf 118210990497987) (lf 972878681226281016) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693645) (lf 7674692312553558081592) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723237347941498886) (lf 1144014369970962486) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 139653278580836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 6936651389728249266190) (lf 53331750412365) (lf 53331750412365)) (lf 1728691)) (node (node (lf 2214797333) (lf 1026938371845161046) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796951) (lf 1026938369496318038) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354006106264) (lf 7969714097152671875092) (lf 136354006106264) (lf 136354006106264)) (lf 2056379)) (node (node (lf 6509830161) (lf 963865983540903982) (lf 6509830161) (lf 6509830161)) (node (lf 9224227823600260169882) (lf 1022420479572934678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 8191075029336124031002) (lf 1876069) (lf 1876069)) (lf 3211569))) (node (node (node (lf 598041) (lf 3359103) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1026922976333430842) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 1022431477776384068) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 8191246184813662093372) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 786437) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 981896875395989580) (lf 11879686313) (lf 11879686313)) (node (lf 981902380672499858) (lf 6936696425724523053070) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980549861)) (node (node (lf 1269787) (lf 95669054717996) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1022401787203895308) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107603021) (lf 7231979442191768993812) (lf 6107603021) (lf 6107603021)) (lf 17114833145)) (node (node (lf 95119098552483) (lf 12080234548) (lf 95119098552483) (lf 95119098552483)) (node (lf 16980091061) (lf 1022435873004388378) (lf 16980091061) (lf 16980091061)) (node (lf 131407143297191) (lf 7969786161343779700768) (lf 131407143297191) (lf 131407143297191)) (lf 3473723))) (node (node (node (lf 1646761) (lf 1116987274648551468) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 16643981390) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107553867) (lf 5903597691702104670220) (lf 6107553867) (lf 6107553867)) (node (lf 15906709681) (lf 8191327254005001420868) (lf 15906709681) (lf 15906709681))) (node (node (lf 10134659219) (lf 17046683655) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1144031961552699470) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 7969786151448175050766) (lf 122610110882003) (lf 122610110882003)) (lf 16712130743)) (node (node (lf 10805747853) (lf 119858310889516) (lf 10805747853) (lf 10805747853)) (node (lf 11511308765289616048152) (lf 1022405085873045518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338127) (lf 7010483406417541988374) (lf 6510338127) (lf 6510338127)) (lf 3260685)) (node (node (lf 88859811120682653817520134) (lf 1135006070466002996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 1022408385884373028) (lf 140200551866543) (lf 140200551866543)) (node (lf 16712016101) (lf 8191291205416773091360) (lf 16712016101) (lf 16712016101)) (lf 3342673))))) (node (node (node (node (node (lf 548871) (lf 3473751) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 1144013269855010868) (lf 127005875298467) (lf 127005875298467)) (node (lf 139650796044462) (lf 1022424878559035428) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 7231916400593078714404) (lf 909421) (lf 909421))) (node (node (lf 1812062219) (lf 1144009971924451374) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 786516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 8191029985643268849676) (lf 14698504331) (lf 14698504331)) (node (lf 1908913) (lf 8560289168072744091736) (lf 1908913) (lf 1908913))) (node (node (lf 12013723795) (lf 112159246516300) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 125351037239374) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 7674692289463813898254) (lf 135804250415255) (lf 135804250415255)) (lf 16577781943)) (node (node (lf 87971266199692) (lf 138550008840236) (lf 87971266199692) (lf 87971266199692)) (node (lf 136901614297241) (lf 1022424877082640398) (lf 136901614297241) (lf 136901614297241)) (node (lf 8523604059) (lf 8560009908611962896406) (lf 8523604059) (lf 8523604059)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 136351656640566) (lf 7046832169) (lf 7046832169)) (node (lf 125907840344261) (lf 1022425978875985968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958115) (lf 8560118003799113007142) (lf 1958115) (lf 1958115))) (node (node (lf 9887797121270329483268) (lf 837769595174993974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 136354072559706) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062963875027697804) (lf 5903624714399380570126) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007251)) (node (node (lf 118209782145171) (lf 139647037456462) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 126450683084884) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 5903633724897170210836) (lf 66526963769417) (lf 66526963769417)) (lf 16712016057)) (node (node (lf 4228079639) (lf 9298140892434703007788) (lf 4228079639) (lf 4228079639)) (node (lf 105016045559987) (lf 1022425976996937748) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288977) (lf 8560145016600784257046) (lf 6510288977) (lf 6510288977)) (lf 3211559))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 117660227125306) (lf 3959808043) (lf 3959808043)) (node (lf 8486466154191170060422) (lf 1022425979681292348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2072813) (lf 7969930289725995352120) (lf 2072813) (lf 2072813))) (node (node (lf 95667109314694) (lf 1026922978548154426) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 139654620758136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 8191029986742780477454) (lf 14027432081) (lf 14027432081)) (lf 8121131093)) (node (node (lf 5973155865) (lf 125353386082400) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 1035947767908532314) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066907) (lf 6494001592850987663380) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902529118)) (node (node (lf 11476967587) (lf 9298122879135705120814) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 1022439171270885398) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 8191201130125690634266) (lf 134705812644005) (lf 134705812644005)) (lf 3424565))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 13690994764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 1022435875957178438) (lf 14564270279) (lf 14564270279)) (node (lf 2089199) (lf 7969876249829001691198) (lf 2089199) (lf 2089199))) (node (node (lf 10805715085) (lf 15435874309) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 9371927886321861476428) (lf 3959857203) (lf 3959857203)) (node (lf 5973385285) (lf 8191075022739054264334) (lf 5973385285) (lf 5973385285)) (lf 8121147495)) (node (node (lf 14698111115) (lf 8043591158634331406380) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651826838) (lf 1022418279878557708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402701) (lf 8191327227616722354196) (lf 8389402701) (lf 8389402701)) (lf 3416479)) (node (node (lf 125906229469349) (lf 125356405981236) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341815) (lf 1022418281220735008) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 7010609512704666730528) (lf 1908841) (lf 1908841)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 9371972909123995729972) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713411) (lf 1044959919126413348) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 7969822192339821985828) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 12080685108) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 16912449620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448837) (lf 6789140486433576091660) (lf 5436448837) (lf 5436448837)) (lf 974965)) (node (node (lf 7748434236364146507923) (lf 1117004866834595916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 1135033558256894030) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 7969849201842958352398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66527500640313)) (node (node (lf 103364831641740) (lf 981879282807193644) (lf 103364831641740) (lf 103364831641740)) (node (lf 1116994424628740264) (lf 1022439170734014478) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523604047) (lf 8191102048734865047574) (lf 8523604047) (lf 8523604047)) (lf 3326229))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 1135007169977630774) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 1022420481854636088) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859787) (lf 8560145025396877279270) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 918834388467810358) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221903) (lf 15435874400) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 7969660050658608447502) (lf 44535523106831) (lf 44535523106831)) (lf 2023635)) (node (node (lf 963870386017198214) (lf 9060483156) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 6936804533563976614036) (lf 1035953265466703956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297449857048) (lf 8191029990041315360788) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1024123)) (node (node (lf 6375858203) (lf 11677630510) (lf 6375858203) (lf 6375858203)) (node (lf 105015911276699) (lf 1044959918052671508) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 8191327228716233981974) (lf 1859683) (lf 1859683)) (lf 3440941))) (node (node (node (lf 139271) (lf 3219847) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 126456320278586) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 1044959920737026108) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 7305766440476973973564) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 1105998) (lf 3288473615) (lf 3288473615)) (node (lf 1369121227842879528) (lf 112156629172300) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107603027) (lf 7010456380421731205134) (lf 6107603027) (lf 6107603027)) (lf 8389566517)) (node (node (lf 14563877015) (lf 139646903238752) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091751) (lf 9298185953719744233562) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868826) (lf 7674674278363839266836) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 115457101795695841518534718)) (node (node (lf 12013887651) (lf 9150404814656219037748) (lf 12013887651) (lf 12013887651)) (node (lf 12685107381) (lf 1022407285701640218) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229092) (lf 6789140497428692369440) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178809))) (node (node (node (lf 1384581) (lf 810742499986800684) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 138552156323916) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 1022439175163199568) (lf 15638012101) (lf 15638012101)) (node (lf 17114718383) (lf 7969930293024530235454) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 16644104312) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 117653516222542) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 8191093037137563779086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523800663)) (node (node (lf 981886983751221386) (lf 100067101294636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 31339772813337) (lf 1022425976460066828) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690034767) (lf 7231817313704694988822) (lf 53332690034767) (lf 53332690034767)) (lf 3211529)) (node (node (lf 8412526037914533249156) (lf 139650057355316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 1022425977802244128) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755017) (lf 7674701306558673305632) (lf 66527500755017) (lf 66527500755017)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 112162400469046) (lf 2751782949) (lf 2751782949)) (node (lf 14161633475) (lf 1022421580158320678) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 7674692301558441803812) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 98965106884660) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 125358687682646) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 7010609501709550452748) (lf 114912724082885) (lf 114912724082885)) (lf 974931)) (node (node (lf 10182981059645284720644) (lf 117656804573262) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593222676) (lf 1035945568885194836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 7674728318260832927758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13872496543862660726840)) (node (node (lf 6375612443) (lf 981879282807242796) (lf 6375612443) (lf 6375612443)) (node (lf 1116994424494424216) (lf 1022405086275698708) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17047478490) (lf 8191183113528157863958) (lf 17047478490) (lf 17047478490)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 8486466144289054965814) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 1022424879901212728) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023323630321834) (lf 8191201142220318539824) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 100064618610742) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 126459138850916) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 6051207674188580175886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056371)) (node (node (lf 2214797335) (lf 139646903238740) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 1144050653250650196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374549144) (lf 6789122476433113088020) (lf 119311374549144) (lf 119311374549144)) (lf 2072827)) (node (node (lf 6375858191) (lf 136351119769646) (lf 6375858191) (lf 6375858191)) (node (lf 9224227824150620029082) (lf 1022408384944848918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 7010483408616565243930) (lf 1892579) (lf 1892579)) (lf 3457327))) (node (node (node (lf 335889) (lf 3441021) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 9298077849736501100602) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 1130525565012131902) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 8560145037491505184828) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 14630821978) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 1135019264605585484) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 6125039686479826386958) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 12416458905) (lf 1135033558995271782) (lf 12416458905) (lf 12416458905)) (node (lf 135802102669463) (lf 1022395190134030348) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510305365) (lf 7674692292762348781588) (lf 6510305365) (lf 6510305365)) (lf 17114718399)) (node (node (lf 88253503491431971867082756) (lf 837768492375031860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091067) (lf 1022424877887946778) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 6494001599448057430048) (lf 57731273252903) (lf 57731273252903)) (lf 3359035))) (node (node (node (lf 1646737) (lf 94567060324396) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 14630469710) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 1130525566756962392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040730801) (lf 7674737355146901635140) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812111379) (lf 16912539772) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 981902372551442510) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 6936768483318561112078) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 10403094669) (lf 11543363628) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289750364200) (lf 1022398488803180558) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 69825498701911) (lf 6125039690877872898070) (lf 69825498701911) (lf 69825498701911)) (lf 3326217)) (node (node (lf 56628540203047) (lf 1026919677798498356) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341871) (lf 1022439171941974048) (lf 8523341871) (lf 8523341871)) (node (lf 15638257893) (lf 8191237162221244547104) (lf 15638257893) (lf 15638257893)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 119858981978166) (lf 3288670245) (lf 3288670245)) (node (lf 55531042086981) (lf 1022435873809694758) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 8191327236412815376420) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 1116991672560844852) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 139652339056726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 8191291194421656813580) (lf 130305886822541) (lf 130305886822541)) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 126452763508814) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1035947767908483156) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 8191291195521168441358) (lf 66526426882133) (lf 66526426882133)) (lf 136905775325369)) (node (node (lf 4228128783) (lf 1116987273641623596) (lf 4228128783) (lf 4228128783)) (node (lf 94905178124558541550665754) (lf 1022418280415428628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338081) (lf 8191201127926667378710) (lf 6510338081) (lf 6510338081)) (lf 3227941))) (node (node (node (lf 122887) (lf 3539315) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 9298194941127789690934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 1022439173552586808) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693613) (lf 7969840217733447778360) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 12483338298) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 7010438366023221690382) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9224480056518695862450)) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 1135024762163822678) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 8191075026037589147668) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 1297089471455625232) (lf 1035923578652573742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548349) (lf 855766399216762902) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 7969822186842263846938) (lf 57731139018789) (lf 57731139018789)) (lf 3244337))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 13690847308) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 1022435875822960708) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 7969930291925018607676) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 1089632) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 8412697194487219961932) (lf 11879686289) (lf 11879686289)) (node (lf 5973385299) (lf 7010483402019495477262) (lf 5973385299) (lf 5973385299)) (lf 16980549813)) (node (node (lf 6107389979) (lf 98967589650476) (lf 6107389979) (lf 6107389979)) (node (lf 7010591510958326464662) (lf 1022405085738827788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389353557) (lf 7969849205141493235732) (lf 8389353557) (lf 8389353557)) (lf 2089213)) (node (node (lf 99517413499043) (lf 12080283700) (lf 99517413499043) (lf 99517413499043)) (node (lf 16980091053) (lf 1044959918455324698) (lf 16980091053) (lf 16980091053)) (node (lf 9076870068535266394310) (lf 6936804522011184791584) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522875))) (node (node (node (lf 7379454317793767374980) (lf 1144008872278605868) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 16912449614) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980291) (lf 6493893502061884063756) (lf 13758980291) (lf 13758980291)) (node (lf 1941713) (lf 8191291226307494019142) (lf 1941713) (lf 1941713))) (node (node (lf 10403094675) (lf 17046757502) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 119853210615886) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 7010591488410552565774) (lf 119311441748119) (lf 119311441748119)) (lf 17114783975)) (node (node (lf 12684894357) (lf 11543511084) (lf 12684894357) (lf 12684894357)) (node (lf 101717107974313) (lf 1022407284896333838) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523620447) (lf 7231844335302459260950) (lf 8523620447) (lf 8523620447)) (lf 3293453)) (node (node (lf 88859811120685952419553286) (lf 981883680853753908) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551833775) (lf 1022413883442593828) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904835899593) (lf 8191327234213792120864) (lf 136904835899593) (lf 136904835899593)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p26710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc26ac4d509ae00aa7d5c6311f552bf60a0803315f93eae317809b1e193ea60728fa49f4f104c2224fa5812a030a7d1c04700960b027c6c5b704123e3277dc6610b1e02ec7608efb05413e8631f81d504d13e7e7d0804d0a212cfe2dd863103de0a32584c47b097a12da57dc3871f3d16262c4857b0aee2bea2c4cb090b122cfa7d0c6fb0a22144c20a84449f3f0e1403f4f9d958210dc54e4d6580ce006c0f74d639aca32c42578d629f37012402583689b7333846bf81a51b711f5e39787d69f331b2c31d87418e5e1d027cbc5b71f191ec641987b09f2b10dc6344f9383aa21fa7c8c3cf006e00e436d8eb29f1f09341484e9b848e3a6a7c6c5f90df23dda137c26f0c6d3bf62c788cc8faf1d0477e87d69f173e2c72b47f390661fca7c5c5bf1c993e2625488c895fb13ac57e4f8786021afa7c1c6db1f05207618887c9903a20cc3e44f85806a00e416b824905191ebe40d88490f5d3e0e01b803905de0e0c19a4f8183aa300a7bfc21718412ba657480609efb0a9415583bc9ef7018457480a69ef301ac03782e09eef19942f045cd8b6a1b642fe85cc9eeb20cc40e4f7387ea28523b8c8410ee201827abcf5700c13d6e0308f5b03ad3dc60a6807e9ec70a9c1064791909a1e42766c1571ec520de42a88370d3d2d2625784f7122d2d065a089710786257a5a0c3c5078e274a3b9c77300c12bf657e8115109f202c3c3c84f0f0d2cee2af8b4a95d7158457547798ef23b3416a4afd88b214ba574cf670edd2b763cc81be8b03156c2c04acf963615a456e45818ac2157c567456d8b0215b42b7857115f916065748b0b0b022d02595cb3b0aea2c1257bc5770af62bda591caa115d3160c54a4ae59542157c5434ad795ca2b5c574855d16552b5e2ab855915ad2b965a48ae50ac62c8a7b7c14f02513db63e887be93a30b9c17589d08f9b21243e64f6b8da620e642488390d3d3da620282be90471bb432d85150a2615ac219874f10461762403c6f309f2201c2ec4f67909e1de27b2c1591ec703b403f4f6181de01fa7afc0b1051d3d762ad8b1c9eb71e743b747738ee60454418878a9de314bc0308ef110193d6603084c31eaf1dc442087fa9eab0b7c03f479f90821e7a7a9c0e500fd3d460ad807e9e9f09141e283a09e9b0b5c7a5c669058520461d088110a853d26269841508853d1e1b48361020a05340954f378e7615442a7862b1e6d3d1679885530c6e136c26c824f1e87092c01543b987a60ee27a0c2ff05fa3c42408c7df0fce204279fc73507d23c721a3c6f7068d3cf607681c0900b212440247f5902a1fd279dc7e70fbd3c0e39a83e91e05217639a82eb07ce0e723ebc85d0fae1d2639887490d320e7279cceb710a13cde357875a9e6b1bb432d87469e67038c0614f318c5e1ae42a9434782420d1a797c73d1d1e0eec74882fd05fe3c52796cef100c13a3e39e863504ae096474747d190821f42415c82b10aa1fc23eac8130fa93cae2ed8604905f20bc30d4f298cd20afa789c73d0d7a0bf417f8f130aa9214e39e88530a9d3c9e39e81690aa2153c31a88538d7a0ef23b3c76710a53c9612986369e43195c7904f23849a0f4c790c0b3051d1d36398874c9e3f197c3a64f1d8de21d2a29cc105026114d628e84fa8a2f14d403d85388a23145c35785109e371cc4376865b0e913c66118822b0b9d20a62db85bb04191dae3b588290c353c5e42a880e9e2b121c789c48500553c46241847f00553c3e35f8099082e043401548239046218a786c5b90b7600aa785c6ef0b121d1a784c7310e913c1e2da86dd0c9a173a412c5b50ca23b623dccefd10b91da63b487b8904721244114807904a20cc4034f0581660a42781c2eb07393c0626684f88e8f1cc43a34eff89a6146277ec85f10a11ede41987b69df71edc41988649df3031c062801f00e604aa77bc20b0cda083a77ac0fd02393bce1bd80610fa63bc641887729ddf10342224eed807208ac0e281ee86730d441c6432f865e1aa419c4eeb89a6153a081c10302021afa774c2f107693b9e17783629d171c1c7454ee5806e054c03f4ee38b6e177431b4ee1838a07b276ec04d1db93b7e1e28e969dbb104c2214edb88c611942504ed98e7a093431b4ed7809608bc03f4ed5844a0dd2769c5490c6d3b4612486571d9f120431b4ecd909e1ef2765c5b70e721bfc35f4ec9872a0e3436d83369d8f05f40c083368f3b213c3ce4ec384563b0a762c15703813b0e02581c5041d1f66153804b045a08423cac7d910aa1e520dcc3eb017606e2760c7310de20fd43a74ebf88e601fa75ec6090c1e1a7c1ce883910921f6a75dc0730a6d3ae6266851d09f13ade42f87d69d6b1cc417586f1074a3a843a44e8d9d1a155274cc5b10da618fc74c4eb385e20cda758c5b50b993abe38486be9d5b1cec24085529d571cdc32984810e861a9c2a94ea9884a00aa753c1e500fd3a963678641078e1d02751c48109513a763988ea29d2f1cc474e876b10a23a5c3ec876710c23a8e3a5874d0d1e181c3a04e97873e1a4c74b4ea190c23a7e42a87d89d3b1cc43eb885d073e1a643a54e9b85ce0e7274cc1d50b893a5e1d0860f0e810ee612683b887230bdc204438f872201e41c74e95881a118c36c842c9d27217c42e4e918aa61af41dd4e8f8aa63a3626c84db00553a2e2db866d04121792744c7030eb5) (q (ReplayFast.packedGroup 6 0x1b5459b4a078d8e1b24503506f89aa144a836c07b072941ae40d8862a0d3070c0eb506784f607b2832c2ab01c60b82831c03b006a1292153c34f054e4002830c73d05e21b6c1dd86310d7d417e39e82f71d5d415e17b90569df73bec161505d829604ba82dc0e1018941660d28cdea02f18f480b505787f2094c1de50558dca1d2a829c1050255414617283449f670e0c7d9504f849a0f4c1da504d8c5a0ef2825c2f70d7d41260ea86d30b85411e1fa8818a08b0b9441c504387ee1d2a81fc3f7207d41062d8883890770f0c41d503f8cc21d327d9c2ef1f6540f63738838a0770be4106503985de0e0c198503784920a3a81ac249058540ce37086bea063092431b502f81a6029a816c1d50621405e20f85c49f5b0f3c80b4ee985e23eb477443ad875a1afa815c7050d7d40a63708eb0a04f02240154ec18cb640644318ec0a04b197c76050238242408628f84faa03f0524094501d83d2173a80dc7050bc140662d986f51071405e17883b6a02b09141e2885ca027206c38a429f8176198c14f5011832206546d1500f8eee2142806c2eb068d402e03e80790a79402605d8663161114d609086f7099a14d2803c635051d40160a7812ea007039c2525001845e0842787c7570ea63c3c76c4fff82b214f403b81c09ffb055c1ca4ffb9eda0b527fcc2f106653f1e1e98fc69fef36bc0cc8d20850b0a1431b4ff583d219442ea4ff387a21d0a7f8c1691e5d3fbe2408fd49fdb05a47564feb8caa3fa61ef87429fcf0eac2024fe585e21afa7abc657016612aa260cf5709813f8e04980c69fc309347744fdf83be0a2a7eec4810a993f6e20884289fab195c05984a69e33179c21985de8bc7177c2f1861d0cda3c647ea820a9fb31ee43a04fd7839207aa7eac1c50b9d20b620684429013202441640bf84aa02fc1614fd38462082a030c4210fca0182400c8011085109e32784271d613ec63268fb09fa302440604fcf8ece21127e6c14d02513f2e0ad853c9f931b142f487129f8f09341dd4fc5879e0eea7e1c23907193f063ba87ab03f13efe16182c504a2083a7decf6310c53eee12983b48fbf0fbc3ef869c9f730b9c1cf4fb78122031a7dac7750f860b4a766c63d1d993ece36d83329f631b747584f7d8122030a7bdc2e707493d8e17388389e9f03940624f47846607ca7a2c10502513c7636385230e213c163ba87c305a93bee070807e9df3134c2a64ecd883e170275ec24707493ad607180c49d37050c7794e918a3e1c42411c73110453a360168f7a967f1cec7a248118e6a204242fc0471f6121562da8b3e900f16cc403484d9f363d1a424c73b1d19182e3058ebc908f0fc477d48418e7a3a4241fc3e91d6920f639e8f7c90771cd474d483580963d8a419c2391d9920c639a8f4e8673053419c482f80923be2410c6571e0920663988f1c87431cd41d045c18b621702089c02f022517662d985d883b300c40ec41db8062076a0ebc03103ad10860198420814700b405140a5805a029204fc02d013d028601680a0814f00b405341238082048a05ec03f017907ee02181fa83fb010c0fe41f9808607e208bc02f022d07fe02181fe822b00bc08a4439808a10e221dc04508751d2e398874a902b215440c477790be1dda400c85f10411fa642f88008f4320c43d0477d90621df23e0c8310f811f9e42087e88f5321043d4478990821e223d9c7e70f65202640a8808904f20cc417481b9092211a3e3c8490f8d1ffe42487fe8fd7212440d47e58fca1faa3fec7e50ff91fbe3f287ee9027204c41347c390261f0a3d5c8130f551e8e40987a28f4b21343d2469f907e1a7a416c83d0d3d203e41d869e8eef20d434f461b905a186a030c77700c11dd63ba80608edf1dbc030476d8eda01823efc7df0fce21a43a7469d8b0e0fbc0af839f0d3a1cc41d086190d3218543a7886110aa203c2a14f1f8e623c7a1cec73507390e9639a83a4873f1cd41cf43a38e6a0e8a3a7c7310e9d150e39985428b8716c42e145c58b6217127d3c04d1f4d3e960238fa49edf01247b74f33808e3cca7bbc5b71eed3c8e32b8f229e9301347a443b98e7a0ee27a6c2491e993bde0258ef69e3316d478c4ef5806e3bd2777c04d1ddd14e602485389e17197c7854eeb8e763baa774c73d1dd13b861158ee08417012c105420d80960832107c04b041d084e0258212888f0134223444b809a112a222c04d0889110e026844288930134224475b8e721d6a744c7391d110846025821083db00e40f645518e7615422a7c73b0a9d0ef639e83bc8aab1cec2aa454d8e7615322a9c73b0aa507462dd81d0883316e420c40c7808e031a2f2c5b70bc904ae024812a825b01240964131809204c2097c049025d031602380c48183011c06040c3808e030a05ac0350169047601b811c8253012409445cf8b6a173a2e9c5b50ba5178e2db85e28bc316dc2f045df8b6e177a0f5c03903d507ce01c81f283df00e40f741f1807207c2215c03b085510a601d8428885f00ec217442d807610b2218c03b08610ed639e83b4876f1cf41db43bb8e7a0eea752c72f1d4917462da85d08bab16d42ea47438e6e1d0a7d4c0471f51359601c8d648b9b19142e64f858c963e12798c73b1e6120a602588289d2b00ec74a482b9056186a7d8c0c101263ebe04a8636882b111c2dc84150d7d3eb6318825904ae) (ReplayFast.packedGroup 6 0x1dc40028114959b08ac88d4773805e1dca2c0c0830922028a24ec49d21050f6e1ed90ae855f0abc56b8acf0aca159c56642af8b022b5a152c2a5055e18da8dfc0f7214313b43c7449981d6126404780b4814b0294850906884db03dc186811284cf099c307826ca37b11a42ed8fa6a377053c281812a83fb010c22a85d70eea1eac0fe51b980520094216807b023946de01481ee909f0504274852b822a213c29551b58a12042409551b3820a3dba75dc0771d7546c626491af8c9212a2416c463105946b63948516a3570ca439183969d7f03c475f51a98dbe1b740f74b9b9736175c5d351a789ee2f2a8d2c5bf1649466e0488f0c9f2b18c48cd4c6f98de3e5455a51a38706458a8d0c04900961d227b9cf7314aa0f9c5154f7387de3dca8cfca4b07d228825cfd181180230bc1878b9ea33b03345c5519b852246241475199972e05045fa4fe98caa1a947f4517f861604fc089517b821e3c3222bd17b18c6115c6394f7fa2fe3dfc6075197861e41a28cac145027a2eaa8c9c21922b9464606f9170a31f00e401a8290a31b034c8c5c085013d46262da85bb2119461e06e80cf171546161878a02a3070cfc4e65181a3022e841848b98a3030c2c1868c02a0eb0e3c83a8394a2ff088c10e8bfca2fb00cc0188c06a2f7117c22d8c5c9eb7070c7ad517981a6036c5b851778ee21dbc3bd90a58f0e42928bac02f00662e928b9c32522c52e06021803f170145c604480c0a2df45bc6168219184145be113821d1821452e233914a98df45bc63685a318dd45be2d685a518e945b60ad84670a7945ae5d384f7172545a607b8afca2cf01d4039839695a701ec03e839695a32b5456985e915a14596228876ea2c716d42dd91348f8b3adc3e24bd397a62f3c1868b94a2c316fc5f6515f808a01045e1515d81b23c1258bc5b50b6e2c5c2f48b14a2b71ab435c85b70b72111428a515989da280a8abc4750c09450e8aa914317e945562d585a918d9454e2da85bb046e07ba8a8cbed09d62fd28a7c5b50b7210b28a6c06b00ea03ac0788854a29345245f1481390261dd28a5c5b70b72140422351498bae2fba8a3c2990f85451619f8bb2a287169c5f85131806e44c28a0cc0f175e0c34620513f88d610b289ecc010b7e30da7cac5b7155e1ab435c850f152a2be47ca8a78a27703ac26451398d5a1aec2db85bb00f2056c1068364a26f1e943b64af98b1a163c57c5135846a07ba899cbe717c20c345cb513181fe022c786512f87be44b636e8742a257059c0b1802a934f1b844d34f2b88d23caa894c61d0c4a0b0a893ceed223644963288eb0a24703f40944f2b84623caa890c40d0859447e8668130a23b08bc1074ef582923bd288dc1c503d5388e14e8e229fa717947e985dea233193c21285d4a22f195c1484c999932386c1308e36a22b1c7439186bea00703bc801511389021542789c6bd1e25096631a825704b22122809d01310c544461fd8e88a21f08d40f9510d8dfa0d8a885cfd90e8d44260d88cdca20f052c09551058d7a151c881ce8f077944062c8875aa1ff05340974f138aaa121c78950fd89a6143a56ec77115b9412e37e904a896b11ec25a504b8e7a412a87dc86310361c4287ccf3b10d23c22879d0f305a143de06a90f5859a027c879cf670f79200640a87108bb31c4440085d8a1e33c2430a839c89c31f1c40d88390626138438a50ef8e0a177a876c2f70769203e413880ea1d711bc21850e98e721c0c873c2ef0d7d4396122839ca1c7071410550e18902121421550df883612a240ac815108943760ac90db81de070286cc2f502320cca86bc293051e077c127802aa1ab1abc3964ee7823e3b9a869c6cf07861d0280ec1550a6d3ba60b489a989a63ab24d3c6512039266639e8ee8932f26644d389970ab626824d3c5570aca269a4ccc999134a157c4d450d1853a07e2867c12d219b042408386bea1970944102866d057d432685c876c895712ac31184a2a18f0bcc17c838ca18b044c861c37521831f543c6478f889e102c08a878f084142fe2eb81faa17b126c26450bb8006028285cc7a5212a07e285bc6250c6a129a4d1c6e10ba9267e02280411b551f0e3ba87c305a1265630e862b094d1f963f285230a4226523f2c99f0a3a268a3c7c7e50f1d42d622a8770a1671c1c33682090bc142c63118635051542be32a90ad8dbe1d0a1b3c499093a18da1afc3670d620d7a855c14101ea13dc09150a981be420a853c10b0d7d1dfe07a81148b8f07240f7432d846e0094081832d00bf171c0f7405d80ba016402f81d70f461e343bf90a58226002404f50a389e214da1abc357069a1afa850c7a30efd427e2858442a13b1e1c08a509b956a426653885671591425e03984c8a12b0a5406040bd810602f2849c08901be030a3a4c6bb0d5a0d9234dc7350d2a209c3ee88650e911a5634a869b21233c24847cea10739423611981eea11708d40f650898dfa0d82843c0ed1d8917262e48430a10b2d044f689870782294a841c08901692d1e5608b47164e156c58f4b478aca157c5a3508189a6144a83fce631cbe16946f5507d8eee210a34cc699073941ee06780cd1bb541e606d80d119b141de10c81fea0eb054c19b4c1f98ce307c2eb8c78a0e713a408a507186a204ba2fac775102617d259bc351029a0e52508c6410d9a1d02503ca071422))) (q (q (ReplayFast.packedGroup 6 0x4a6e32990ac9d231ba474852998de620e292ac5b30dce499a7fac2f324a9391633586ff0bc1138636384e09c0311b421441e983d23fd26a6ce451a9933a67008ce90366361a92ac24b24a9128e2558463094549a6934816ea06719bc1ff8e889feb3fd44d3903308224a62810c6e920414a662378428a52f009c0b74ecf8c923b3a822c6eb2089471e0a691c6a52b1c147bb529381d202d2948c643104d4a3e11c82e09aff077c1484ce199c206cc6bf528d9b0606cc672528b99ba35ec0d98deca44304149014e4589d213b47224d519aa248846cf4d51833a06646854d4d9a9a139c6a84fe19a4e34fc0d98ca6879b0f347f05289899e161423e8542a50f01d403983949e27096478983baa50b153c2a886bd0c6a0eea426c6e11099357e2768d5ea5070ef431686350eb61abc2aa52818df6144a93fc61d0c561282207c40f085d49f611c8394a4f711b421652798df21782426c64f1d6221342e74fbb87f23eea93bc40f0851174e2e785d308c610343278428a4eb1ba428f8714a4e7055408e5271809a11040154e81886e3a02937c41709b9214e42986350aa13cce15f8f33058d49b601180c2a4d7080c160526980461372933c733099e20da932c39506693aa612c8f13077921360f18ea882db0bdc82b84d302da1364426820300553f7e1258fdea4c70824923836906c2009c930c14d0255497e128820303a128ce37286f114653c5631d86cb0b850bd635e82f51e2a155292ed2592256153c2a884db24b7121c015525989b212142a65257890202cc32b84a8a0eb41d4198525583be0742929c2f11f8d493e92786bd0a99494619790b1051205dc2a9524f8aa2153435384d90662077c895524d8e823ce442e524b8c96093414552498cd2092416b864b057e3bb4145511990a2185488c4811849a43b234bc2490c9618da309c58702be1d343a586150c261a5c40852479d16478485947b99d4a1ee481f511782d20bdc1dd508d8cae445c846828e9fb33f647845245a1a63ce441d50e585ce0f0487250c586e21bac3894115827a0452411c5b3104514b60a0852c95af113c56b40a5842e02920fec21d03f9023e0a9808ea04704fc86246f78dee408a760c7311d8110560268414a1f31bc487c41e987b207a28f4c21d23d11a5630886948fbf161c3ef48558c3e215291fc2eb247d3f4e3358fd2a45304fc9144f6180923d8290bc3df242d09b609f826ca06716d4819458181a216028cbc217232d46ae0a991aaa17f087485f52438afe411a7e4c6e71f9140262be9008a25f193c89750ad87ba42b202fc23700bd127606f849c959f08d456751c982924722834c21720d1453630f914ca48319348974f958c3e3e5289cc14f2271427e232909e817b032c05e50678466419a83dc0d120f541e606e9078a0e3053483850258b1e409241ac22d1069438e11590e2a243118c8904ff58dc23fd2777c4631ddd3b8601c8ee0a1f30fa487c8f02a47f09141f4839c9fa71bfc7e9523d87f643b290fc2f5243d3d067888f4102c20eea91dc15d1f8d14ae0a0852a9e8702cc2da8481167e12a431b816302ce10947a1523985ae40da88cceb7073907a637081e910424464127824b00560bd408c8336a3bb47742ef46078c0e183c84846198e0e179225cc0bb0cc60fdc2c7874f10ca1edc3f982a10c3212e291bc4750a793d4611c8f50a46b08cc0f547cb906e1f2c1a151f7885247dc21652338ca61d0a814c1eb205207b2918c1c303b148be36c85cea45b095415c8faea0e703947be45c988de17223f3c0f7028241ca210c64b0d19001e01987e70ee2001c210522b81c63f42914c30d022d489e30e862d0515489607280c0a3fb03ac8fe4ebf84763afa911c099012e18da910c1a11979487e179802aa43b0394264521b8c9218da0b5c16b00553d860a58f609fcb1cf47f252199f8e3b640b2c16502c23c3242fc2a501c6217a162c46508890af6162862d057944b6326912ca42f413c32a86a90e854856434874ca42715442a984d30b3148460f081d08947128c253864f22413eee17b8fbaa41f03847be520d89a616442a6520b8d520d8a904c24f0135481e6908e85095e3a02902c6650bbd201e21b85e9100d1dfe09a877ea40705341a88128a40319142e751ff8b7e2c52504c70f061a28228fec49b0169429e08690a6a3f3020c8fc4c938196324a8f4c29d23d147ee03c8075038147e606580a0a3ef193c2e751f584ea18da8f9c1c303f147c6233807ea3df11ac24d8428a3db122c05051eb8eb2165a8f4c5d703fd479e390871b2199427623381590a0214da405c01f01850a4e07280c285130a2431282928a5b14b484e880aa3cb11bc21651e383d644940f751e188d2110a8efc43b09e204ba819c2ef2065477620684630851476e2368536a3b3021405051d7847a01fa8eac0e70381474e117838ca3a3038406151cfa19a04aa8e6c35906ba1afa8e5c14f0255472607e812a86a70d4c1a486bea38f08f41cb51c588e214ea85ac0452169005600a801900fd470e0e48300864f004c00b807e86370c9c18d86bea14b3d9c85250c1827e0c2c76a90c1022d470624a80a0a23701cc03b853ca15f11c407784c8a1071bec37c844695af01142058060959f0c6c0f74329847a1812047c11d063a0ca435f408d811a023c31b4115805e06fc3cb87990f0e) (ReplayFast.packedGroup 6 0x7a641384cf0c22491437281e914960f5c17b8fbb136a161c82188611e2e44b455683050c1a18fc2a1923b12fd0c1692287310dca1b1c26781e90c22292c1eb8fbb136a161c82188630aba299c8968aad0b6220e432387430d4e1a8485689e5103621947ba853f0e8a0c1455786650c162a54878897f048611f453c43058bd23f2418285c2904f18440f4869b9542292c321c3d72641184630881e90d8e49143728643155a1a6c533863d0b62491437287310d8e29e423d865f0c3221947ba88271d9a091c2f385e9136a42cc557469b8c8e42b44f282e70d360efc1ef8fbd048a25fa34dc647215a27941738eab0e86057435086a71fba0fbc2b5874b10c23a7c1d290e5048e25fc7d189b48c874904896897f077e0f7412289e505ce3ef4533864307de1a6c53c4fbd87de0e7434f8f3b099621a47ee856b0e953d8e31a82c28c232a840f484cf248a1b9436386108fbf197c53c46118e620fbc2c38fbd077e0f7434e87df13ca1f6c3088f629f7b1cc498d912d0dbe2ab44f285b11f7a1d2a963ceb7102d49169228ab4a4b7279494d855d14cd49163af81e8a2db44b455651038cd21cec32492fe88fb11f49634f9b91c2237c9584f338c5a0a3a78cc6451d61364e325828c9897080c1b048dd8d7a4a842428554900f109420c47b9a4b2496c2a647b594f2163c3dc463982ce121c2aa461b84063cca30cc65f0b1e1d1a0f4c1e909f71c2c3b2432d8c960a3a176c5e9209107a655981e90d2e1c0c1fd88df05ee3e6c0b491028597144c8b6851883d31ce442a832d07c60ffc52588df11c22acc4da81e9266e279492285690c7218ec5338aad0cce3d0a0f4c3ff136a2acc1f184fb152a147c26682470e6a238446e88df0e061ce419d8a790176198c2c582cb12fe07a455685b10c76201c557866b0c161ed430d82a10ad211e40fa8a670c32195c059882d09510b2e2c5866301761ba428f84cd048e0f14508885910ae21443db880510363adc14f82a1204213e493a8e91073a0b2c09c82ed03f913ee2b4931114cd0cb642a84fb1b260cb2305c6e90a3e1334402881b09f23c64748432d8e16145c3638a4b15662a544f284cd0a3e1ba41e182e718960cb44da83eb0c164912625ca4b13ca0b9c55983c30e6a25fc1f08c4b142113ee38588551b26145c3818a4b15664c9454a856b099a147c3748a7909f6215c2b48a67090228444bf92571faa11ac8a7930f136a3d3c807c3eb0176343a508c3c51421312e625900ea67310bc23b533787c60ffc525897f156627944da864124894cd61f5924490ab2acc34bc55f154119be0b48fc6865b1c0c39d82490cde40cc1ff8f4d0c963e1416b804721260afc14682010406215434b922d090a15247d28fa900560384210832d030d4cc62c89032a5430be49504fa38caa1cec124866905ae40c47d1828b051e4cc47769333a1260b02998cfe90caa1cec36e81e10d7e0bec996532f8c960ffc12482d71e9a424c14750eba1d610c4235868ca65b18d42428487231e00aa995c6dd0b9d4ca638086bea64f3ce441853258cce1d6a990d3210d524c6a991c4d30b221552990d3210d4e4c6a990c16907764c7e31a8552a63b00e401b83368d37197c23d869aa2034aec3ed4dd98e0244026c9c5910cce3a2267ccdd91b26066467c51dd8cca477298dc6470e8547762fb91dd1d611a7e398869ea633198478452ab9e624aac2a953178e0e3dda92ac16922253b4639d86691da143c6384824d1e4602cc41086750d0e1a2c8468eed0bc212ac0148eef085a165c236850e9e371f6c78d469f8d2a1a7c41c8f3b1e37218c8784b0b9e36495443046958c2e1a5257fcb0b0b1e161c57f4b0b969616145854f258cd23c92051c0830196028a98ac6690d2d4c4e11682e09f5b05a47d6531189024832987c7390cde3b42986c54d0d5e1d6a985c4e110ad4c26262842ca60f05a4747530586ce0a3a981c5f70d194c060b483fb1f5913ee40d88050a3e13ea97fc4811d5a3cc4955c4d909b64aac31b4ee780e200ec01a806b2362418a27dd27506d63b9c27d52fd85ae09247904e3987b20bc412692191042077c7a048118b5638e21eac3d510214bee1eb8fbaa5f305640e052f785de046c1c08332a5eb19ac2ef50318caa3fa481852f3807600e42ea52f18e02143a7e5cad31f954bbe031802aa5db136c75652eb849240d4799909325d3071414652e78c92120425352e582a60472971c16904a63f12970c169079e062a96fc71109ce170226bc12709ae043a96ec1f51eed4b6e2fb90b2a07b16cc81e52d98cd2102296bc7890ff545de06b917685eb0bd496ac62f0d7d0bd617982f4a5a7487c35f52d1899a4a6286ac6a721a93f161788fc4a59f179c20d8eb0a59b1be42ef52cb8d521ac439652c98c9e48ba963c663104d4b162f390b2a587012c02685e4a58318d414652bf80fa083295ec0bb19fd4aee37582e509c14ae60b49252a56f0f4c7f852b5838a0d92959c1c504194ac61e78ff0a55f19442e852ad82d24a12952c2e52549413617b83fb209a444294cc5b32531497e17c925e9f0f009c0148f86a5570954128802aa0731b6c81c52a98e3a023a953c63f0b814a9636387c710360c4c2748714a0fb41f493a52a389a61afa950c2fb00553a463638e90a4eb1b1c93a52558d8e495294fc42d09554a76383820906c9)) (q (ReplayFast.packedGroup 6 0x1574564929b14e13cfe87185d29e37148c0f447cb8f96182490684810ebe0cf42b18c318aca29ba597cfa724192a5e32692f28d3b01bc01c803700da0e54197460989f61f2c3048a9722591826323873b03b21c2c1cc833b080a2af4540833d215a0f9c2b189ef071e182434e8a7106e23aac4c4848118664c5434d92bd13752c2e40a8f1c952f0f9c304482b8c461d0a304c3bf0c111f2e3e5856506791f2e3e587df152d11ee23d882a952f1d7c5544a7b9be206646874a6981660a223efc55703d11f2e19e81d90d23155c555460983b20f7c1ee89ef0c1226222c1c2470739134616b82c086870b5c21041d987d21bac0ec8f090cbe3cfc2bf8a7883b3134436286910d820d0c927886503b21cd4919912d130229a412287df14f51346268924f0dbe076498d44d187d2218474f834305d61bac0ec8863249e134440d833d0aae148c38a837112be278c12283a502ba3aac2b189da89a325e487289de8687493c1ed924f0caa07641a186c10e850d0e2c1853f0e160cec1c7886310361f3443083e90e8a1bac175873507321f2c26890411616499c1b890c50b6230c41a192750bce2a5c55b840303ea4402268c81b0f9a0fa437582eb0e6a277c5448371218a16c47e483430bce20e454581f509a24a5454147cba49e0764896458390c6206c3758583150a278c1b887150a462a822c1d24f0caa218c0ec83e90dd60bac89687cb0e861a8440d86eb165e160c29185630e2a0dc44ed4b2f90361f3437589df15120dc48628fc90686179c96e8a8a933b15940f4498d881a10aa3f4c98d0ac626823efc65f0fbd12d625e84b48fcb199498147cb816612047f7925708d610b40148411211a09043e5469d8d8a0bac1b881d521ca0f0484887da89e71b2486243458af63c7a0ecc3bf09e61f9459781d9133a27b20ecc3bf07d20bac3758f1b10361f343e386110fd20dc436490c506260c441a28343043a07643c6877e83b3070c0ec46138d3a3a843094b2f877e1f94279924c962b092433482d7057d26761ec8986933719a416047e58dd61b0c78144f387ba266c27986c90fc9266e27986c9077e091487c865f07ba27723f2c3df12bd1e8e2b88a7683b31eac3d181fb1f920762279c3bf07d20bac3758f1b0f9a496c1b8834303ea206c862871509e614843e3831103a6179c3f4864726562c541ef870b13361f947e4929513392c5612281d521f22c5432d9295165d496e1ee87e913bd13ce1df86eb07d20bac34f8f1b10361f343e387e906e243141898715068a03d423084f30a551fa63f4924f8e8a13ea926c24521f2197c53f47e987ba0efc3f483df077e257c12290f90cbe2772820c9e313ce133c82050518cc24142781c2eb07d2181c3a08f031fb148ee12482c0a2031c1433685e0a0a3197c4e045fb81fe49ca21fc5fb0e0a199421f85dea08b02bc24184a690bb193c788885d005540ae3828512825b05240964f138176163c688485d884a12820f4c1e9067a288234bc481249d185e1b8905089bf0934170433d89be185c1eb8ab3248a137c19e870b0eca1d643ab8ab30c2e0eac1d4873d0d2e3b3c24086b90aa9185e30b875f0c2e160c5508ab5099e1ccc375833d07c61b1c2c3874b0aba218c533929b2466279436e90450b622ab230bc8550b07137c2c184df11c2237c19e870b0eca1d640b48f1289bf137c3af923a8c13185c87244df9566292c175833d07c6137c4bf924d077e0f6430489e48c2f40ac3ed460986e21cd430b860f0c12440442e524d94960bac19e83e309be25fc0f4840125fa49162b48a66a4770cf40f484049fb3181c7ec4f0390a2185475b8f0298ab16dc62a50ef8cda43ba8b6c6650e0a17dc2ef50218032408230bc72f0d8e0dc41e190d3249a215c30b92baa1e304c429c92eca1231f1c1884ee78c923b9a83ec6650c15417e93885e4a0571bac1b892a4a043019408e4fbd84723b92211c4c5084612827cdc53d0a293b361b88c3d987a41f262ac4d32055209e24092330fff1a9c2a647e986e20fa417586e50e6a3c6c34a92ba8f970fa4175854d0aa615ac0ae88270e951bde23284c88d37424c83984a689bf09141e28a111e720e7219ec6f709be0cf42c1c53f07321a6a19ecaa1099e1ccc0f48a210dd61b1c38587e9156a1ffc3e58517152a147c2c18c551032218c402881b1072408419e92748fff1fa455a81e907ea28823e5caa10dee07a45108ecd0e161fa455a84cf0e66137c37b81e914421bac47088df0d8e2c2c55787050ffe27941c7837118621f2c93381f5108a3ddc2f390c49d9b0b9492d49998e6a09143efc47b2521137e3f48ab50fbe1bdc3f48647149607a45108ab507d21bac3638f0910c6206c26f83e905d61cd434f8839077e16c48b648279d420e9226fc6f703d2288437586c7215a27941b884df0e291fa63af86f789f62acc34b89991496209c54a86f70ad64c94358816925051bde26681e914421bdc3f4884303d228847cd927506e227924ccc827152a1c2c28b8ab30e5e266454a858b14f126660f48a2110130bac28f84cd0dd61b1c1f386f718aa2022413cab30e024c942c886968fff1b7c1e889988f5f1ebc7d047c983aa41243e483148f8b0b9c12281d507461f1418a454387de4392277c51f099a1b1c3ff881b0a8613ba308c3ed0cc2091c8484543a59e3a42182c4d320bd) (ReplayFast.packedGroup 6 0x2fb45b68bd701a604f4574535f8bd63bca8cdc10523353bee31386311df620a29aec6270c6208041605359a6b22ac29adc4730fad4d660f48b2ca6af07a4543535581da4a3a9a9c4710a793d4e2388f52a6a307a4558534f8052081c222492d83d224b29a6cf1b0e294d26191838c9d5f4a84757533b8c02180c03f533189a63f72995c70109a64c02981c06500d21d8429e52bd8cbe4af2961c66b0dfe4b0a966c5f925994c06024804d0a314bfe38482f90d7d315602684d30e761afc62a85b91e1a01c422252ed87de410c7508ebc91a32344469807ea03f03f480f51f1809a47c27cdc1291f354b5632a8742a5a7053482952a3878a09141f686938cc21a4a806c3e7201949960c98d10a4c71194223474f8dde16343a7511984d61cec317848725a5423e39d92d50aa90bd6135873b09a6164438082f526453f6626686ef0d3d3cfe376874e9e133cc439d854f0aa61214243859925421c0c35f4e59815e12a23ebc5b70b6a1812349c7d71cb21a4c8474e599e121a3c3eb4b2b846e07b217ec2fd04ae0ef2512cd051bce06646cc499d811600aa41fc73b2545181e3038fd922321d02418c02900fa10b23efc26b007200dc19a46e18ada2caa27dc4fb14551b7e135806f007200dc03692648db74bb451245e38bee178c79f85e084d720c413587df107d09ae135883f10621b7c4ce8a7e84d720fc418899d0dbe09ac554469b9ab213b472c426b84d620fc418932b0dbe4c0c94a43fb99ca06c46c1426b87f620fc41881e90db613c428b86c10dc2147c99586df0d521a9c35092ff04d64c045298563267619242408ead0d361d64931900f13714bfe41f883103d21a9c2b18fdd267509ae560826b14fd176619e8a4287f720fc41881e90aca20fc41883fb0dbe4a5441f883103d2176499586df25fe4c962ab8aa88bb320c441f899d0bb12876523833d14394a56529833d14510fee41f883103d220c42b2932507f6176494a932b0dbe199c6ec8aa88b8310742f885c087f70fec94ac56510610fee99583ff07f64c9437086df0d4e4a542be8759155226e4529866301761cd4123847b1fba29ba992c55710614c3e32484a090632a1c998855b26622a1c9a58831150929a61ec8a68906320c499586a70eb23f72418d32b0d424c942c8883f150e4d3c99586a1264a164454186a52656199c76788310d424c942c8883f0dc21b04354930f24c629cc1358a8aa61f4c3c50d4831a6561a849928591150e20fc7f18a830a4220c49a486db26561a8499285910a2e343c4d780bb14e54d261f589aea61f0cec41f8a8726924cac36d86a1261e2a1420093250b22145c41889af07ca29cc54185210242403c4178da2a61f2a1c5429349148a4cac99886e10d4a0f9c9a6863d12f24c3c9a5534f8a422a0a9a6d3310d4e0574756934b8ace2982418d349148918f61e288311e723e6223dc5b10c7a11ec584426b8dd210dc32e826aa6934cac9818a852662156c54352398c9648e29a3c1c704b54a761b1929d080d4d162b48a70a68718d4250534181c60aa49894b058afa2c1299fc58b15014cee41f933b267b07a4530533b94c2159436f8a6e945b15a451643f387da0fcc50a5337877e3e622ecc6df153909ae2f485d884d309ac06a8268a5bf3cac1b252958dbe29fa2efc63b0dca17a479a886510c63dd440d92de8973199494a85df03ea12e298fc169263e3f1225cc43309714cc636f8a8ea07f15fc81f532b8db61b7c3b24f03878a3c0a34cc24507de0e8230ac74d0e96185434c483f8db62ac441f856515192ca62ad855f16514c9e03b807b03814c8679d8869207d3e2e7c58e14907f1b6c36f8ac48dc31b6c3708ab9107e1b8454453118cd23b3a97fc59125fd4c1e9938a10a6073eb43ac92ff8d521a9c1e78169077618d42aa483f907e07a297ac6491e494bce1f78a4ca5db0cf4527483f8aca1b8436f8aba9027091441f45f3902617ca96ec6fb0e593d7e3258f5ea59f163c78f51d788e6475a95ec6e50e8d4aee2f39048a54b072c1b252918d1a191c3b24f5b842e3d6a941c12f02521bec866527588da00ec02380e31ea1499e2408ee6905707dc56144fb952230f452a84fb159223ec47f882b1556496e2ab8ab490574c1c415524f823a0612926c55f152113ee39f84faa09f10248274ae995d24632923c0f50ee543e67838acd0bc143c60ea89eea1c70f7489650c9878627ba7e7cfcf1f31184e1f78612884711fc21142ed8c7e0bb2792c73d1e49431699892469d9f1cec76747e58c8a1f9280bc6d1202d40c639b9030a09318fc8244acf83922b3a415c3d702d20eec354882b10813c3e02190c89d9b1cf4787481d8c7e41240ea881c987b076419e8a90939318fc2f49049102a3f224e3c13d0ee527064e389c9086e2702404c6af0a991f2e23884c88c131bfc97a433d8c1243143e586c70dd61c2c175873506760e3c40484cd0a3e0cf428b85631d9a276a404ca630ac607a2304c6090f961c2c19d833d0a2e148c2ab8c3d21e2438c29187351011438e30487cb067a15943af8a9c987b1c2c862833b071e1f2c36386eb05d61cd44f18a9306e2133461e50c5867a15942b190c521c61d7c53750e3867a15942ab85230e161f2c28b90c50e6a0cec94d8a9d155243c4404c579024220243ac8daea18b1c2c3b290918c8e42b2820caab0abe)))) (q (q (ReplayFast.packedGroup 6 0xcc42da815d02e22e7c4b68a0f1146284c31e816513b121fe8d086ad0c4e18c435d836106ca052c0e0806b01c20b049c58406897b02ac25e86310d76187c352887f030205fc0ba828d066a0ef41f0487f8c621aec30f86a5030205fc146833507c20fe48fd8828897b4684356862f0d76187c1b2814b038201ac07780e726ee0dde25382ae84033014619830d174502ae3b286ad0b6a16ec35282010e5a454c59580ab07b21a9497b40ab8d5a1a94100872d0d0e16d42dd8b2b0c02454c01c91a10d760f6419981190155080610086270c5e16d430f85bb0e4a1a348339375094a426a100c2e921ba0802174c6ad0d4a1a143964201837a080438591a106760ba462081430d1630b447e88f9044a036477942e983a616d42dd91530d122cac55e8ac91e2a1fac42b933708e21aec352833302aa08fa167c22501b20b52100c70b0072468419d85b50b762fec5f391530d12180c595830317ca097411282cf18220a544148748837b1ab435285e715920ba499a870b0e5a4dcc25e868b040206f423886ad0d7616d42db85bb158617b41bb81ed1dc201d443f43778072468419d85b70b7609745ff830303ca30443a4820d052a4374167cbe717ca0ddc7b682ce982311c40a78f6100fe2f9c5f280c91ff60dda5ffc4710d5a1aec2da85bb03de3bb48a6887f80f20d949c781c1229106f635685e70d4a1cb4238868b0d7616d42db85bb037a07bc0f88eed042a09741b2938f158623f447c85eb17fe050c8ae8c10837b074c35685e70d4a1cb4238868b0d9618ec38586bb10fe0ccc1df8f9910b23dd42e2803308b606f2608cc270bae30425ffcc130bae30e20dec6bb0d4a0ccc2db8ac30bda0f6455a803906761ab435d85b50b7607b4770807906ca2ffc0de84d70a6d06f647e86ad0d721aec35291bb037a423c74d8aab0ae630fa5ffc6ad0d760d948d085bb0b724dbc082802a90ff00e423891a10d5a18bc35d85b50b7605541959375047e07b4770807506c20d9407e8f0d23621ab435c9131011241849ae423f807218c430f828f03ca03ac03f42018d5a179c17486a5266a1cb425e84710d164dcc38591a106761aec2db823f0fbe40e419a815502fe080443f807f042a4dd48be913d17fe458243fd1a10d5a1aec03a80eb01ca20a41b0836501fa3eac1d5936c84031aec352833502aa1f7c23891a1040201fc7a980eb023205e47d5423f8d5a1a942f382e9266a12f439690dd0bce0ba435686a5266a12f4345887f04021cb4238937323421aec35985b71eaa09747c2914d00fe04cc299814f082a4dd48af917d227a45844a7822922ba17ac5614201840208fa7aacac926e60ba425e868b1eaa0efc7cc88591eea21fc365863b23420f8482b817b02ca3e047c988a29eab18c430f828b1ea921fe25e868b26e62b24318861f10fe4dc4365863b1eaa0efc7cc88591eea26240c190f11f0318bc30f85c521be426a7aac9ef062e262243fc87f0d5a179c17486a5266a1cb489c90db09792ffe0a1894f01b22b0c47e935e929f2ffc2df8c24924b2e7c4f7487f93de1ab42f382e90d4a4cd43969139173e2ad425e868b159218c430f887f051a02cc7c0487f95921ab435285e705d24cd439684bd08e2468435d83e110fe14dc492803502f6135c78680af1f012496317861f09523e0243fc5b50b7200ec215849b02ca061a25ed373266a1ab435285e705d21cb438591a10c4e187c3469389029e435c9c7823326ea12f2119c5b50b7600e41198f5503d912f6313861f0bce1a348d0862f0d7616dc2dd938d045a083416b82db00fe1f7c4519063129e21fc49281d5122612f4605538da27a179c22b833b1e7a4e329c7c5b70b72141422350d78d5a179c17486a5266a1cb48d0807108da435a9c6c22922fa45840a18bfd00864e346058c0901b6175c2f9538d8b7e070c62e8c5b01b607f25fecbfd0b7e306286bc62f0c3e12849bb82ae9f0315942b38ad89d4f05941de4aeb8d5a1aec16b82dd04fa20a4575836081573c3430f85b921ae02ac75342e98b6e4dcc1748310862f0f1c7c042e9a6e6179c30f862705d21a34564863123460e0c39489ef062e3e6475283bf0516262218bc8ff11f60e0c4f791a306d60c5c4c4914d15f6131484d431790ae1f1c42c8f750d9618ec1e381d5181a171418b936389d62a42573d37715cd0ba617493358b6a2af42db8311958617a456342e991fe23ec2da8abd15921c2c8d18383070e1ca434582e905ae0e0c4f789bb26c6295431d933485d30dac9b9863b0d9627bc4c483c703aa3a941748f3d17c10ba642b87c710b23dd40ea8c0d1816171418883170b5a0ba457e538b82ca0eea9c4c6ad0d7616dc2dd8363106a1d228b0d16117c12bae318861f051a0b5c2034ae795ce156c5754ae79696159c5734e598c5e187c72c538797962f7c0d28b90a6ef16ec2dc9376a70b0f74627537fa6fe27ba9c1cb9d09d630929c0c61f0d4a06043a1537f83aa303a9bec1d513114dee9a28a90a6f316dc5615377a2563cc29bac46d229d3bce2da8abd15223bcc226841d229e318a9b9c5b515794dc6145818305194dbe35d86ad06c20eac048935da6ba101a9b6c6ad0d7616dc2dd820d26d7101c1b053698d5a1aec15582a906c14d9e2da85bb04f24d9611981eca6c7189c31786bb0c3e486294cd2990fb54d86253842e95d3) (q (ReplayFast.packedGroup 6 0x124026895912a228d428a893f124e15d421b859918d108fe11a85bb0b6a07b4054862f0b6a16e48a7842f08d63f52054c23f01520c848b140a98b6a02a455e487f88b6118462f40a98b6e02a4055896d17fa21fc4e24a3582b61ca41ca49c589a2175c561496d8b6e16ec88e487f917a01344b682af10fe4dda4b6c62f0c3e16dc2dc82c5094122f6055861f0ec642b41c74887888a316a268cc5b0b7e302211fc8bd22e62a44268823f015216d455e85bf09ce3032268c8bd110e1d8c318861f180e3114268868b138a0a444b68b6c938b18bc30f81771273128479882ae89a3311460386310c3e0a2c2688c24917b08fc05486bb0b6a1a9445e83371522301455e8939180e2e9418789ee927316fc60684eb173122f611f80a9037a02ac31785b50c3e16dc2dd8ec322c608d418181ed117a1a2c83382d708ae129449c8b33146a271456c81f71746307249cc62f0c3e129449b8ae712722e92573c25d22ea24e460c8c5f18ba010c10e814122ed24e661c9372926f2db45b984eb16b122f62dd85b5046a07b431888870ec600e479088bd0b7616d411a81ed0c623c844438763268a2b2245ecb3912722b9a443c7650c3e1a943a1423f82b602ac394823e815302ac05487eb8e52056c11fc39500fa14f2054c1bd18c602ac63c823f015201ec3f593491dcd1fae11f80ab015201ec1c681bd18f2318c3f58887064a3b9a443c1bd015616dc2dd820f184218c430f828b05ae20aa3f5c0ab047e02a403d838d00e201a445e86bb0b6a16ec0f68ec902323c349bb8e59055d08fe0de86310c3e08d411c8c0f185a08fc627828b09a3097c4c4423f837a318c63c8ee7045e30840218239185a08d4607821508b20c8c77a817f03062f2c5fd8b750276036413084951d1902a60de8c6318f2116401980ab0b6e16ec1078c21008602a412e84d1047e1fac1c6934906060c845d78c0f028213ac7ad8937019201fa3f5c1bd0fd508fe2db80ab0b76083c0de8c2109a208fc3f5c1531dcd08fe11f838c89a302ac31386310b6e011c2688886847f187c318918f0c4e01fc16f8421047e0a2a054c1bd01563bcc0a99349071a00dc2dd85b503da02a447f807e8153313c60781190fd602a474d4ef3837a31e46318ee7a6c62eba45ec1bd18f202ac3b18ffd17f616a49ac4887917a25640fb88869d3725b45ba4c3fa2a22e5a61cc41f14e130ce8b08bfa982313ec563482b905626ea0dec727037930166268c4509d62e825ffd38318552ec631886bb27152e8e60c849116c520ae4158a2a802b053400a920287cb29541f28a2a837b16dc055823d0b6a41b430240ab81561d8c0de4a13a0924b1c872431188da0c42492c23d26b508ee11d87d6922716d42dd93648b872db42498c5c862318bc2da861f0b72129c21541bd81563fa42da85bb158e16dc55e8311122606f459589890b862ad4509892513de075460585a718192496055892515692bae5f2825f17d1284e48985b5158e16dc55e8311037a11d43eb8079246d170e2da8ac70b6e2af418889130d0a06f62db8ac30dce16d455e86c501563fa44c4863f185a06f428d871110963dd48248a130b8506f60de8c789427097c9c289ee922716dc2da8abd06222b1c489851b0b6e2b0c37385b5157a1b140558fe913121c4455a884b1eea41244f78925a53629c42b18a9092271a1c2db85b5157a0c4463c868b156a169c63941bd9e362a42055c0ab12261c9c0de4913959202ac0de823d0c5e187c9ad892509424dea0decac9122602ac0de85b5157a2624509916326fd284e2db8ac30b6a2af44898a1301560dac35d85bb0d4a0e0c1bf8ac703da0cdc7e483bf1f9d244e313862f0d76187c47f88fb2432284c055836b037a1aec2da85b70d4a2af4561891307062b1c7e4884b108a3dd43b38f151f32074c1df83369227295447d88ff015606f4318861f0b7616e48b190c9189e2bac5ef817b2256244a575c1bd14aa432462780ab22c618bc35c86310c3e05745758bfb0302154c489c91305192bae0de80ab032a064462c83511795284e564803711fe4ddc9268aaa93b32b248648a5492db09944c4495b91fe00dc31886bb0b7616e489883bb14aa0f144c48119015a00aa492c5b50b6e08f42378604922718bc3458fd5055d1fae2dd85b900d64bba055d1a111f602ac548937720810dde5d88b7b03322f32055cac911f602ac1bb91a10c62187c3f5828d01662b9a3f5c9ef159216d455e81bd131241243f588571d490dde05591a10c621aec2da861f0d4a4e241bb8331157a2b2447d89ef173e03f478684bd180607544c480ad052112f64f788fb0c4e18bc35d861f21920f1c52a921913110dde1bb83d30979228e23a87d6897b0ddc0558aea86ef02ac8d086ad0d761a941bb83e10fbe0cd40bc811903063eac9b4934126d50dde4518f7927120ddc05591a1037a18c435d83cf12260ef425e82e120ca03a47d580fd030d12f611d8ef50979244e8d086ad0d760eac0b2836100d64c4a451d1a10c5e415c0b28ee710ff256c4898569126d0dde1bb93890c7b052c79e44bda28227ba1bbc4bd10fe468435686bb06ee0d8c0a581c100ee01d40358efa86ef12f443f861f015618c414586bb234206f41f1835b0c7a0eec20382b5270e1a1430f862f0d72228c0be855306ed228e35286bb0662249231ec6a50d76) (ReplayFast.packedGroup 6 0x12419d80430f4e08f45998c07038643440fc8b87052a0a5c0608c25002602241938b6d089a256c3b74b33847a16d42dd8039234601fc9ad844d18ba1dbc06b80dd10572db48338c248f9f086410e87cf184908ce0a6804900ee20ac10b8219180e08cc612482b819201dc1a88c510676010c3d385b50b6e1dbc3dd8c630652468c3958c0718be070c22e90d118ba03945c344358676306402187a70f2600bc35686bb0d6616dc3528bc106d204d407a812309e228ec612821916662cb403b80c9105610543b78b8718b60a6421a9076965b2cb40e08b3b970e06645f64b33826a03d409184f10d5a1aec35985b70d4a01ec0ad841518be42ac62d482b8d5a1aec35985b70d4a01dc06480e5082a20ac3b74b2d83822fb40c88f7d17ad28ee51d8b8705563ad251dc1991457421c5f642a7847216dc2dd820f054e20a41aa82a918a22f040d88b86939f010c10e876e929f010c0208c1906aa2f021bcc0ed06f20cfc37a8bc086f30de43438c630e1e317c3a4c1591e790de60fa83790d0e3cf4603836b0d5a1aec352815902a2052c3968ba5066a1d2418689ce86f3086c02185b50b76419c8c48b6d06060de44a787d292b7035c0658c5d170e011c75f494f805a1a1c3458c5d08ae035c79648fd8016027a47cc043180e45f40e18fc0914b07045f6482b98ba114462d47d98f761f3e3438c628f77113443f84550f634e3c62d46f5829607022f8c6bb0d4a4d9c19991888bdf060462244bd8c5e187c1bdc4a121510006000836b03ea047c3a4833f0436010c1ba837b0f62301c8be81c3061a0c240fc8ba5188a1e943d587bb097a034c0c18b6c897b1c2c2da85b70eea113411d8c630bde17c451d423b84760b4c6124001867e086c02186ad0d761acc2db86a50f9e1f4c3c887a5097a07fc000800f024613c40cc8191170e2f5c8398c5d01b63cb422686f48f630cfc10d80430b6a16ec1ba837b060646240f89153184a097463180d9059a1efc3d484bd03fe00042f787708deb10d42e2c41518b512f610d833f03f10dbe2db85bb052a0a741098c1886db2a8c0ea897c84cf033406c8b828403238c824887081572cb40c8819316f102a605483e3040226ec13380ab0c621aec47d83e71d4e2952133c6270c62011c02582c6840302ac1f880a8815702ac51540a9815628ac0558c11105626ec10084bd06da229447d85b715861bd42da8abd15921b2c31d872f11fa23fc05588a126ce0b241df80a90d5a1aec2d786a51f32216442b8f750f621a2c34382d705b20b6c3968f7f131223e42f5894f066a27bc3ec816505ca2f4c60085c518162e64133883906de03dc27280d70ee5253e0aa9375203e47c45fe913d067e2ce247cc0a901561aec2da86a51882303c61087d9067e0cd480f8bca914b16d455e84bd159208041b683bf14aa0bac7cc88511d6e0e7412282d7131122862db85bb045a083a1e7cb3317cd080605588a1079e256c1008404879f2294100c20106da0f3c4f748a58bce02a410088a106da20ac05586ad0b6a1a944f788a516762af4608894f0e5a23e45cd494f8bce02a405586ad0b6a1a9455e8c11129e4dd43964b9ba6ea05fc8b04b3b815202ac35d86a5114a0cd247cc0d9044e179c05480ab0d5a16d42db86a515862af460888f911fa22942f5872d1f6a4dd40a1913c965b2ecc0d28b7c840312f4564820106061b3c39782e506da0efc2da85b715862af452a863b1f320f4c42c88570fb23dd43e390190b8a0c542728a90941f00dc2dd85b9012203fc015495b8c4e18c415f823118b108061cc83030c62228425e836d015202ac30f83e1114a0a340c184050401229631386310b6e3b0c7b448a1905626ea25ec0ab0ec63042118c5b70b7608c4107436d90564de425e836d18851f664f7937d15790db605480ab0d761a943ec8bbd06da407c199436d86da27ba3ecc36d015230bc05586bb0b6a16dc2dd86a500820cfc09c8c15041e084c15a87d91d8608541188b8518460cc462780cf1142283c2f58fb486db02a461788a5015616dc2dd836d12b630541078213056a1f647618079170a308c6018b9f22462ef40d28bd522622da4130808321ed256e0548c2f060602ac2da85bb067e2ef44ad812900f205240f7918092b70c0c0548c2f0b6a16dc2dd85b901fa46048a981ef189e01f42eb8445188d2296024804b165912f605485b512b612f400c80651aca229408e8b9e897b256c25e8fe911f627bc4c483c11762295225ec4bd1591256e41580a90d7616d42dd86a506620ccc4dd8b3b16563fa4564895b24712cee0558c1101521a94356861f0e5a4dd43a180a90d761a941998a910c5e187c564856912b612a45384b39976e2f2c2eb8bc2966745145f1482b852a02ac2db882b0b6e16ec05582950426102460b4b2d977a0cfc60a4ae780f601f41c648bd97362eba054c8bd01512b662da85b9253610ba4a8c61f215908fe4e28c64837b25645f740a9959202a49ba80a90b6e3bbc9bc80a9015625b40de8c1f12a208fc4e2894d88d6453a11fc453008a02ac4b681bd047e3dfc05486270c5e1aec2da861f0b721a9425d868d0472453c03d838d085e122c253894d1d8e25624a6c1450b5a036c4a68f58938b31cc2eb8c1c92b32f8c2eb8bfa92a32544054803b229e11ac63285a726ee2cec596495181561ab435c85b700ce))) (q (q (ReplayFast.packedGroup 6 0x16d48338c07061e17ba02dcbed17ae424c0c98b86802b11c4078401380221e7401780131832010c05c805b184a086404e8bed027a029c14a8299170e4644119809d0026306402d8c250432010c00a802f16da02f4574423380b630940098c19005e010c008879d0172086404e8bed027a029c14c8b87052a3eda078c7290a79029e00a8fb4813b016c61280110f3a004c60c80b91ece18bc30f809d16da05cc9c08938813b027405e85c3014d02f62da85bb04ba09848458c0680b700443ce8013183202e47b3805b170e03c45b6808304662fb404f825d122602f4603423380b62e1c0cf8c511476064c5e0922117ad03c602d8b8701e205ec5eb818103262fb2078c5bb0b6a419c603805b0472004c60c80110f3a1e1c08886270c621aec3528c45066e0c3c8cb825d01e2022c5eb80f7022604f409a8bed17824d5419c82c681e318bc30f84a12525016e008879d0026306405c8787008e03c4603805b17da04f4119803501123c3407982a7188a0b261878112854f18bc30f827d06f508ce0098c1900221e7405c80f1002a016c5f6813d1ece2db4119825d0b8640ba119cc07042e038c11c82e120ca0a5462888f906760d045e0814d24fa1d841fa80a881e3011c11c80111ece16d42dd803922c607b4833830304ba2db4852918b026a2f5c8cd8bc080b700443ce80131832301c02d8b6d017b02f46228265232d02f65b680110f3a004c60c80b91ece05d45eb85c323b1016e0c084bd00b6311205ccc5d0b6a16ec06e80d101ae036c6128b8716da2fb40c09067097a3114603805b84ba465a00ac44d0179004e4b6834f18a20d545e0822f1052189c31882a7002500463138631002225b41178355069e0a9c4148bc118a2004e161819b034e2fb49078bd68023004460c8015178204d43e7802f008603c43b78295019202e40628b868023306400a8bc1026a1f3c017804301e21dbc06480130222016c5b6823300223172119c6bb0b6a16ec06e80db184a2fb411c90670302055c764401180b62db400a80f1178230643d387ed046611c4232847318be316c63184f7217e175c008843a846700d460c8015178204d43e7802f00861e4c078876f02221ab435c86bb0d6616dc352823318be456c20a8c5b21560d046288a3b184a03640678bed170e011c044817322f508ce60c8015178204d43e7802f00861e4c078876f02b6428c0ad80f5026a048c1a08c51147613d461240f18b6e16e422680bd01e208cc6318455110d08ce11e872b26b503c622686ad0d761acc2db86a50466317a02dcc19002a2f0409a87cf008600bc35686bb0d6616dc35280f100b601ec0ad815718be2fb4069876f0467114c8ad85c481e301dc064876f017a03940778b3a817b16d42db843518b9016e00a8b2d178100560098783029a08cc628836f0592309405e801516da03c45c382ab0182007c09440158f0608cc628836f0592309400a844d00e202f411c814d00260e3493e80491832010c3d3802f0b6a16ec8338c070386085c0fd933b18c6175c62d846708ca317c62e814100b61dba078c783046631441b782c9184a0054226814d002649f460c8043005e032c097853118be05041934015817a08e400a40bd8b6e16e403b80e301e203a45c38c5d16da02f42578886859305340098c19008600bc31386310b6e16e41648219072a0b04094801f08d21d6c03b80e101ca11145f68c5d18b604f48b2475b829a004c318862705920e54160880b025111a606480c2872b0e5406480d5019e2db48b88b86872b306410c814d008600bc1ca84690eb61dbc09e88a48eb71eec3938c6288d308cc62880131832010c01785b50b6e11a43b7844d0f760ca463144698c62050462f91b308023f141c74395829a004c03a8395183200bc3938c630f76273c0a0872918bd0dbe0a680131832010c01785b50b6e0a541b78c2504320a645c38129003e030403b80c901c203945f68c5d027a1dbc21ac45d08ae317c395832886df08cc628801306de08cc62882390ec22cda1b7c295081108ce0a68013183208cc1b78297170e30940718435015208e414a83e3251e0e341e683f2886b1d8493e423398321ef41198c25043210d462e80dd05a510d660c8233184a086431383e3029a004c021802f0d5a1a1463187bb086a1d6c234876f019213d606c88a488d3050462f8729071e25443b244358f761e9c3f685b9213e316c2eb90bf0022477a193c7cf0edd08ce11c814d00263064021802f0d0e1f64631838d146a087462f81410ede016c3458c5c83ff16dc2dc82c480b71aec2da85bb0d4a036c06b8bed16da419c763401398321e9c35686270b6a16ec19d843506a2004c3ad805b18c608740ff81f90386301c8d1823503da3fa43b241ff98a21ab4313875b07ee02a202dcc6118a21ab43138c190d7218c42da85b70e4e1a14194868718ba11a423a8c25057e316c2878c5f052e13d425689bc80270d44628833b0f4e16d42db801300b604f40a08bed18be42748dd8c5b003e07fc631872b08ea0ca20ffd1e90bae2e1c0ff80e12129004e1a88c5106761e9c01785b50b7608cc3e7801318c61eec4e783270386301c01c9163046a07b419083cd188a256c5c380cf019620aa4adc0490b6e16e48cd8bd70736293c2eb8c5b0a16112a193d0d103f22e1c14a80c4802708cc1a88c51029a) (ReplayFast.packedGroup 6 0x228202dc011186e16d42dd8303061a0c2c6038c45050607c2007c009178203d40008c5d002230dc09f81110c4e187c06b800b02260c0c1868c070be2454c346400b81ea010462e8011186e04fc01785b70b721e143c587911e5a113422b845118b6111c278812306760cfc1188c188013000462e8011186e04fc01780490012002c3c5805b001e2e1c01f876f1ece0174603830d04da044c5eb80f3010202762dd85b9006a267202ec00118ba016c0178009002230dc09f800f170e00fc3b78f6700161e2c02485bb0b7200e402e8303022603cc07b802b17ae022c040cb6d0b8647e202ec011022217c4612803f186e04fc01785b50b763bb40f88c1904ba451a007c00118ba016c005878b001201240088c37027e00bc2da85bb00ba30940078c070072466c5eb80f702260c0c1858eed22a607c46228c1918c6097414189cf16da3d9c009400f80161e2c02e8c250002317402d80090092004461b813f005e0c34136811317ae0014007919b0ede00d43ce8b6d04c2075a02ec049002230dc09f81110be2301c186826d02262f5c079919b00da48ac9b4812880b7004461b813f0192037406880d701b630945c38b6d17da0de40448c1905520302005c00118ba1e8400580dd01a202e46128b871832005611682a91051002e017800118ba00240088c37027e3cb40218c19000a004461b85b500163bb4603830d1121002e08886bb0b6e1a94181833520460cec7614009889a117422887b118bd00060088c37027e044401786bb0b6e1a94005800117ae03dc0048303066a044c2f8878b0f1a30943e087d5002a2e1c01f80cf1e5a1134811837d06761c2c7618c19034a0a645e0823b0f76318a00ac0e500022f5c07b8011186e002418181110d761a9419a800b0b6e408c19d8ec318320cfc5e080150dea2fb200ac00117ae03dc0088c3700120c0c005902302221aec35283350b6e0cec7618c19067e2f04021813f02261e343ea837d0e161e1c3cb85f1184a1e2c01780d9037e3cb40cb844d0a4e318462f814f0a0614ea004c00117ae03dc0088c37001604fc00481130f161f0400a8bed0d16309406c8193170e3d3c14a82d2802b004461b813f01de00541bc8c1911421bd49c44015802a301c0008bd701ee004461b813f0012044c3c5877d184a016c5b682610025016e6128015180e00045eb80f7002230dc09f800902261e343ea878b0f42002c02e805b04be17ba02dc011186e04fc2da85b712d225ac834805b1832318c76a833b0461017600a86310c3e0604145405b802230dc09f85e906f9005607785b50b7607bc03c81c08027021406a809e801300045eb8011186e002c09f8111005e16d42db85bb0b720c341858c07188a17c40f7915303e20a0c612807d18c609745b680d5231602743bd4001802230dc0008bed00120c2c0ba8c4480130044088862f0d76187c2dd85b90d4a00245b68015180e0cd40098c451f2a0994437886b225612a44b389650aba258200ac00117da002400881110c6216d430f85bb0be200540f88175051d005600886bb02221a94199801380020c9a004c00102e62fb2000c001019a03c2000c011186e002c09f85b50b760024181830d0616301c622803903de35940f88eed050601d412e8c1916da004c04f808101063c345c381051fa22f0414a80008027029c3bd400b845208946318689184900260088c37027e00540098c51037e016c3bd87e10f7e0024345801102221aec3528335180e30dc09f8c2501f2002c5b6817b188a097c1e5856512c9002e0178261013e4294436800b00ba1dba07cc6310c3e0a340bd828a8013004408885b50b7617c4612800903e23bb412e914d18320b3414a82991fa22e1a004c011022217c461b813f005e1aec2da85bb0d4a0ccc07c837520461f4c002800901ea3cb40bd8bc10f762db4631809f04ba2caa07cc3ab0072189c31885b706763b0c60c833f178201248cd82c10801016e0088c37027e1f443c4837506fa044c08b833b0a4603d462f91b3178100560088c3716aa16bc3cc8015180e029c181805a814f004461b81110be23094112813f005e16d42db85bb0b72454c0f78c6300fa027685a888680b7004461b81110b5e2d5400a8c070be2309411287990fa21e5c3c3813f005e044c08b837d06ea001407a80fb01f21bac3638771178220dc29287bb108a1c4200ac7990fa21e5c3ce8787027e00bc110830d2452044c1be8375000a003c07d80f90dd61b1c3b881d703b61ddc31f88170b81004e0cf80f080230274612805b17da036409e80a7002600bc2da85b70d0a318c113801117821eec796880d002a317c27485a9164e2c942f4852e802b004c0088bc1029a0052008c01300221e1c3bf84e918be056c00a405b813a309402d801300223d9c0ba8173188a2db413180d504650c9e0ba8bec8467027c04180f1a0e62e1a05ec2ab1fa10276345801280b700447b38bd700b62db405e809d184902f606a80bd231502765158bd700b62db400980111ece463405e868b1849016e5eb809d00b5029e021894f12da306204ec09d184a029c2f780f700221e1c0898303061e458c60340a782ae004c075803500221e740a0813518be2f042388ed71ec2306411a8c070302311412f9196813b004c01a80f700221e1c11c809d0226050409a8c5f178211c47b0409d8b76)) (q (ReplayFast.packedGroup 6 0x4ddc8a7846326ae2ac43b0800b0b2e31ba022c0450086306a07ccb41156503c69a88a86817b036c8ce4091964e17a45924085956207a4500400f98f2469c635400b81f2003c00085b50b722df48f2894d0c4e187c346809126ea2fd45f88bfb008e00ec35685b70b7616e4352801517c6002c06b8b5f011200ac07e8bb3010a2f9c39693890e1e0cfc51e8eef0379021604880470b7216ec01d8bf10016035c5af8089005603f45d9937517ea005407186ad0d7216dc11c8ee508c62fbc0de851509ee2a62005c11117c200545f181c301c602449ba8bf500162fec5f8845f044600c4023803b0b7616e40428b5f011200ac07e8bb302763c3c1a080a597d60aac8c8408597c6010c5e68bfb17e2117c5f08223006216d42dc8085014a1dbc7b391ed085d02965e6808517c64dd45fa814702762f9c5d982391dca118c0de80bd09163bd41818323014a09945f440bd8b6e124c535409197f62fc422f8b9702262d7c06b81bf012204fc0a08be724ea2fd2048c11117c200545f181c300862fec1118031007616d42dc876f1ece02445e680f123b1024600a8be301c6011c048919b17663c3c1a080bd17d5044e5cb811302820522089c0470b7216ec01d8089005603cc5cb8bf117f604445f082230d7616d40eb80dd17ca00545f181c323220a5415580df233620f40ed81130f0a1e9485f812283b72e5c5f08303061e44cc5f48239029a09f41cb876307c1037e5f58be1002a2f8c0e180f30112037c5cb86b90d762ecc087834102f642e45f487850591075e2dc85b5085e2fec0888be1044600c45f8845f03ae1dc43fd848b26ea117c5fa85a70985075e2da8045024744845f74111929a044409185f1037d05269ba8bf4824725342da85bb001606fc8339367031504464a685b50b7608d40f6862f1faa048a041c23d1dc9003e000800f010603e60009327229d02862bd8afe810716dc7778bef095e0282007c0010b6e003c0418eef17dd029e317861f094d020e000894d000216dc7778001014e18bc2da85b908de10ac31886bb0b761a940eb8fd501062e9c595817303024e046048ec7188e0eec08840a783ae052431786b90c621aec2da85b7014e31ac5d380830246122c0b980b303024e042a98bd9188e0eec0ed80f9161e293c1e2899283b72c344c883c514b103e6017845f01a200fc2f684c1026a05045e18c67035a03e463441498b6e3bbc632400f8002003c050894d0292075e0be8082829305244a684330c4e02dc31885b703ae314c0ed81bf045a08fc60e82c7053a26fa116c8a106aa06c45e241db98a62ea40178c7308aa02dc01f8c3b045204fc0ed8c29230e0a6c7da41db98762ea4639803b0d5a1aec2da85b70d4a17c46058335061a27e44fb8895138a17a411689fb0e5a11b47b241d797521aec2db85bb0d4a06fc41a823f03ae30ec2f88c0b066a0c344fc41d78b6e24845d4803b106611b463684e915e506fe313861f0d19057e09a9246829316d42dc91e4814325345f8408786aa25b2007c62f086612ec22880d1007e000430f8087001e020c0b9817d172a048c8228fd50142453a088c30f13aa27f41e28962814300ec2da85bb0b7201a403e846f08da00ac0f68bdf17ba03cc5e7814109d2088c3b940838c5e16d430f85b926c1003e5e6800f01a212ec31785b50c3e16e42538b5f0856020c24980a108da1e045fa87fd0b4e12fa007c03b0c3e16ec2dc86a500b605ec5d98743001e248c89581b303622fdc8f58bea801f016c5d98177172e12ec06885bb0b72003c8958a770abe15842ad877f25ae12fa007c5b50b6e01a4033804b001e24840de87250c09021e31786b902ba154c04381110ab615945784111810e169c35c862f02ba154c25d85b50c3e16ec352811116022c0c7f48ad90e86263c4fa81f103aa2f8460681810621044604385a70b3a18bc25d861f0aae048c2538af50d7218bc0ae8553016e4e0408841238b6a16e4217411181562fd45fb80f98a06164a043c5b50b72021c078c48b085d021e35c862f02ba154c22886310d76021c1df83bb1486057c53b408781a2021c25f87f91ece02840d287fb0f1212ec9ba80f117d22da45de80e70de903c631785b50c3e16e49b0818117ea1f9c0c18b96814f16dc777409d95ee2c8a040c14b20a5016e02481050139003e5f88bf50092013405c8bb316922fba000c001174a016c07e81490102003c05c803726ee029a05cc6ad0d7201240268514801f0204007850300b72f0402d8001174a18bc35c81710aa6027e317861f0d4a027a053c0370c3e3c3408e8e59215a0aba040c001174a47245e080811e6205c402dc05b17d902060008ba50c5e187c352808117da027e0be817f09521d0c157408180022e948e4805b17810176023902680b700045d2819103322f5c0058b86802303f4786400f98c2003c5eb85410c5e1ae42a68001174a16d430f85bb0d4a00447f490ad0e8607c40bf8c0717da167c02d40118c5e187c00884a90d721534157405b968a282c0ea89a4802331840078bd70a8218bc35c854d00022e940be8bed0b3e2a82007c001174a002c5c38c6102e206845f6400b808e283a004c5b70b72498a000c001002230dc0888225044230942f88c068003000462e8011186e04fc0048bc101ea003c5b6805b02261e2c00587a101ba02e46128c192712) (ReplayFast.packedGroup 6 0x26b200ac0151cf612bc73c4015896612c473b40118016000435c86bb0b6a16ec3528011002a2ecc0be817303022e4c0878bbd09da01745bc80cf00aa2ee45e59067176a3b1c2df918480ab005406880cf178a1a245dc40158022002c000841b0c5e1ae431886bb0c3e1a9402a817d02ee060c5e687430aa62fa41dd8057002a2fc425080d1091e2df402e811900b2295c1cd80a480b32fa402c83c3148101664f9855f13e10056008805502fa002c0bb8bcd00ae02ac2dd85b520ce000420d817d0d1230cc35d81770c62060c1dd8be90c3e1a943a185b7002a01740ff81bd0232293c50683c316a5015e008805502ee002c0be86bb0c62060c1dd86b90c5e154c30f86a50e861ab42da85b70b762f9406780dd16fa2fc402e81ff02322fbc02b805922e63bb40f8915306ca0f3c7908959145a28fa02cc61f0d4a1d0c318828b17c22bac4cb405797d218c430f805705162f84575896513420f0c4b940578d5a1aec2da85b722e63bb48a98365079e06f451840558022002c000805502e605ec5cb84ed00ae2f94067909316f9015e0058be9172e0044000841b0d7616d42dd86a520ce015c5f0833701be2df202ac01100161ae435d810f00ba08b435c86bb021e0164008803500aa032431785b50b761a940c093810aa602f406880cf047a11c408890670d12076c7638001083616dc5a382af09163964786804d117a013400080f509da1e3c44b8c47061e3022088c1a517a102f635c862f0aa600049c0805d00aa2ddc5bd80f509da0abc245878f035206fa02cc011006a000431786b90c621aec2da85bb0b721a9402c906700ae0444087823103024e047638553077602f45c68b77170a2dfc275830f112e275c4ff8a0500560f142b080ad015e262a05ec6bb0022016402b81110462060435c862f0aa61a942dd85b520ce3b1c00080d1047a1a2405e8c791756303462685bf061e456211ec1a517b502f62dd80110b6a419c00081d700121a2405e8b9922d62ebc27391fe817b000420d85b509d602f46358c47181213448c240bd81ea02f2118c00b045b02ac5e641118b7616d4833800108361a9400586bb02e605ec5fa8b9717c22df45f4833709d6037e18780d114062fc43448c3280af16ec00885b520ce002c02a805701921ae435d805d021e05cc7e882ab01bd016635c801100161aec02c8be517ea2e5c06780dd01ea2df45f881ff00ba075c5f7810f02c602f627b811080b3004431786b90d7605cc9c08553021e017402c80bd171a13dc11640bd89e203440678c291856002427b8c2680b30164118822d01a2033c61481d7017908b65c18b89045a461a118c6b900b21ab42198515017a033c5bb80f502222e3202ec0350b7616e402e411180aa016400084eb0f1e14ac2ac8b12817b000420d8c2b173a2ffc07a852b1632156c58940118222035400880bd03ae002411e8c27177230ac27b8001083618bc30f84a9046108f634580bc83af1ab435c81d70a2902f6008811101aa032c06b800b0192000435d86a517e22f145c58c2918da005460e8ec518764e2419f81c102a22ea42f8833509d6302c18689cc802302f408880d700162fc40ac8010817b0324000841b0c5e02f211dc001083616fc5fe913d067e2ed2119c62f0c3e12a2118c49509ce2b2a116c00903af11948ad411182222dbc2db85b9089604445b78b5b00162d7c000841b0d5a18bc35d861f0d4a075c5ae817509521d0c157816302ce31520ebc0c9034e06945b58b5703fe2dc406280dd05562d92088c11100162d7c0eb8b57045a2dc406e8b65002a2d8c1188b5916b6000420d86bb0d4a055c0ac85f116ce4e2449b8b61066a0c348c14231801600445af422d80162d7c0eb8b570222015402c80c9045a122c97c8b5b16b203d4000841b126e1e3a116cb5b16b203d4219800108361ab435c921d215e11cc49b8b730a2a2dd427b8b170a59075e0888b5b00162d7c06480d1019e2dc45b281d703821a245ba8b590d5a1aec352807b02ae05648ad85f116ce0cd43968b7314122d820ebc0d116e2002c5af84f109ee2dcc0ac84710a6d04460058b5f02a2004606481c08017034c066800b22f22d5c0088b5b20e606445ae40bd88e246c2008c0d3001604448bc868916ea03345ab801516c607fc5b785d7017a011c8cd8010817b00042da85b70072075c4a940118016034c08880cd16ae00545b191790d122dd40ff8b6f0bae18c435d85b716ba02f45b483bb149e0e6c0088b6a83af16fc5b040bd8016034c08880cd16ae00545b191790d122dd40ff8b6f0bae00042da85b726ce2d842df8ab680230aac7a7400b8222036c0648001083608b405e82a7008e022400a8c49183a002c0088bdb03ae065462940118b7616d48338c0b0002106c317861f22622ea48cb825d094202d2005c0db045a00042dd81110b6a419c60580bd002a30740e18047006a022478680f308360a9c02a80c90f361e843c58011178a08c40054011989200d400882c9175108c602b80c9068242e2116c68b0221076e02588a11ea24e220ebc2ab01810446088909304cd06fe5c4914b171d002e06082ab18a500060009375001505262da85bb22de419c7bf412398f2088c6064045808a021c8af401180920042089c6d30f91002e000894d0015044606c80d316c9002e005915511c2000400591550076))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac03780710ec623b437282a9111e0e5c0ea80e3117e0f5c1a04005840200ec1df82ab019208f43b182b904ba00140368037007201bc7bc88e3072e0754702830b1a810ae601d83bf055608f4447403b814a00ec47940e385ce184201dc2b9022a080412186610e62191c064825d000a00d401c803b1ef2223c471863f03aa038c6468e0708f212347c442b985560aa61ee823c8403029415488f30c8e0ae410088708573045412383ed0552029415c88f3047a00dc01a888f11da0b9c372931910c23a7c1d2815d03190ae6052876311e50aa605282a911e50aae05288f285530f7c438423d8ec608f2088c3ed022108068c7824d117d06fe33292cc8223091c34940a5814a04420afc3ed107504560028880814b02942b49267119102962af88d6800b3e1405280051f0604440df88711156045415488f302be1bc478141158da21b3447180c911e5001608880a5007200ec4478f85000a238c06486d90baa193c08a88f2800b001415488f2800b21c40ea85bd0b6204440df806d00d601bc03883c71f32216442b88511eea1f1c74982011d32179c15c88ab000a42cc15542b98daa1cc437882e50eee139418a42a98ec602920afcf91117d02f6020815e814b044416681bf014a23b4361806d00d601bc03882b9000a02f42ef88511d264af415485e72166247a154c1bf014a23b415c86e5017a215c40d88591eea0b3436182a9254e139c38842b9814a0aa40df88ed06220ae44538a1110a23a4c45882a712590ae618882cd0552029447682530572222475288590ad23dd445782ed117616dc3368ecf0abe22d2188c1bf11da076419c80a511da06fc37282cd0b621cc4154888f1d4a0f1c1b882e526150b3615481bf014a23b436186e50e6201b401d806f059a0dbc42b881b06f20e4c1888931117222641b883c706261c52188c03900760c9c18843138f8e0dc417284e1062613ac61a432786de215c40d80a511da1b0c0df86e50bce1c4c1668327111e0de616688ed007200ec15c83790c8a268a1bcc93111720cf4463436f814a0aa432088ed0d861d041df823d014a0aa4752888e862319142e842cd837e01b4035806f00e2001405e88511d263cd416692db11d10b3647681bf00de01b40358071000a02f44288e93257a247205ec0a50552190447686c30e820efc7dd80bd05990aa67c28870822b15a446440a591e604540528870822b23cc18888c906f2235c32981bf0622045447686e506de1b4c31f85b1006a00ec154824505ce12a423c873100da01ac037807111a22334267865f101d0aa6188811511da0dbc154806f00da0c0c1cb81d500d601c41a0c34111a10aa615488be86df0dbc486929b113d0de6329803500763a8a1b7c36f047a223a1b7c8c906de4a6c1eb888c86df01b4035806f00e2223c46881bf06f21b7c3ef836b06dd0de60ec82ef11550dbe36281bf0dca01b4035806f00e2001478d871510863a4c95e88cc868301b401b803900e214f478d8d451c320c2c7074339857222fa193c37111550c46088856326a10b367528741078a2232164c2c31dee0af2163d049102a13ca15cc2f10dbd0aae79a88e885530f5c47942a78af64af213ec5b11ed509b61318e0884cf06b40d28d84847f339c0d48cb4847b02f434e42319b9e0c3c6ef41db9b6e41646be41bf837e23ec08888df0eba076a0dfc1bf11f508b62ba8e8084171c0484041bf91da04443af81be83b7159447941bf91e6159449641158192238a088c07100da01bc03588d081c716c43b587ad1f41014682483c10f5d0016002807f1dfa014206fc70904d60bbc41f40c98dba2a5a052c3df014902f613582ef263902961248655231d01462b5903311f500162b5903300a2249c2b5903300a20012029c04b008e18d431582c680a301442c6858f122d014602680490ad61c2428c84d3009f161c2c78918800b0134024856b0b0a162c4a2893f0e123bfa001c0a50c9202944cf8645017a013c6d680431b1e001405286451dc2362c0018c87092221d448482610b7e365433e8db0809f010c6c78005014a19147708d8b0006321c4cf84650d0619ec4c68d951b6236a413085bf10f5001632580a48007000c01f9191198d000e001804f190d000e001825d01be032419d803f198e010c6c782a91b2a001402882611b162b3418183210656365c8118d2e809f000c12e80df007e331c052804f00a60144854849d0302060c24f8dad1b0a34bc6d485ab09da045206fcd9f0086363c01f8cc70552365400180a5007e331c0218d8f04ba097c1318d8b190e3b8432790a8800700fc66380431b1e0aa46ca82950006014487b9093190d03260218d8f01923b0c6c5803f198e0aa46ca8295014a188c001804f00a22f245e393150c9242a4643826121e903260218d8f007e331c1548d95014a188c4cf8bc9178e176c6d893150c92191477090a91b16321c130887b0b7e02f66d484631319029601f8cc70086363c4cf8bc9178e029407180e5017a0ac415c8637237a1a3205ec03f198e029407280e300ea010c6c7899f019202f410840c9807e331c05280e501c601d403b80431b1e267c9a7820d017b17742ed868c814b00fc66380431b1e267c5e480a50182008c0108093012a3b8c95f8444814b00fc66380431b1e2f245e3922d0185016677b90350415015e4dd805587de) (q (ReplayFast.packedGroup 6 0x1fbc3c04797a19a441a296c4f701ea14b23c9c1590a6d1e461358ff284cf064c133478f886e20dc4018f008f0b00843c2478d839a083a3c4c6f10dda1bbc51b435f8092012c1af4785803e0c02136cc9904da097c1328c9484db09b464847838b7e2602370c57f0dc115b62bf8af8813b15b404e40a181421e8a3becd73033233523bac07d00f214da04ec09d0dc22d2a2fac5bf08b617d2159c2b31f5218da3b5c2f303d91d9e12383ed074117b624285ec8eb701cc1c646c78d8e4d323a6c6d505ce3f6213ec2e704f91d062fb8f188e670c840f5472b84964842237c46f085b10442164713847208d4144470f81ea45fa375c6e50ae21d1a1d2c3c307490fce1f989ab07d226b2371c04b038a150236fc5b50db21afa369c2ef06611b460aa91da8d8b156c36f86d30da2219c2b886c48dbf1b442b888670d862b02362cf1f0e9a206436246d38da215c443390550ab61d3432f8b108da315c443390550ec63c7c53e44f98a3613e2362d0511f1a28ba361c65b1e7d08ae11592b28d3b023405a4697893602bc2ea46938e3619f2344c5fd134d1a0e11a838c8cfb040c939467b8062010c89b829c800b00148cd4165800a059230cc0051761183e00293768bdf001499d42f5800a0bd22f6c0052231178e00291f08bbf001475745dd800a3c222edc00520bd1756002885c8ba3001434b45cf800a4a822e2c0050f71170e00288dc8b83001495545bd800a440a2d7c005256d161e00292b08b0b001471c4575800a49c22b0c005109905b6002816c8a83001492e452f800a3d02295c005243d14960028f428a1b00147f84259800a0962281c005225513d6002910489e7001483744d5800a1352278c0051d9913860028afa89af001441944d1800a3a3a267c005167d130e0028f2e8983001478844bd800a3c32248c005109103b60028ed680570014015407f800a01fa01ac17102ea124407380ed01de03847d984bd0ec210242029239076200d41608ee10fca3b0a248c76102ea3ecc2028ec5092112fe3b08404897b199c96c409981321222223c73926510a5614a8f4f088d12ce35c86af0d6a1a9c88f43118cca178a0b5c1570621044e31f8112812f025c0b5405587ee0152028c24500a102863a280a0896316ec97f44ad8d8e170221dc3c10875082e2c8820a8847192421142fb85f6135a24ec26b25ed12461358ff8891b09ac7f2448384d6436223ec26b21d10cc61358330866f09ac19b433384d60cca23cc26b0dc5000e020800288e71644995405f84d6017a234c02125d5118e1ec925088af09ac76344558da62072223c3f71e2510ee36987c4886b188c99644158e6611f21e7c64523b90f2e0198ad6878f15fc2be8a80874b1d9c74f82e721a6183c1ce410986d20d84084926086b300140b491051d51013e36b8742803b00742ad85571269007649585651285006e47f801b009e00740348359090210b4987439b833e06c46c0439389da03d409a878e86b3232c470856311a50d0635086a70a29006e470804f00360d641a08895072621843b385671d4a24047f78876872715fc0269047207e3cd449088b31d16220a1a0c35911c2006c027857b0796159444b83410b560e4c03280630b320a9a1a0c8e10af60194031839b0b320d040e08dfc8737006c0278359079623842b288970af60e4e26989031d5a0e4c0ae83ef07863a5a1c9cead02d223121acc01b078e0d6400d804f0726230c48083ef0902484c48a8fef02ba4c1c43b439391c215ec1ac801b009e019403183930b6a134c06f8565074a240c756815d1fde0e6a1d2c3f507de22a21cdc39b0aca23121cdc57b1dbe159443c435991c2013c1cd83cb120215ec1d2806500c60d621e5c01b078f159c47043a58b32134c98f439b809e0e5624081692425006e00d90e311ed006e00d912d11ed006e00d88cf11ee23841eb88c111261b742bd83ef1e3e218474f90e51fd61d8c43e401b919e23dc470857b009e0194031801b072716641acc341054f070419c401b89a6193436e82a710c6206c026801b0092019c44983590a2a1c247f581eb0b9e179c27988ac86b3146c00d80670d920d642f38f07248207aa1bdc6fb0a290d6637290fb0c31013e02380490b2e23fc02783591282246c1b7833906f63c7c4308f170726331c0c89289125d0e4e026804903320df66d584af1b590dee023804906f3067c0cd8cc686df019403181c08683011c024834086b3019403181c1009e233c023804906720d062d58d1f033236b219cc04d008e37f467384af1bf10cd62d38dfc82d7001412b816a854b0a9475a432786b21afa189c26b06690c468b381c0859b038476242b9829a46d41ab8129025e1434866401384c6004a155cfa9018a030c26480930cd2486a154c00523ad0a7610f829723e5035e01680d70ee908f638485970a1d08061af903b06c504560a6928304d60e32071c65501930a2414781c703dd029632285fd245d01c61b1883506c901be00280491ee101b60118483208a44fc2544005814a0012035ccd9053a375a01dccab1a8e0a746a54039833e06c46bc400591e61d7c00240378da640b2002c00511f5005600a8d171a3212b468a403584d63aca002c0a511e60014100806d006e00d401c806f00760efc12f8263047a1d8c642888f072e0c2c647403b8192238c100811500da) (ReplayFast.packedGroup 6 0x220216cc2d905b601fa3b3c2dd05be01fa1d0c7610ec60e8444c8767150e3ba49a58a8e8ecf0e84543889907422a441df8a45151e15fc1f78e9702ba26a443343a18ec60e822c7cea10d850e8643383a115662ad444c83bf14f2163c3b38ee914951d9e1f78e9702ba26a21d0c867113e2264774857f0aca294c45083bf266226a4280815d037e2b0436188611d3e1d9c1d089b904824c4244fc5651591226644c88a5113d22661df8899114a1d8c453c88114b6184c58d48a58ec6015a450c3ef14a5226654887631131227e1eb885491332b242af8aaa912f2b8420f8b4c912b265434647df871201fa31dc63b13011df68cf8ab488ff11fc25345ef8efa067c2f7477da4ca372a23fc47f253d17be0ca8cd485470a8c156863687e706b466f43e5a67a2ac211fc3f307ca17ba110c221047e1df40ce87de8f5b088c11487ad1dda38122e1c6390b85223e0aa853c900f173c1b147338c1e0aba036c0af00d9042635e810884cf3544945422182ba099a0a2c225044104f609e8144842f085c918465188fe201a278c2350e650bd623982f4800b011c00244b9875e13c21fcc705097105b61fc816c8a4b194429245d187b217422e0c73b0b81176e38285da8b0b195c2c2452f8c6a14ba01cccf9007232ec0cd8cd88ae7134c2c8854e81432bfc0508572911b015c42aca85150e156c547405790f2215202ac05700aa0fac52a44fd89fa3ab42cb401d803a24bc4a5855f12810856392923680c3085403043ad8e7a0eb2348c691152122267b185c08fa3050c09b8d968927124c64e848f193d124e24984951cf5187630e8625057d036e5668fd706c1033606d80cd1a3d1f3e3b581f28f031f3c67440d38fa2034a2e5c7810b9618da43bc25110ed221e2a392688823104426e4883827a2b72440ca8f0ab62a121bbcae5156502ae05583768fa303643e847d38cae0a3a146c65704960a3227fc4ff0fa521f613d92ae902b36e440a819303223302426c84d030d21ee0cd819f197921e62b2932490af274c4ef89cb067a27aa3e7c7cf10ae332243bc40104b60be49524875a6ea21ba438c56514c115567d28554839b17947e981cd1d9521be30f862f09411dae199876b065d21b694a8a8e821f1aec35c810e8db71b6c545412d81fa04b2433c86714ce30c4530486790ce2acc435c569150d219e2b18567151d217603480650a6d2166236927690af0674691485185e60c4a426d09303b5203e236841123ed09fe75d92f884df09fc1374061901e018470282231c61212614b829b19ad0a0613882810c6d1c668b3847d250d1c5e3119006850b1874799427384e60a12205c001037a2df45f88bef08162d7a347c7170d1e1c62422c095018d1e764c2896f187a25c21f3c3e70f390a1e14391f4861f188c96043099f3a29fa118c2311a6a34dc1848d3886170c2c1878d57061a385a185c30f06160c246a1430f9c1a353c1878e3c906708d41cb47fd804220ca2e3d1e30b8e1ff241ec19b03323432407c061101d001e24a8006906b00bc018802d19091e86011929683b71e840ed4833804a05ba415c6252685043e08784bc905316e47c3481d834e36d23fdc0410ff5205666881991add1f7e0d08cb28737330c1cd8da089ff03643ef41db83b613fc66581b11ad11f4e3e987de902306440cd819d1b951f4e06e87d28ee302c403f4007800e20440064061844e087c11282151c25003601987710ef612548e0800d00c120463bd90ba901f0854110480da44600aa3fec5bb0d7d085610a91270f59088611082291c15097e2df825f13011fee021803f197108c6118830b061a37423f7c0e10de91f663f787d88ff335c40cd8dc88fdf1fbc0c9819119451fbe69381a5194d1e8627f87a1033e066c65947ed84d60e2439640d381a633640658c888fcf1f9c67147c58f8a3f823f3c39b1bdd1f163e28ca3033a32c23f0c5d7137d1f7e83d907919f51eee2d488108f471eec3d18ca281a7034c0668c7e8f7b04f43de47d9994a34c40cc8d248fab09547d782c08fa7033c671445188a23a0a3e4c04b0f911f4606780d518f91f3e0d081991b611f26295802b038a0cda3e2c1a1033234ba3dec141026a360a0a2c137028a34b23ddc199033e34aa3dcc199033e369a3d8c5bb0c3e1aec814831284c309844c0412ba3ce04aa3d1c19b195918a614b829b195118860a58483025117be1f989ba822f04fc86181168af7194436c8eb08a1f143c2bd859f0b3a2fca2bdc50f17f216ac638450f8a1e1cec39c809d0c4217bc2bd462182b23cf43d845ef8b4e31da287c7a31e7a1cdc39c87650f461ad435593010c6618a431087b10d1a143c2fc85ef1dde400c39d8737055d1ec639c86290c421cdc3b287250d191e8e35a86ab0296056428945738ae62c122bdcc710f4615bc2bd87390e762aaa3d1cc710e761e8c39c8a80864f3bd413583268f5f09ec94947ad8f5a1ebc11382191c4d1ebe3d68e21043a38c23d6c21b04520894712436786ce02d23d3ccdd1b6a06946bd47a19ada36dc0cc8cce8f3b0fc44d644ff89fe06ac0ca81a7196913fe0ed8193032232fa193c4ff064d099e11f82670322065c663423f8f3a099c11f479d999635a40d98dbc8f3713b405e47998c824a8a13ac2750f03071c0f5458181c249b4221443981d611ac85e440b889e102c25785810872))) (q (q (ReplayFast.packedGroup 6 0x297204cc4130131014e243848500a600aa26fc25309bd147624091ae84c309847194145828a1474709821f1c611ade35b88c71be5247613d8db7036a35a2443c13d0f7a34f23d6c5630ab22a12291c26b0b3e447a28ec2270f5913d627a8552821b043444341eb846a07aa088c51d0ac6159c58c85210221147628e8acb0a462b6a48bca9d148e0f0c4f048ad915a2a3a3fcc7f91b7637c40d38d82922b245448b8da3034a343a48bc1a7035633123bcc7791212069c66347cf846e1f3a130cf8b1c2a098464b48c5918a245c6f8491b88d63f6a48cc46b24ed245e4628dbb0356339248accd31b9206c46b8477983562422009c2630ef2004a488c6230c561a32486c0ef1d891ade46386b6921334446e581a51b49240e7398daf034e3732480c82d1dba46ba476c8ed126a23b42b18910912b192444a48fb8dfa167a47cc6a906c923ce177833291db15942b389028b3704ec0a08d2a87f7166c1fd48e99a42064c6e648e39c6e342c14c8e2a918f231c4088d73034635b246bc28508411ebe312862d0d1909ee0d481af1af908c618182310f5e09ec01092348a3b148428e8ad491a31c74391814d239d233695481012229231e0ca81911b490a060c98191197903a607482810d391fe680887f8918b23146e481931a1d23160ca819f19a522fe2d48c74914b34446d281991be51eee73184e91ab51a6e34d84e709d235523d0c431085e01f48db47919abe399a38ac22921691b5e89683db01c51b0614d829719e91ade6de81a71b091aae35586b706c51a8e6778d8b03323752348c6a30d561cb2320c3ed1d7915de2bd81ee8937126c2bb463b8f76376c2d38ddc8b831e243a3425784ae169c2d48dee8b3f09ac873459b8336067c662449b8b36167c6f843b58cd217021bbc46b08ca10621b3c6410c750b3e31b808d268d095e73785ab1be10446576856316690366088825701b21a9430f874306ed099645482ae84bf2ab4543841f14cd095e06c86a50c3e1d0c44081118c1e036606c811102df1d8c07840d981b204443d0869102de1b842ca87ed225a1cdc1328653009e1e4445f8335098a19cc34586850556231c71d8e8700da348416783670936095c73e81f104be387a167cdff031e47240cc8dae84cb1b842ca82cf0fda0cd489687370ec6191c339868b119222fc85690eb04ca39f44bc8981083e25d2167c6ef0fda0e6439f825d25aa093435486c10dae0ed445f83e31bfe1d2c19a88ab10c61a2c1e4881b1c761f8c38a87c1059d0996650826304ca38ec7a38e1e8f43143406c427d8e6a09f23cdc8bf1506148c54d45779be616a4739445b93c615644ed41c78ac629c206cc1c701b205be5498557150503660e3859502221d8c32387370dc222fc6ff88cd0d161a143398e3b1d0e036411385771b5e06446e687a1244605bc07f818f1ace47bc73e845b0f3515de8e487fd0311071e08881c71522158c4628a70838f04443b1931b0d4e235c0ae826b0d4222942bb88bf038e16646ff48a58ec6291c54d8a8313c20fbc2bf86e5143a0b9c45292ed12f63e8c4d841c782224c6c35388d70222071c462c599104d22fe290851d1519071e45f83ef038d22fe52285631481071e0888737225a191c98d826b0aee16a40e388bf080e10143348599066a150434582b304a249aa45fc5ab0b5239bc4649073031e472446841c7838e0f8c9248054838f16642a081c71ce522b64bc83c514890446446850d022117460f080a48b1b094498841c78496101c202866905ae22b491c4111838e22342e88599156a2a5452583ef0b1a044472a8407080a19a416b824924721504456d09324d5044655a8a4b07de2acc4bf86411496044476f89b502ba16f443345d19566292c45e83c512fe2a1c43393511fde22b42cc85d08fbf0e2c3ef48ad87160e24263459da5960cc20e3c88d0a1a071a19ac59d0669071e44688ad0b321fb40e390848fdb231445f41c78a821d9439d82f310ce12047ee81c70d5e43543f6838b098e0f1c19a44c7898e131403f48df80f6425a0e3c7270ce219e42fe83310c6e071c59548c98ce62322461c8c30b5216ac72f45f5844617d246ec24b0055235e2cc854e915b166445648d18b52343c0cc8da2915b22344568866866b233419a8dfe915b1204325873b0a8202cc12588ac8b3b166c2cf859d1bf523362d485ab1d09232633f80eb0d39231e39e824d260923162cd859f1bd5230e6f585a71bd122fe6f685a91cc522f65598a4b0786279245dcce703623612406c673101922e65108c3d149522d6776916d1d8507666088a49143e076455348b3844e087c10c8e028c5318a46a48299195922c6339927e915f008492f80c0915b129c3398636892b000424a848f16e122ae4558b210ab22b52455c5570ac62b8a454c001083602cc11948a78afe0fbc452d0e51d424152155c0e50555227e24c880d8cfe18da1b3c0eb06cd1ff63fe87a1020a203242ac47508e21a3227ec00108b6113c63543a18dca1b249218371202502a64978947083e241a02bc763114a14c41d0914f00ae252c497855f12821d840544057914a14c41d0914f0c1e1d8402b885502ca227c27e800104662bfc0c184ed1759229629883a111021d848a780a99e62183c0bd8063003608cc2644057874202a41df8057114d227e9228ab291333cec90a488190f2) (ReplayFast.packedGroup 6 0x142db85b5014e011604880450ac61564055860f163a17a458f4045800216d42db80450aae02ac307805a8157001430788aa814f01745fd80f700650176342825e801f013402480050fae02e4227800f009616dc487890b008a147c60f405b912e17a456f4045800a16d42db8ad0806703c4002c00506de00ca01ec0010b6a23b40544033807a1a2c02e8005007a03bc2388001083618bc019817d236100ce02e87250066016c002861f009e0112030c0010b6a0182022c6bb0666186400086310b6a187c022828b173e4214030c0f922b22e8202ec03d05d2016e01e890d00090116000841b0d5a1ae435985b50d4a47ec2e3403d8066000420d886f015500ce0028001083618bc30f81810c1e12a4022401180f63cf2004c93d00010016004868b0012032c35d805b017a0cc4489825d0b6a16ec83380050e4a0184025805d009a13f40008033007a012400881370ede3d9c02380a70816125481789070b562dc205ec05b0012032c002872500c2012c02e804d09fa0004019803d0092004409b876f0f0e408405e40f98002300c2df8c4e817b4684026804b00921aec2da85b70be20c4c5cf888b1136227411d8b391882313c3878bae80c30024345805b0c3e013c3078001083621bc157405d80ba08a410e8c1280bb310410d8c208013016c35d80bd0196002419983310002106c2da85bb1152396408c81ed00ce12f2004c0bd0b6a16ec0308009017a000420d82330c62187c02d828b02ee3cc4027805c801302f42da85bb0012018645481f08013016c30f804f0196000420d86a5000a1c940308631051600042da8b9f112622444f689e713be18645a0860f083a2fa45d088810011032e394800480bb220402e40bd80b602ae30f804f10cd01762da89e515662ab418b897e80b7016c002805d0d1621d202ec00500ae21743b1873280b7016c00280570155016e002805b08e2015c42e8537029e1d8c02e87328157016c238901c810f2e5c8508bee80bb000420d823302f63964087405b8c4e187c34687250009002600080330016220a002c00505d2097a002c001083618bc30f8005001205e402781770952219a004c0090002106c317861f09523cc4022c763055d002600281830c621aec1dd8009008a017400291730e4e016c30f804f2109016e00085b517d231346018c4f09ce16a48d240458c62060c8b9861f0d160a2a006ca4b12fe0f145594009800a000420d85b50c3e00240bc886f2286013c0a440098002106c317861f001212948a1849514cd002600280010836187c4378f3103062412002c001129a097c022872701562fd45cb82cf17f61164004805b010e00145af8be316fa2e0410e80cb001900260008bf508b21c2c0eb8bb3001214b45f740ab808a07fc0c7861f008a07fc0278727015608d4454892911da183c13240ab84be1a2c12f804503fe016c0eb86bb066e00240558727017a03e4154861f009e253a154c1690ec20aa207cc61f009e24a445480f911c218620ffc76303fd0aa604e8595117d07fe0bd8001083618bc30f84a903fe23b439941ff800216d40a4c0a90e6503de2d48c78808b062402287270002106c2da85bb03fe3fa427880f7059e30cc54440f78002106c2da800b0b52048c5d58bdd18f2303427680f710fe16fc0a441ff808a3cc444041499266271a022c25f129a1c2c4a881870ec603ac798800b0002106c2db82af168e007472c810f029a021c154814903fe000401980450156307c2738ef092a31c2c4a8800084bf450c12f493d89ce13b45d54929800216d4054860f0c3e05ec482c04f055d097e000841b10de16d412f42358002106c30f85bb046a40a2227c0010b6a2414494841f127902ae227800080bb0e0c08c805d203e02aa05ec0110002106c6278ba118062ef434d8223017925465fa8b9722d22f324a7c6bb066e18c430f828b210925368ca9198859f000420d8c3e83d30a1c1674091956207a404848eb8a2e0362472c8df0f5d214647288ef0bd223aa3ebc06900ce1f5a09bc13717ce04e45d94137826e050c5dd45d984a20b821bac5d914f9096e9a3885104b50b4e11282d31eda0dd24a1c73b1da521162cb89a90b312076422863689bf1cf426f86810c6d06460c88943103a35ea4a5c67504dd1ee668987b91be9251e3549125159d25166b581991999250e0cd81951ad506466f38d990322370a227c44f08b2319a49ccd05126b36640d28dc288bf4c2428e445188be117422848998cce165a418c70906c9201e76d8444852f0a5c44c47838e12201a109cac513da0dc451441cb83964ba2108c21310620842136ce651c36396c1368782852f0a5c49c47bd9c5238cc14c8d048e0b1c241004583a0fe24d42c145138a22144c3828444827b04f43de44f38a22013427948878d421a9c28947bd8f7a221c09d8d26927f14cc298807e807f010401f8cbc92730a6c6784931926238fa38bcfe90e2d24de1178ef6926b168c2d08de8926335641868e188e2f093432a82850e2e18da44cce2319ed1d6e03a875a8cf7050469440c98cae03222ffc2190cf5160e73085ad1bd90fb61f688990b05109e36c85ff084d24be4ef8a8d06e2286a496c36906c62b4c076492793c6287c1b88aa692472a0c50e8a9a92430bbc189491f94c20cf450b48c7829a433a436c86d15891b2e88586cd0d96)) (q (ReplayFast.packedGroup 6 0x2cc7f785cb099d170e2e183c3117a17c62b28a448bdf092c91c86692126177e32582d72476071414545cb8cee0a122e1c8bd13da16fe2b289de8a6b14d44f645bb8176198c14f9193054116e63ee88650c290d766fb8d19033236a2193c35d064e47221cdc7e7107a0e6a283ca49114e25f20c6c18923aa06320ebc1d70a0e40122bbc3970aee07aa2dbc453109d16d60a986828b4b13a4543459fa3223ea411990a886fb0df4663458d960e162c59e452f94e6155c53b447f8b5a392a0f0c5a50b46391a008c3d30a5e093441081e10cae3c8c2c680110d163c8a008c0b3031e004423f458d87a63c8c126882103c202cc8dc868b0955157e17f81611f8d14be1e9852f0166093484688251e4619dc7ea45358abe277a275c0151ac613ac903452d80ae4b721dcc6ff0bc9075e0eb8f6e8263075c09843919f8e0e441dc4529908a444a0dcc24707d606e43ca8f7a8a4b1bec16745238bee3ddc566920089fb415483e8862897304c408384b8892b3f8c24a44f58dca41548358f1c89e719942fb90f885f70bcc17d42378ece192c12683d324960a3c11b8770867b0cf44d7424f849e2372035c84900d513c63548360814f3f6c36f40458d6e029c02244978ada125a26fc26b20e912f636d8abe8973407c87f8332895308cc7d48f4c867b26b44d5833d136d0bee0ef833081fb00ac27980fd05f51296520891f14d90aee7a782bb0565125e99f8a9e800300044a1449580022072247c0011295123600084de88fb000446340e9800203a2238c0012399116600088d088af000447d444f8002148a223c0010b191076000931088370004406440b8002167a1f9c00122290fb600088cc83d300040f443e5800223221e5c0010ff90a8e00082a2878b000444f43ad80020eb2137c00104dd0eee00085ca8727000438c428780020a1a139c00104e50c9e000832682570004095437580021f52159c00105650d7e000879686af000434e4353800219f219fc0010d25045600081148573000415c42a580020a9219bc00125e90aae00082aa863700041ab43178002111a06fc00101bd0c16000885e85d300042ef42cf800220fa154c001250509ee0008f2484cb0004182425f80023b4211dc001244508d60008ece8467000498a4229800248b210fc00109190236000808c8437000485341ff80020c6a0f8c00106a5023e000808e83af000486641bd800211f20d5c001209505fe00084b882070004081416d80023b620b2c0010c6d052600086be826f231441787f882470dd450c4117826204bc00f80730185043e0118029090a1242084d28710163f3207cc02f0f8503de67f8cf3067e32fa079c6450d19032e3e48ff4817b030c11040b981724a340d0819d198902e67fb8dfe8157001c70a40a986b648ec20340458d6e011448e88111ad9029e0d1891c813f027c05381af034606dc66540a7813e17bc6de81ab19cd027e04f80a707e636da053c1970342333a04fc5ef1be502461f78a44810f0d7c3c140858cc20fb2033c15d0ef1018627a885280bb1af42e140058d5e001202dc73b0a4901160cb827a807b15e429a40338d5e042200ec6a7101d003e24b8918801744a44444009844a045a003c0310be9001626d816c80030014003806900ca14f4003800b0002106c31785b50c3e1a9400e8743270205fc0ba84a900123cc400780a90ab224aa00ec0070016000420d803d003a08cc0b98f30800f002c0038159000a4d4c01980070016189c30f87490d1900ce005805b000f002c0028001083618bc2da861f0b76183c030800900ba019c0428fe9215a4e0434581f1095201140198c79181e30b45ba88ab08b214a406a821f000d0216030805d0012183c00580050002106c31785b50c3e16dc2dc82af168e122c1198173100e021404880b9015502160008c79175e2f7c6358141237d019e000841b10de0114030805d18f231cc2d3803280c3183c00580010836027a02ec00b0002106c317861f001201749c0868509521254530405d8012183c00580050002106c35d85b50b760abc132886f04662cac492818108ae2e7c0428a050ab627fa02dc159000a48da025c14b21b5004e06a801280170014000841b0b6a16dc2dd800b00ce012c02687d700b606f45fd894912aa45840f68fe912ae159c454890a80b7002c00285b50b6e2144002800b0fae01240238bcb03322e42005c0050002106c2da861f0b76002c02e886f08e222a44478061201614f45cb805b2052056c2768bfb0f6245848998a0280c30174000841b1cb222a4005886f08e208cc24580050c3e16ec3528087201614f42f3902902b6053c3d8810f02ca05ec3a18b9f210a0182043c0050002402c29e805b029e2ebc5e5819d072631ec8a58c6a80bb0174022c0050b6a16dc022405d8016001488d900b00b62fec02e87cb18e501760028001091e16ac1f2405b800a228a005c0050002106c2da861f0b6e1a94053809100b608cc00585650aae00248988f3100ba060c3a1405d800a16d42db8b51168e17a45a7400b8002106c02d8233091600142db85b5014e02448a1805d0c3e16ec2dc86a5098a111405e8fe90e8642b472c818303e212f44a680f3010e002c2d48c6702460f2a043c087000102f600285b70b6a029c04880ab0c1e2d1c05cc5e91eba2cc2055c005166a2ca43078b2080b7) (ReplayFast.packedGroup 6 0x38e2d5830b08b502660aa815b00f61d8c7ff911b0ebe0f7c0c780b309921d8c28b80ad056602cc384900b0caa1cdc34682d701d202642038705010e110490240998c860e4404c82d4810703243b183df0caa1d7c34380830a2e402c10a814f0e12056c0a580e30dad052e12582f9256a0a2a071c0ad01661d8c28b870920160acc071814b0d523faa16ac5970a31052e3b183df0caa1cdc0a483650dba017c79590eb21621062071c2b30e121cdc25682e9010e00ac1b286dd0abe3cac8ab8e8b080d020e1ed86870ebe03243b1814b01060b5419483df248213848fd817301c50b563b183df05aa0d0427091fb0dae47ec3b183df0162070492092d500f61a84354929d0c090d063b183298e120f7c96a92410d524b7c1a040838d0a1d7c04142d5a5f60e42041c76302d62b4c8b3808305aa165c19a42d587be19547f586a10d4e1b740c4833509c20ca40b180010a2a1104127414b8ec6471c34386850ebe03243b183df0caa052c3218feb1fde1a8435386a90dba3e8c875840706c23bb479590b1051610642a9824b0671052e77a83df0caa1cdc16a83cb09fe052c0c644ff8e6e195477a82d507960f7c0c440498092378c6f085a11bc90b5634386850ebe03241ef825d0e7e1cdc1cc92fb072200449258717232205cc2e488c30c7613fc16a8d4d0a072a141e4c55914c10b5611283c905aa1f043f140c981920f6c1ef82d70cd240c485892390492424c16092411dd912968d48fea819314343a2876307be1024252929b016644bc91980110d421a9c11f85031fde495c7568827098a1a2c89081630b32032403c8f9a8a070e3c2cb80a11c8624bc2ab8926894b14343a28409242e14343a28763094a158c281450d8ec61d7c608440b8e12102a281ca1b148a30f45464207840e15d2095c14f0255097e08192e4802f005c12f4011802e0042127c017049d03f600b80fc846f005c11b410f802e043a270c01711d5135e00b893e80c3005c03043b5802e0ed226ac0171f79134600b87de81b3005c06c44c7802e131a1e5c01707950b6600b82d8899f005c3b3405d802e0172005c0170015130e00b8696812f005c04b4359802e0d62041c0170105130600b85ec85d3005c17444bb802e177225bc0170ba912b600b85ce886b005c21a4491802e171223fc0170b7911ee00b85ae88e7005c2c34437802e16121f8c0170ac1001600b800486fb005c2a0405b802e016a1b7c0170a19096600b82588673005c28142b3802e13520bfc01702fd0a7e00b84e083c3005c26b4199802e134203fc017098501a600b84c080cb005c248402b802e00aa031c01700fd0136324823524de0592024c1e108fe3922023c79b0171006e0d88d728033199c0b2401780c6013400d80650032005c023804921b6234c034811d0fb206240c384ed07be47f440a406391c2018c47b4069803619fc856404d86de2384032801911a615942b1855711ee232c46d929b02d2224c08e88c1009a0efc1e0818f016621ca026c8e10aae236c0b488c1009a0fbc2b288f70ac6232c94d889305ce01a42b5815d073e3cec3b1886920aa23ba034c04d11c2018c47b88d30ac6155c46588db2536209c998816911260efc46a88c107de1d32026c8ff0ec203c402680638aca234a026c75f11ed006e00d804d053e019403181c10b221d6403487610a76238412b804700920664153c5a707f50a7e153829e81ef02ec1f880f6854f236c2ad88e0853f0a7c47b419980ca018c023804903820e6a026c8cf00360acc21b80470afa066468f857d00ca018c026804703820ce42d6847a8333011c026804906fa01940318199054d10de961804d008e01244a0894908e624ec21b858b06fa346c09080bb116e40cc44242b3856615bc47042b38036013402382b308f74c0c90342b3853e006c159804d0092146c28888d485672384961804d008e156c4ab8437260639fc2d3920685430fbc967429f853e1d7c47f429f8e8a006a0d0c18b0bf6063a0cecce10342067466042958bee39120e6c6ff0399097e135852b029106ee36a92d0801f003c45e41b984fa218a013c6670469004e330874e801f004c0ae860f097617d42e189ed05ce23d447888f7210a09741df8a7f004e15f453792570166097c2e589b900b608d412383eb0cc602ec75e81b91576092c3ee81bb0a822a3c0078f750f6e1fcc2dd8ac5096e183425640138c1e170c842864b077e1cec0098249095219a491c82d705160acc21c923b1dda1734436932f0ec9004e30783bf210a170c47b85f5099e237c86d8a6f14fe15f44f682e711ea23c439a89b91e9e091c1f586190cc602ec804847b0fee1fcc55d876910ca0a7c150821900260a543b08ac50ae6237c842825d122e47142908ce5190606ec8ae844d22750a564dc866313b2101c3a786c3052a076c48b8ac10a1645b2013c5f50b8627b41739085077e17bc53f400f8b8627b454786d50ad6183c2fa82e711ee1cd484283bf0e76003c11989b907d6187c2c88027122e20b40ae84cd037e3af494c8ac08c3f17d42e190850e76183c0078233137227b417389d90c3e057499086408c3f421430785c311ee0efc013c46b099e237c21c842921b6009c92745ef91ee1cec0ae81630c3226e411985ef0869186680483eb0fe23a7c75e460fa10a3fbc43345f58b86294a267c4810cae)))) (q (q (ReplayFast.packedGroup 6 0x210c749905507de047c4b841d980a201d437286c70225047e2bf86e51096210c7ba8e932486410c82a8f35142a26b452780a121664aec9794113948a229c4bc40a18afe415479a83ef00aa4b6c52740518e160c0c050864307ae44b402840a18a7e155c08f405187a22a8c553805114922a843af8aab0dca02840898a930dc214840ec86c9100241220ecc6e50bd20f2455289b30cca1c1c330874710c6182c08f41138dca2a8408f80fb0bce17a41e48aa513660fe453b40fb96164122050caa70ebe2aac55181d5071e249c50f89c9154a03ec05085e7058d028654986652036028477685971c2103ee5508521074101461e8825d15422a8c1b6875f0c7e16c455386c911b20f0412282e70e6a0e640ec8aab07961b941e4904900a211540898817103e3dd411283730eee1ecc42580fb04d23c7438885270ee50f262f385e907910f4603a897c87971b941e082e70c2226ca1ddc3bb0661081688090ef040a15d21e4d0b315490f1e5638e91153d01968e48186803f009400f821b00c90f161f58a1487771af417c810b09210e06070920f0aa9048e0918a7286631c2416743198e0249640ad429785e63fd40ef8331045e137a033c2970f79006e03382cb003633520c9c19319b6065c6814193832606b46f240d189060fc2066c0cd1bfa0344673429984d60c640a44031853200c21bfc17901b103fe07f808e86eb121c01543298ce219e40b2415582aa0362031c37f0702018a161c00503550ace3ac921323d50a6e2d385a4845309541ba8229058506de17c8c4a836b0acc0da81b7035e32ca053c0a70861035606a8f2300ea4a14157421d82ae1a0a06ac17301a9070e37c8ec281ab093419487d306de0aba00cc7390031028e06a829b21e6028a06bc21d0386035a1cbc44b26710dde2a383391fce0be40a4436394f6368a035c06b0b521b0467e436185423a8434c43578bca47842f040cf86ae033c649435799ee0354640434189b21062121c73b0485056e39d815a839b19ac0e6433f8ce60f1213bc62504ed0ca639e871686370664420430b886e0042136c28904d90986144826085a3117c973400b8e76002a0f9c3bb03e5088e390833e842f356c2768e5a83f71a842784043a392407c2058ef48063070c01882190086033c11187bf0f861e7c3d482170bd607ea111c223019e0a6416842778c5a09dc1ab42dd9ac234cc0d38d2e85ab1e8c69d42cb92120ace15981ad035232fa159cccf036635b2148c73d0d561df2142cab507ee0fbc1fa89b51496415c510427188e21002121c4d321fa0ae428a423d89d21dfa118c4db0055085620f8a6283f30b5c1248d9282df496c54840d783f21eac06b416b87a6492a08fc11f04d60f4498d411f8ebe2a441eb816b1f762a1c3b1875f150a15c451989df151a286c1fa904707421b14431851b0f36165c53987f50f9a197c30b811f110e14449198433096a29820b5c9af0ebe2a441eb8a870ec601d43238a850cc22a344bc86eb04861d0c43286dd151216c431f841514e503ce2fe80f282b7134c31c8016829717c452541278aba2a1a092c3ef14a103a65038a5515022b0c4f78a91158e2a7c24b873505ce147c26685b30de61e3a071c6a1241503260ed809f236a0c6a04cc24b1afd021e0f081848107155c1e4407582de032403a86750cca19a4333876307be489c1158083010e3fac38486690cce1a9c354883106d20b2c20386431131021e3b183df07b64b54270816b0d4223e2041c3df050a02c4333876301061bd4270408387be0a140588125038219a433292270456424c3168f210cce1d8c1ed92d5248219cc77a86a90f4220cc3848361080e190c0508597066a14bc282809880eb03243b183df0caa1cdc0418075010e1c24093812501c6012c1ed92d524821d7c34593531dea1a9c354814b016602c42cf80e904960a2c0ee81c5072e018c1b084650152190c11e40e9899201f40f780e882970f7c0c740e985120a2c85880b1015a092c127806305660dda071c125024e195439b875f0d1a0b5c79e84cf01c646ec285850908ee102c77a83df0caa1cdc920818f0166103c07440e3824a3cf475a83db066a3bd4282846d01c6190c1e3840700aa39c42d58df281c70f7c1ed8335034202cc050852f0133358c00a84ed0a05021e03a80830caa021c346863d0ebe1d8c1ef84e0810f01d43b183df0ebe012c2704075810603243b1875f01c6021c03e807505ba132494840878192020c04380991fd602c4071875f0ec60f7c32a86a10d5209ac10a815b06c624b40a591ab09c206244438597000209c447242158ebe1d8c1ef864307aa4bec1c8817309c247ac443415b81c61d7c3b183df0caa1cdc203824905ae0a2c948859f0bbe129204cc0c90ebe1d8c1ef92390131052e843890d252102661ef865507b64b5492086a10d5202641b18365080e3bb47c7409982d60262071c75f0ec60f7c94d80b324664bf400886a10d52101c1b1816b0e2602668d5818e810f1d8c043853d26a611b47ab876301320f6c7e540998caa1d8c043853d10aa0b5c8058517087e4d4c3848fff0ebe0f7c38284070c86157c12682f706ca01c40e286d30522047407140878ec6145c3848fff0ebe0f7c32a849d02b6055404c80290042092c17c814b010e0d9416b868b038a101c41082910c86038e071823108b5) (q (ReplayFast.packedGroup 6 0x1994060821d0b6a3b0c037803f027a354c03380f881cb00dc3b08403001e1ca411f8e53003e39440468ae70eb61cec3858fc30cea1a0426a81e1251e05340b28d531bce366421a80f50b5a17448708afd1c9902363ad801f0e4e1ebc11c80e5011a092c2ec40e5806e007c39387af1f86053457381e1001e1d8439d871d0e46086c07284030321039631a862505460642046c2390eb61cec18083f309b2093c015825505c1007e394801f0ec2243406c401f81ca1d6c33f873b0ce604740b2801f0ec21c8c29281cf035e04040468293020e05b41d989a907c9041e7b98301080a34140858107126906be0d784c8820324343ad8101099106be01b84d31fda003a080c1cf09a63fb4180810102160612072c037003e1a2c3b0873b0e3a1c8c3948727070a0a7c07580e5035e149412184d304ca0d2c1a4800f1f2e0af477780550b9a171c13041af803e0a7c07787610e52036208ec01f0ec21c8c3948481090a121c26480ef0eb612b403ec33101b1007e391871d0ec21ca423282430b3200dc394807b098a11ac2e68465037e01f4339868b0e4e007c567910f1dda15dc337802504960474007832d26661a6c8c88a8714c206bc72e88e30ace27020d7c0372132159c2c4401f8ec21ca4391871d00ee01ec2328243003e070406c401f806e01ec03e838d0e7611ac232868b0e3a1c8c0d7801f07c23c9c0b482f7035609641a7841b03a2077a00fc73b061e364c00f8341049d06be03d807d071a1cec2628077030209dc0bd837d00ba22bc0e8834f013d068e01b828904da4ab484241978d1a03cc3248396832b06540cb81a3035e36d20cbcde7032e370a0cace551b8e06546f64207806e1d92038c38300e20f6447941df882e136c1ba40718706081c195849d03be079432582ef04123aec29b85e3037e472437e910d06ca01c411582b710a908261c182070656120c24e87610dfa192c177826b0e5a03643008687046e441c0be910d206e101a0aac15102a9081e1c183d90da5076601b8ab283af00dc55441d385f24ad20e3cf4f1f520a4c0e382550e76106a0e3cf4f1f520a4c2cb82550cfe006207fc18b031e043407f41bb8cea1a0411d41b78e72088404f84b30ea6113a0b7c0371159044e01b8a9c81073a543964075806e219a028c35b0251013e1a8814d055100de0278037154201d494d8112806f014401b89df009e155c4f1405180a24a6c0414051a536013c0284075806e2792027c04f006e42444f289db0ac6277a027c075006e4a6c4f289dd0afa013c4f5864302de209c9198eab225a1a8442b89df02c6059c4f381bb0b2206dc27a85e70bd227a43329205040e17820ddc75f0b3101d601b929b02de120403a895f13ca190c4e9804f13d627742be83bf03761d7c0db41bb8e8a4154909886102ba3a7c34c404f8c86120432980370eba013c90983bf02ba01d41ee895f13ba274c1b081b68373121c24282e882df424401b86430ebe05bc0db40538c6a18ac24384850c3612b402984db029106de01b89ee82ff1ac438f833282df0fbc4e941278b220c62092c26b079a05fc9294113824e299a07dcf3b10d20a8453c40378ec61d7c03a80370606049455f80fb144e1c1c2798ab9006e289c55f8ac7022615ac03a898502de0b9c1e083ef010a284c96289b682df00dc089816f14a103ee01b8ac7022615ac03a898515620fd440c88611d3e150c528864301f62a9a092c037158e044c2b58075130a04940b7c6430b2d049652881250b1e150a08fc3e9247e3a8440c4113806e2ac4089811f266205ba08fc0371536044c558811f222605be53685631519047e01b8a7d00ea2614089864314a209141e082e702ba0e8c79d88691e161d7c5634113806e2a9c01b8ab101f7155c54640e987360a9c12b40378e1600dc07840a183ae0eec8e540518f5a299201bc75f006e190c028816f155500de03a80511522155c555805115220284028898914aa0f041738735048a1b240ae816702c60e8c3ee87db006e2b0c07484cb207900de52a82e7131209141e083a30fb6206c3e387dd1eea3c6c27d83030e0e03ec2798abd142610ec01b8e990e1a139413e40fb89f61c1c38583e300aa42cc104866d0bce1a3c1e3836b036e176a074c81b1eea0b9c39a84fb0e6e2b0c2d986e703760bb478e8a9f157a179c36e8fb115020ba4777865d0ca2266453840a180a22a4452a80fb014201541f184fb0e160c0c2698033041203a207dca9101421a9c26586af09a62a7c37482e70d92262487287db0e6a40f4561830304fa148c55e40a19d5a071a028c6c90dca15fc0ec837100a201d407d83bf01420b9c45383ef0c2625f482a869f10c2132c74f839f02ba3ab44ba8563022502860ec805100ea25c408f8371142a03ec1df86e50e621b2418181130aae3c7428385e70372193436e80a11e0e218c0e98acd0f8e4c5c52785b3044a291c19882e31072138c18a422589de0c1c0dd41b98bce28542bf8225149a291c2f48a4f21661c1c13440fb8afe1b94089931b225a1a8411281b9142a291c4b88a4d01f617a42f38a4f216609a602a84fc837315fc37288a707de25ec4c09055099a06e2112c57f0dca1c2c11288a707de1e744c0897709ea17a42f3898321660fe44ae42258dca28544b88a4d148603ec2f485e7149e42cc1fc89ac83b315fc03a805103b2) (ReplayFast.packedGroup 6 0x28e2046c0371371022601b89c2810f00dc529407f806e2c3a030c03714fd015601b8ac8809f00dc1f04041806e27b201cc037168500be01b8a8e803f00dc23c4015806e26e42b289ae800b007c38e8723002a00140178547075900be0028015005e00c63ac8060805f1c8c0028015003e1c7401783a7059e1662017c0610029001600a801f0e761c8c01783ab074e013c1f98031000a0882018c01524aa007c1e987230e3a1cec01783a7059e0fcc1d5810f07521ca4393815706fa154404386230c560b0c1a7935503a249e48878eb1014e246c0cb40058aa2121c06380c3000a1d6a017cf27002b00dc00f873b0e3a1c8c1f08089070e0e1400a802f06fa0084863824b07e60b3c22c80330dc6080c018817b0a960232018cf3700aa031c165402f8e461cec15c80150e3a007c12f802f030205ec426402f806e1c8c39d8089070e1c7400f825f07c200bc1a583f30a8e01bc0c381c51e7a0a34433402f80fe00dc391871d0e761ca400f825f0112005415c83690d7a01040c38549027a0cec1f0825d0e4e00bc02a820b0eaa39147db826f04e600e406983fb106a22cc01880b9089a114c23084491a3902e63fd8f2d0eda1e2c3d280b9033608f465340b9996e0a7465c40318362067c6ba8d87006235da017c0370e461c7439d8729003e097c044801505720da435e804107c21c9c01740418e7605d42a981b9097500be12e873b030e15242478fb7027a0b543dc803901a601041b1802f0ff61184782407f806e005400f8b1507c1005604487230e3a1cec00f81f1002a1d6403f4015806e02241a7801f0e460d2439d81f109b20f8426d824f002a0ce42a580b903a1005601b8089003e1c8c38e8349059e1c9c39d81f109b20f84394825f017a01dc22191131fb615ec03b91131fb602c40c380ef01c2030406b80c90b1a29e42c582150029035e24984eb14bd03262be857914e903065308a87092615e42be8aee817b1c8c39d81f106920d3c1c381c109b2136c127873b00de074414181870a9602e613987570466101a044c0370e461c7439d801f04be0f8404480bd0d7a136c12780b9010e01ba05cc7230e3a02f439d84d308b21d6c12f81570182151c25f8f7d0e5202e43e284e90ec23dcc24d8a868183055c39d80bd09a61164391871d04be12fc42640bd803e1d6c39487230e3a1cec39383f30f0a035c0ab814d018202f40ed8fa50aa502f620287590179030601b83e115ce03244a3878501121cec12f821b02f6093c0fc803702f605340ab875b07c2100406080dd061e152434580b90f8a0a6c1cd40dd806e0f8439d808c81af00dc00f83e10e4e1c8c38e8ae70e760fcc064894701121d6c15491d31f86035c2a9821b02f6093c6c940d78c560c3c7d2923b030205ec20081da819f0be41be40c981121cec8fb84292386086c75640ab8f22139c2748d5c811b123c6c940878d06474c0e8407f89b21cec1bb8545056501be26c84db049e0ce40ef802b015a061c166809a80c3066417e8061077a121424382ff0055010611382191c5d00fe033803f019e01bc046845100fe01040d880871b3902366cd8e510362341a044c73b09b220a203ec18f2126099a037c06f1b3a04d46ac406f827619ea020ce511cae394c64b8e151c52166c06b401f806e007c02087610e761c8c394908700de0224007808d0e461ca43b086750d0201bc0449087070e1cec38e81bb00fa0d3425680ab090a0c12055d087144a015416c80d9012f10f4121407d8e461ca403e408985ee06ac87683b709b2025a037d087069201f200fc0370082007c3b087230e521c9c3d79117001e01bc044834f0692101c198866905820b3406c40898e461d8488b873b0e3a0224166808d83220ae40ca4089870e1cec0648f4b00aa24e41af834d0a49021e6cc8d291b1236446c681410bfd01fe6758d0519ee17fc678406f806e1ca43b08041003e1c9c3d79117001e0e1c39d816700de3b148ea817100ee235c44a807f09a604347ed85cd0d36443c548856d034501fe1c287610e461c9c1f981f106963f5c79480a500aa10c4130406f8e3a1cec391821b0ec21ca406c88c30486134c25885751dde0fb434d8a868083007c3b087290e4e0104037816912220c6a037cae70eb63f0c33a8239091a07840a6807f090a15242a5851301b1010600f873b0e3a1c8c39380410206086c573806f03c20622037c4db1222154a020c08d0eb6007c39380410cd210740378021010e0d0c05a4087897e01bc0208669011a2b9c3b0873b0e5202247e1868103c2021c0a681650a92152c06c902b1f3d022691c8669003e03cc86582bf221e08bc3c68088810f2b9c3ad84d5010d02263b0871d0e461ca416781d123a6055c06c406f806e0234020841d0cd2003c57387610e761c74393830107e6029c26c81df0b9a00ac0b291350d0210147a580891ee60982020c037011a003c573801f0ec21cec38e87230e521c9c3858403047e394472b8e5308ba039471980dd044e01bc18083f3059e136423e8d99008204ec07c8235084203cc21581eb0156393207cc665126e3d247148e4f0bae239c2f9406f9cae3944573875b0052008403780f90cca030480084451a0a38a40338e4f095e1f8207cc23501e602d4215910f04c101be0108e571c66089c72880dd1ca61174573875b04ba192c210828b03ba))) (q (q (ReplayFast.packedGroup 6 0xad4028844b0dfe0d5a028c667012a100415a87610772014204acdd91d12011408b809e811f02549128093083501463cd8123124608b425e40479b7e36cc2d18dc0804f00543b0807d0a9e15448898eeb09b6121c88380f123a2042c0138d7119a606cc6e64027804e36bc0d68cc4804f06940d48d20802b199c01380152619009e0238173004e05a40b1816700a201de973807480a30df433390db121a01dc92c86351012014203bc23511bd01461278876808f009c028876101e201f439c83350cfe0aec023402780a21d84078807d0cce1ce40828081239241c4829853900f601cc819911124b20cd433f823b0992009c127825b001e04f2028c76100fa199c39c8dd909a6082c9788105011e01dc0398f4500a211c400f8295165d023e3338dd900fa082c26992f10ec203c439c86f5011e02840b487ff04e1028624086f70669023e047807d041604143338dd909a64bc41ff812900f63be424382051f4d023e03e820b0dea1d840788685066901f63b08517223601f423a9237029e05642c8808f26463e94110408f8b22134c38085190cf2199c6ec87610e7208ec050854d02f612142608fa706fa17dc04781aa8143134c2c887010a9a13047d28169027d01f63b0851709a616443338dd90e02446c39c816d046a3ffc0c281af0362121c26088590f9624440b481a102c6049c0bb80b510fa01f400f80a083631d849068516835f145c77c911b02f60eac28b84d3090e121426088590f96013c488837d04f2023c95781ab803e05220c2c7610ae6145a0b6c7610a2e164426986350a9903d6007804f02da0612047c3a7095a072402781f90801020e13583110e820f3c20e84250301006e041801a8117159c4354083808a081c0d580e125f23b1404186870ce219e404786b50115023e070838125020274047808b818a08a48e8408381c207040a8807b1d8a06ac97c90d525960e04940910d013a0b7407a808301163dca07ac0e11d8a4be486a83810d2203743248fa524fe0a943464083a1aa4a041c0809d1ce23694481808301ea39b20d5c0e125f20704762820700f61a1434882aa8117022c1de419d87f60d8a00dc1b50035065604e8595033a229206ac0d51e4605a406e40d582d219d406a40f385ae07e458a80f31dd9025604a9224824b06541e9824d040e48f432582970249068e7d284891336104c45a419588f6065208ac1150fa237920cec3791175051e2cc84971149050e143818e827f003c1334127824e003a09cca2510f6067208ac1430272045409f8bf91b0a051c69f419da21235ea075c0eb19d903d607a84f70b4e16da02fc7030dfa081a029c70307fe0b5c124873b046619a47a5864b09521a34849846900a6017c6c94083881a420c0414135925e4d442b2813481ab0c2c06e409787a60352006c1710019004604b8010807718a401d419784a2065a081c00f0205004e1fb8012833712141a040a981521012026c6b5009903f638480fc832f008430d40ab8c9e078c055416da12605b20cac01101b90346068876a83231e6c07840a78dde029a016c02d0e2a07f43bd88fc828f0c9c80f41158286051c6ff4109845e0d5408a8108818f010406081d5018d023e0478c56831305c41bf418184a20954037416d8f4e0a044a2415b8db217f4058414d86723ab20a0c85b10d23a7209ec04f0fd9025e17883cd012e413a09dc2df1ebd040e09d89e281ff0e9443083c30c2a3ce474e40eb9c3a067c6e940cb8ab6159454240b1800a1cb2055d045096d025e18582ad1e45023e1f1850f0521022e1298fe2801b1b441bf40058e521c8c38e8005001a022c3b083d901b2023c292818f03120bcc0588339012e134204dc19d06b9022e006800507061c7439187290e4e1d84047808b24b211cc0ad80d90642029404d817b080a3dcc168849b085e02ac543409b86fa00842a89113030e1264949891081171ca4391871d000a00343b0808f08e6022a047c73b0646040c04784d301b1022e00287610706101439487230e3a0014006876107120e2c1c1873b0e4e0aa47b9808b0532134c2a38545006a026c12b84c707c9026e54381db01564644854849f0769022e1c18f7307161cec0c680d9031e151c045824303fe005c2e99121012e02ac2688a8702de03ac461406f8e7608c400b403f8042009406540358e764b8407f83230532151c0c3400d801a00562408074801b1cec002871d0e4e00340148021002e0e2c0e08077004200948ea890d00ea12ac1f8842c801b1cec002838b07061c8c15483890e3a1ca4393806f23aa3cf4166890d0136087c0ff829907da00d400680751ee60f8c85b92c9094612ac16481cd04220f9c01f400d87060f8c1c4800d00ea42dc16483e7078a005201ac73b0e52001404d83ed0aa61c7414c81ff043e0e2c0e08077121a3cf48ea806f0e4e00d497380a508620984055816e813700141be838b121a0b3479e91d50e4e136c26c854700561ebc04d406f800a0e2c38e873b23aa3cf41ec8289064a01bc0ff40378a8a1302007c037001d04ee01b8534826b00dc109411d806e2232088c0371141003601b800c821b00dc436410b806e0442083c0371179040601b888081f300dc18440ef806e21e2072c0370fd1037601b82ae81af00dc4e840c7806e2aea060c037130d02f601b8a6e817300dc51440a7806e) (ReplayFast.packedGroup 6 0x41ca4025800216640a38f7d0035006600084050e7619a401184a91e9a424c0794013823a000455a801307de0a140b48a4a802700040788013008e0062009c001156a004c37886ed14423e345574019800200644f28a4b05ce041c0ec86cf0c0e2ad200cc00100264b8c5258ab503b203c400c80df1442008c4bf90151e7621a48128a7880332a1c07880130e76076433480190dfa115c26c8181046a00fa00cc001150e2a542668ab50dde125c0ec86cd01e2004c9718a4b07de09ac39d872f1442101409082eb1d822abc37c80190262200c5df8836802703c4000801313ca26d455a81d9023a01145108473002e00945254013800226d455a8029152a004c4308e9f07ee076408e883b1496011e1ca8074808b26d40228001067610244da8ab500522a5400988630f9a0fdc08e8347201a0b945258fad13c900a600089b5156a0474014847301be292c5108247008e211c53c404780020474014847301be22e45588a21136a01160fa81f71f2e2aba014c001156a26d40ec89e50052292c07d815e805300044f2811d156a26d40ec847b0f6a25fa012c79912fd005e06f8070800f158c01940038a2e000c3f580070a2e12fc001c36f0005001e28b80070202145c3b08481001e00440aa8159029e063c8498138800f120c3ba800706660cbc1798069002205640c780b3015e009406840118eea14dc263846d261d001e3ba864902361b4429b84c724fe20ac2508423208a0134319871b002d0006000811c8007004439e87610e361c8439287290256164c04e87751d7609fc0228115000603741108fa5066e0312001c7610b26011404e80030e161cf40b083af07623df40a4878124de104426e841b0b9a026c01480cd000e07b43514045808a3df40ca4011824a1d842cb80d50092011c17886b10d52004412683d30276192c39e839105ae09ec91c816b012e3e940568221034604c2024c2f7008f03547e340418d621af42608552807f15a4019403b81f23ae201ac0870082003c7dc400b83ae002c0ec402387b2008a019ca6710e202f2011c2490c960b5c14581e51fbe04ec26b8023041e101458a402384d610fc7cb85f909a2008a018c26b03c64802016c649094d009e194872c804b17f43e740238e5a070c2ce4021805200fa00fc4d9005500660df85f90df210cc27c80b0802b19a416b80a91e99002e2ab802e80130f0c0814001801600040b980090d1601da004c001001600542a380091d8a1d841c94009802a1d640048001001600540ba859123f605c400c807d0ec203c43cd801f0e0623cc06d800f126216fc020401f802a16443b080f10f360024000800b02e605d490791fb02e2006403e86670246007c19e8fbf0dfe008400781351c7d0086041876a803f02ec8078cfd19063424131897080130004005801502e605d49078591010247ec0b8801900fa192c91c828f0512092c3b080f10f36002400f8059021a048c19e80bb00ce03dc01d85651a02430467e401f8cce1c0c47980e3040207bc02d83ce80131d6400a40018ec2002c03e80150b22151c00c800902f605e42a486670e7203c43a88759003e414c9698539089e01ec03c807302660cec0278f7d04ba192c7a6827304de000412580770d0a237c245890100b618240a2820d0f36034c0758021004639ac7208c9b1cea00b47164023833e340467e8caf00d60c3416940219be2339464580a31bb9007e00a8759001601f42c8800902f601dc0789073003d002600a800b0a8e00240de859109721d84078807d0eb2007c839909300ed007e3cd819c80131d84078807d002a164400580190a921ce400788c30eb241cc345841b0272414c9698539239201e419d818f0f3610e413a8d591c7e38d4498869b001100660b4800b802a00c400a859100fa1d843ac80f10016009c849879b00ca1fe2005c761002a1d642c8803300fa1ce48fd800b0fde424c82d80e123a23e9402882330382008c010809300f6054419480190852160432286810c3a18240f6820f1242003c0278261032236740d38dc4801700548fd876101e21d643a88591006601f433387390f3624541af905d0c7a012c883801f03f600943f2800b041900ce00a859100fa1d843ac80f10066011c0ab890d1d8a039c1c991b525ce042c48a40338ec203c400a87590b2201f416680330f3604da019c015006a1d843ac8033059a01440e387030b2201f4333873900a6415c0cb805d01863e9401180190652431432286810c3a0e5c08480ed00c6012202ec66705b602fc1c9916709b201ba019c59101263f8c15880c300660e4a028c6670e72192423f8494806b00543b080f1071e4a1c7628027212616443a880348093054c07a40478ec2009e00a8759002a164403e879b1189005603e86670ec203c400a810f004e0254023904d00ba0124110835b00a2134c97882f5062e18e4007801f01fa0a5439582c5009e160a028c015004e01243b080f100fa1e6c02880c911d101466728dbb035a37fa024c07d008e40cc013876101e21ce40478334808f199c00a8027012a1d84078807d0e72014417a9323026a0e3c311804700920aec0c940518cce0054013809522261d84078807d00a20884838812f11be01240db813480a3199c00a8027012a1d84078807d0e7201441fe8473011e04d41c7804880a3199c04a810f0802)) (q (ReplayFast.packedGroup 5 0xe29f811c8003000c00080ef0025000e0008013019600ba000c003006600a400180330082001c2408011029e056475d84d9000200ac02c809106720094223804a800f120402280050e761a9c35784d921aa056c013868523ca20aa001c0130ace00bc000c0130002001c02891128003000402f8021005601140098169001e15fc00f800d00060144002873b019e0df43dd8725025600dc0e9801c8007007c000805f0042011400180510e763f7406792590dbe10ba00fc051003e008c009401f802600ac2bf802102d2003c000805f0e76011435385470006085c1a9805a8007136419c854b0d7a05a4002873b009e123c0bd864b0466072c02590888003008402280050056004c01684d9000600c400f800f0002151c02e804d0afe39a472a84ed02f23582000c01f005a013425980510001007e0228005005a136400180310d7a00840b483591f8e0f8c01c801f006500e60b4873b090246bc9878199067d000e01686af0d4e008402280050e7600ac00985cd014a014c0ad8481084e000c3ba83530f26011c2e8804f03e6148c92a86590f1215ac2e08863100a159401d8112806f1c6c3908148805b004c02880239fba001a00fc08b002600ac2bf801f0e9621944318f75100a008c06390168047288c01e80388043004c0108007008a001439d8649090211cc036802d00be115c26c82d100de00c40118447006d00b6016804180a23f72016c64900da11cc02280050d7a1abc26c806f088e00c4020802d00b100c6237927b21a9008602280050b9a17f4052803103ce01240198427084a053419c84db21aa02ac26187930041014e2fe85cd09b2380486a40498ac6004a023c4d909b63f6c19c84c3030d0106324873b000a1204189851d006f22c40f4402b802601242b2804680471b4c0c189208043131c08d8186803f1bc40534017823a0114010801325721cec1358017003e149437d84d30046010c026804105e60c7418f84c11f6e05c4231801b0d1603a200fc64b02324ae41ec802d005601540be8099247210d482d85532412007a015c11902360f6413f86d10a6e46b40c5846705f602b40cd802a805b04b40b8805b009a017475d802480430f64010837d00a2014c1ec802106fa09ac37d80b1006e01d405986850059014e1ec802106fa05fc01b801b8d120df40298051067214cc28085310336133c2188a69016600b40f284c68003000400d40238002008a00ac00100290036000800c80bb00047b9405b8002062202cc0010a51015600080d880a70004909405180021662026c0010809012e00084068093000402a404780022a42022c001040d00fe74b85f08053) (ReplayFast.packedGroup 4 0x11d00060004774807480070024003800304d6011400086fb0056004c02e857f000a002c1df83d90a5a050433c8671023a17f42fc8f3b0e76134c16784c106ce05941718241001a0e74376865b0d95002e002800900ba000c02280010df600ac00585e70ce2047439285fd0c0617e439d84d30982003441180430c420cbc0a1876a801b001c00985651515001602280050019002e0098007000609ac02280010df61cb400586bd05e6003426085530036003c2b2816e801f0574009802b0afe002402e803f000d003600980cb000d002e0098007000609ac00080450a4a032a004c0070006000400980df0195001e00180170002002c03a89a902ba000c06f802b010e018405c80c10cbe204a001c0030296001a001c0070006004c015857f00020fbc0048e9701fe05742b380331352278a003c003001a001c009802b010e000c006857f0002011406b808503ae02e4046811f00320302006c00f03ad001e00181d70002134c01580870222001c006815d135201840198013005615fc08885b90fe61a5400080450cbe40244cc8b09096a158c07280b70866022400a837a801b044403082a110c23a7c01a40078002134c39d8013005615fc022872100ae14cc01b822309620b8c1be818d0a0205740df839f1e7621a41a28f3500fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26710 : (runProg 6 (evenMask 217) (s26710,get4 s26710 0) p26710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h96 h103 h106 h110 h112 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26710 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z948,(R (R Z5375 u106 106) u112 112),Z948,Z948⟩,⟨(R (R Z1600 u79 79) u96 96),Z6358,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u120 Z2709 120),Z7486,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z175,(R (R Z4202 u32 32) u96 96),Z175,Z175⟩,⟨Z1118,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1118,Z1118⟩,⟨(R u117 Z1905 117),Z6721,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z7824,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4472 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R Z5726 u103 103),Z1282,Z1282⟩,⟨Z2220,Z6987,Z2220,Z2220⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z692 78),(R (R Z5121 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1423,Z6050,Z1423,Z1423⟩,⟨Z2412,Z7196,Z2412,Z2412⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1734,Z6442,Z1734,Z1734⟩,⟨(R u117 Z2739 117),Z7567,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4309,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1155,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1155,Z1155⟩,⟨(R Z1971 u110 110),Z6875,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u15 Z512 15),(R Z4536 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1325,(R Z5765 u106 106),Z1325,Z1325⟩,⟨Z2248,Z7028,Z2248,Z2248⟩,(R u128 Z3090 128)⟩,⟨⟨(R u15 Z714 15),(R Z5155 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1471,Z6130,Z1471,Z1471⟩,⟨Z2459,Z7259,Z2459,Z2459⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R Z5509 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1805,Z6526,Z1805,Z1805⟩,⟨(R u53 Z2762 53),Z7700,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4372 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1178,(R (R Z5645 u32 32) u96 96),Z1178,Z1178⟩,⟨(R Z2053 u56 56),Z6909,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z2946⟩,⟨⟨(R u4 Z561 4),(R Z4624 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,(R Z5801 u112 112),Z1358,Z1358⟩,⟨(R u46 Z2299 46),Z7083,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5266 u103 103),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1505,Z6202,Z1505,Z1505⟩,⟨Z2581,Z7350,Z2581,Z2581⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1088,Z1088⟩,⟨(R u4 Z1838 4),Z6618,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z7756,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),Z5682,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2140,Z6938,Z2140,Z2140⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z631 78),Z5076,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1389,Z5974,Z1389,Z1389⟩,⟨(R u46 Z2356 46),Z7142,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z897,(R (R Z5343 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1548 u96 96),Z6294,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2661,Z7438,Z2661,Z2661⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z5387,Z961,Z961⟩,⟨(R (R Z1604 u79 79) u96 96),Z6374,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2722 53),Z7509,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4254,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1123,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1123,Z1123⟩,⟨(R Z1919 u103 103),Z6781,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z428 65),Z4491,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,(R (R Z5736 u103 103) u112 112),Z1299,Z1299⟩,⟨Z2228,Z6996,Z2228,Z2228⟩,(R u121 Z3041 121)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5126 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1435,Z6074,Z1435,Z1435⟩,⟨Z2418,Z7205,Z2418,Z2418⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5441 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),Z6470,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2743 117),Z7588,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4316,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1161,(R (R Z5630 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z1975 u110 110),Z6888,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z540 u79 79),(R Z4556 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1330,(R (R Z5771 u106 106) u112 112),Z1330,Z1330⟩,⟨Z2261,Z7043,Z2261,Z2261⟩,(R u128 Z3097 128)⟩,⟨⟨(R u15 Z718 15),(R Z5176 u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1475,Z6146,Z1475,Z1475⟩,⟨(R u46 Z2467 46),Z7269,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1816 u103 103),Z6546,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7720,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z334,(R (R Z4422 u32 32) u96 96),Z334,Z334⟩,⟨Z1182,(R (R Z5652 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2078 u103 103) u112 112),Z6915,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z574 68),(R Z4656 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1368,(R Z5821 u112 112),Z1368,Z1368⟩,⟨Z2336,Z7098,Z2336,Z2336⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6224,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2602,Z7365,Z2602,Z2602⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R Z5592 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u68 Z1854 68),Z6642,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7773,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4450 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1245 57),(R Z5691 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2149 46),Z6944,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z635 78),Z5082,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1393,Z5990,Z1393,Z1393⟩,⟨(R u46 Z2365 46),Z7173,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3339⟩,⟨⟨Z908,(R (R Z5347 u32 32) u96 96),Z908,Z908⟩,⟨Z1566,Z6310,Z1566,Z1566⟩,⟨Z2668,Z7447,Z2668,Z2668⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z968,Z5416,Z968,Z968⟩,⟨(R u65 Z1694 65),Z6402,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),Z7519,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4263 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1127,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1127,Z1127⟩,⟨Z1937,Z6803,Z1937,Z1937⟩,(R u57 Z2916 57)⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨Z1310,(R Z5750 u103 103),Z1310,Z1310⟩,⟨Z2237,Z7006,Z2237,Z2237⟩,(R Z3073 u64 64)⟩,⟨⟨(R u15 Z706 15),(R Z5142 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1443 u96 96),Z6094,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2439,Z7228,Z2439,Z2439⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5468 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u106 106),Z6497,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2748 117),Z7641,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4326 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1167,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1167,Z1167⟩,⟨Z1986,Z6898,Z1986,Z1986⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z545 u79 79),(R Z4566 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1336,(R Z5777 u106 106),Z1336,Z1336⟩,⟨Z2276,Z7053,Z2276,Z2276⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z722 15),(R (R Z5238 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1487,Z6170,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7290,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3873,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R (R Z5518 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),Z6570,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2786 117),Z7735,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1205 u56 56),(R Z5666 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2095 57),Z6924,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z583 68),(R Z4672 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1373,Z5835,Z1373,Z1373⟩,⟨(R Z2345 u110 110),Z7123,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u128 Z3243 128)⟩,⟨⟨Z859,Z5325,Z859,Z859⟩,⟨Z1533,Z6246,Z1533,Z1533⟩,⟨Z2609,Z7401,Z2609,Z2609⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4138 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z5597 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u68 Z1862 68),Z6664,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z7784,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4461 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R (R Z5709 u103 103) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6961,Z2189,Z2189⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z679 78),(R (R Z5102 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1398,Z6006,Z1398,Z1398⟩,⟨Z2404,Z7183,Z2404,Z2404⟩,Z3353⟩,⟨⟨Z915,(R Z5353 u106 106),Z915,Z915⟩,⟨(R u15 Z1570 15),Z6326,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2680,Z7456,Z2680,Z2680⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,Z6418,Z1706,Z1706⟩,⟨(R u53 Z2735 53),Z7526,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R (R Z5620 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1954,Z6845,Z1954,Z1954⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z472 78),(R Z4524 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1315,(R Z5759 u106 106),Z1315,Z1315⟩,⟨Z2241,Z7013,Z2241,Z2241⟩,(R Z3078 u64 64)⟩,⟨⟨(R u15 Z710 15),(R (R Z5150 u106 106) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1447,Z6114,Z1447,Z1447⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z7248,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z5479,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,⟨Z2753,Z7673,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z289 15),Z4346,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1174,(R (R Z5640 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2003,Z6904,Z2003,Z2003⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z554 4),(R Z4588 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R Z5788 u106 106),Z1340,Z1340⟩,⟨(R (R Z2291 u106 106) u112 112),Z7072,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z729 15),(R (R Z5245 u32 32) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1497,Z6186,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7299,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z5536 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z6594,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,Z7743,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4439 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1215 120),(R Z5671 u106 106),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2126 121),Z6934,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z590 68),Z4708,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1379,Z5958,Z1379,Z1379⟩,⟨(R u46 Z2350 46),Z7132,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u128 Z3247 128)⟩,⟨⟨Z887,Z5339,Z887,Z887⟩,⟨(R u78 Z1543 78),Z6266,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2634,Z7425,Z2634,Z2634⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4152 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1113,Z1113⟩,⟨Z1871,Z6682,Z1871,Z1871⟩,⟨(R u128 (R u120 Z2896 120) 128),Z7800,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4465 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R (R Z5718 u103 103) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6973,Z2210,Z2210⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1418,Z6034,Z1418,Z1418⟩,⟨(R u15 Z2408 15),Z7190,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3373⟩,⟨⟨Z938,(R Z5368 u103 103),Z938,Z938⟩,⟨Z1590,Z6340,Z1590,Z1590⟩,⟨(R u120 Z2697 120),Z7471,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z954,(R Z5376 u106 106),Z954,Z954⟩,⟨(R Z1601 u96 96),Z6362,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u120 Z2710 120),Z7499,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4212 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z6726,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2901 120),Z7825,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4476 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5730 u103 103),Z1288,Z1288⟩,⟨Z2222,Z6989,Z2222,Z2222⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z695 78),(R (R Z5122 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1424,Z6054,Z1424,Z1424⟩,⟨Z2413,Z7197,Z2413,Z2413⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z5437 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1739,Z6454,Z1739,Z1739⟩,⟨(R u117 Z2740 117),Z7568,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,Z4310,Z251,Z251⟩,⟨Z1157,(R (R Z5626 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z1972 u110 110),Z6884,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2931 121)⟩,⟨⟨Z517,(R Z4548 u103 103),Z517,Z517⟩,⟨Z1326,(R Z5766 u106 106),Z1326,Z1326⟩,⟨Z2254,Z7034,Z2254,Z2254⟩,(R u128 Z3091 128)⟩,⟨⟨(R u15 Z715 15),Z5162,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1472,Z6134,Z1472,Z1472⟩,⟨Z2461,Z7260,Z2461,Z2461⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1813 u103 103),Z6534,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2763 53),Z7702,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4380 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1179,(R (R Z5646 u32 32) u96 96),Z1179,Z1179⟩,⟨(R Z2056 u56 56),Z6911,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,Z5805,Z1363,Z1363⟩,⟨Z2321,Z7089,Z2321,Z2321⟩,(R Z3209 u110 110)⟩,⟨⟨(R u1 Z814 1),(R Z5275 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,Z6206,Z1507,Z1507⟩,⟨Z2582,Z7353,Z2582,Z2582⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R (R Z5589 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1848 68),Z6622,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),Z7760,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4446 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z5684,Z1235,Z1235⟩,⟨(R u46 Z2143 46),Z6940,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u78 Z632 78),(R Z5077 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1390,Z5978,Z1390,Z1390⟩,⟨(R u46 Z2359 46),Z7155,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z899,(R (R Z5344 u32 32) u96 96),Z899,Z899⟩,⟨Z1553,Z6298,Z1553,Z1553⟩,⟨Z2663,Z7439,Z2663,Z2663⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z964,(R Z5390 u112 112),Z964,Z964⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2723 53),Z7510,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4256,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1124,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1124,Z1124⟩,⟨Z1924,Z6788,Z1924,Z1924⟩,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u65 Z430 65),Z4496,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R (R Z5737 u103 103) u112 112),Z1300,Z1300⟩,⟨Z2233,Z6998,Z2233,Z2233⟩,Z3052⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5128 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1436,Z6078,Z1436,Z1436⟩,⟨(R u15 Z2419 15),Z7212,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5442 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,Z6474,Z1761,Z1761⟩,⟨(R u117 Z2744 117),Z7594,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z257,(R (R Z4318 u32 32) u96 96),Z257,Z257⟩,⟨Z1163,(R (R Z5631 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z1976 u110 110),Z6889,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z541 u79 79),(R Z4560 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1331,(R (R Z5772 u106 106) u112 112),Z1331,Z1331⟩,⟨Z2264,Z7044,Z2264,Z2264⟩,Z3098⟩,⟨⟨(R u15 Z719 15),(R (R Z5209 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1476,Z6150,Z1476,Z1476⟩,⟨(R u46 Z2469 46),Z7275,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1817 u103 103),Z6549,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7724,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4424 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1185,(R Z5663 u106 106),Z1185,Z1185⟩,⟨Z2083,Z6917,Z2083,Z2083⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z577 68),(R Z4668 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1369,(R Z5822 u112 112),Z1369,Z1369⟩,⟨Z2339,Z7109,Z2339,Z2339⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z849 65),(R (R Z5314 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6226,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2605,Z7367,Z2605,Z2605⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4126,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z5593 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u68 Z1857 68),Z6646,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),Z7777,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4452 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R Z5692 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z6949,Z2151,Z2151⟩,(R u57 Z3003 57)⟩,⟨⟨Z644,Z5083,Z644,Z644⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨Z2401,Z7178,Z2401,Z2401⟩,Z3341⟩,⟨⟨Z911,(R (R Z5349 u32 32) u96 96),Z911,Z911⟩,⟨(R u15 Z1567 15),Z6314,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2669,Z7448,Z2669,Z2669⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5417,Z969,Z969⟩,⟨(R u65 Z1698 65),Z6406,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),Z7520,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4264 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1128,(R (R Z5617 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u46 Z1939 46),Z6819,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z461 u14 14),Z4510,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,(R Z5753 u106 106),Z1311,Z1311⟩,⟨Z2238,Z7007,Z2238,Z2238⟩,(R Z3074 u64 64)⟩,⟨⟨(R u15 Z707 15),(R Z5143 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1444,Z6102,Z1444,Z1444⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7229,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5470 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z6498,Z1765,Z1765⟩,⟨(R u117 Z2749 117),Z7643,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4328 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1169,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1169,Z1169⟩,⟨Z1995,Z6901,Z1995,Z1995⟩,(R u121 Z2939 121)⟩,⟨⟨Z546,(R Z4567 u106 106),Z546,Z546⟩,⟨Z1337,(R Z5782 u106 106),Z1337,Z1337⟩,⟨Z2278,Z7065,Z2278,Z2278⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z723 15),(R (R Z5239 u32 32) u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1490,Z6174,Z1490,Z1490⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7296,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3874,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z6578,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),Z7736,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5667 u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2121 121),Z6927,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1374,Z5855,Z1374,Z1374⟩,⟨(R Z2346 u110 110),Z7128,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u128 Z3244 128)⟩,⟨⟨Z864,(R (R Z5327 u32 32) u96 96),Z864,Z864⟩,⟨(R u78 Z1534 78),Z6250,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2610,Z7406,Z2610,Z2610⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4140 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1107,Z1107⟩,⟨(R u68 Z1863 68),Z6666,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u128 (R u120 Z2893 120) 128),Z7788,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z387,(R (R Z4462 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5712 u103 103) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,Z6962,Z2193,Z2193⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z680 78),(R Z5105 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1410,Z6010,Z1410,Z1410⟩,⟨(R u15 Z2405 15),Z7185,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3355⟩,⟨⟨Z916,Z5355,Z916,Z916⟩,⟨Z1571,Z6328,Z1571,Z1571⟩,⟨(R Z2691 u56 56),Z7458,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,⟨(R u53 Z2736 53),Z7528,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z4292,Z225,Z225⟩,⟨Z1137,(R (R Z5622 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1963,Z6851,Z1963,Z1963⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z4528 u103 103) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1316,(R (R Z5761 u106 106) u112 112),Z1316,Z1316⟩,⟨Z2242,Z7019,Z2242,Z2242⟩,(R u128 Z3084 128)⟩,⟨⟨(R u15 Z711 15),(R Z5151 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1450,Z6118,Z1450,Z1450⟩,⟨(R u46 Z2455 46),Z7251,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5494,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1789,Z6510,Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z7679,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4350,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1175,(R (R Z5641 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2030,Z6905,Z2030,Z2030⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z555 4),(R Z4596 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1341,Z5795,Z1341,Z1341⟩,⟨(R Z2293 u112 112),Z7073,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z765 15),(R (R Z5246 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1498,Z6190,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7302,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3879,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1070,(R (R Z5544 u106 106) u112 112),Z1070,Z1070⟩,⟨(R u4 Z1834 4),Z6602,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),Z7745,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4440 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1218 120),Z5677,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2128 121),Z6935,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z592 68),Z4730,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1384,Z5962,Z1384,Z1384⟩,⟨(R u46 Z2351 46),Z7134,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3263⟩,⟨⟨Z888,(R (R Z5340 u32 32) u96 96),Z888,Z888⟩,⟨Z1544,Z6270,Z1544,Z1544⟩,⟨Z2649,Z7428,Z2649,Z2649⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4167,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1114,Z1114⟩,⟨(R u53 Z1874 53),Z6702,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2897 120),Z7805,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4466 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5723 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6976,Z2212,Z2212⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z686 78),(R (R Z5118 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1419 u32 32),Z6038,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2409,Z7192,Z2409,Z2409⟩,Z3375⟩,⟨⟨Z940,(R Z5370 u103 103),Z940,Z940⟩,⟨Z1592,Z6342,Z1592,Z1592⟩,⟨(R u120 Z2698 120),Z7474,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,(R Z5380 u106 106),Z956,Z956⟩,⟨(R (R Z1602 u79 79) u96 96),Z6366,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2716,Z7501,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z180 1),(R Z4228 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1120,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1120,Z1120⟩,⟨(R u117 Z1914 117),Z6734,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z7834,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4480,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1290,(R Z5731 u103 103),Z1290,Z1290⟩,⟨Z2224,Z6992,Z2224,Z2224⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z699 78),(R (R Z5124 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1429,Z6062,Z1429,Z1429⟩,⟨(R u15 Z2416 15),Z7199,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5438 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,Z6462,Z1744,Z1744⟩,⟨(R u117 Z2741 117),Z7576,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4312,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1158,(R (R Z5627 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1973,Z6885,Z1973,Z1973⟩,(R u121 Z2932 121)⟩,⟨⟨Z529,(R Z4550 u103 103),Z529,Z529⟩,⟨Z1328,(R (R Z5768 u106 106) u112 112),Z1328,Z1328⟩,⟨Z2256,Z7037,Z2256,Z2256⟩,(R u128 Z3095 128)⟩,⟨⟨(R u15 Z716 15),(R Z5165 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1473,Z6138,Z1473,Z1473⟩,⟨Z2463,Z7262,Z2463,Z2463⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1814 u103 103),Z6538,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7707,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4384 u106 106),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1180,(R (R Z5650 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u120 Z2068 120),Z6912,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z564 4),Z4648,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R Z5817 u112 112),Z1364,Z1364⟩,⟨Z2332,Z7090,Z2332,Z2332⟩,Z3211⟩,⟨⟨(R u65 Z840 65),(R Z5276 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,Z6210,Z1509,Z1509⟩,⟨Z2585,Z7357,Z2585,Z2585⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R (R Z5590 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1851 68),Z6630,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7766,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4448 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z5685,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z6941,Z2145,Z2145⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z633 78),(R Z5078 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1391,Z5982,Z1391,Z1391⟩,⟨(R u46 Z2360 46),Z7160,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z901,(R (R (R Z5345 u32 32) u96 96) u112 112),Z901,Z901⟩,⟨Z1564,Z6302,Z1564,Z1564⟩,⟨Z2665,Z7441,Z2665,Z2665⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,Z5403,Z966,Z966⟩,⟨(R u65 Z1689 65),Z6382,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z7516,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4258,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z431 65),Z4502,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R Z5741 u103 103),Z1302,Z1302⟩,⟨Z2234,Z7003,Z2234,Z2234⟩,Z3061⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5136,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1441 u96 96),Z6082,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u15 Z2420 15),Z7217,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z5449,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),Z6486,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2745 117),Z7600,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4320 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1164,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1164,Z1164⟩,⟨Z1982,Z6892,Z1982,Z1982⟩,(R u121 Z2936 121)⟩,⟨⟨Z543,(R (R Z4562 u106 106) u112 112),Z543,Z543⟩,⟨Z1334,(R (R Z5773 u106 106) u112 112),Z1334,Z1334⟩,⟨Z2266,Z7048,Z2266,Z2266⟩,Z3102⟩,⟨⟨(R u15 Z720 15),(R (R Z5222 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1479,Z6158,Z1479,Z1479⟩,⟨Z2472,Z7280,Z2472,Z2472⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z6550,Z1818,Z1818⟩,⟨(R u117 Z2784 117),Z7733,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z5664 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z6922,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z580 68),(R Z4669 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1370,Z5823,Z1370,Z1370⟩,⟨(R Z2342 u110 110),Z7120,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z851 65),(R Z5317 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1531,Z6234,Z1531,Z1531⟩,⟨Z2607,Z7389,Z2607,Z2607⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4127,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1102,(R (R Z5595 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u68 Z1859 68),Z6654,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),Z7779,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4458 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),Z5705,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2154 46),Z6954,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3010 57)⟩,⟨⟨Z645,Z5087,Z645,Z645⟩,⟨Z1396,Z5998,Z1396,Z1396⟩,⟨Z2402,Z7179,Z2402,Z2402⟩,Z3351⟩,⟨⟨Z913,(R (R Z5350 u32 32) u96 96),Z913,Z913⟩,⟨Z1568,Z6318,Z1568,Z1568⟩,⟨Z2670,Z7450,Z2670,Z2670⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z5418 u32 32) u96 96),Z970,Z970⟩,⟨(R u65 Z1700 65),Z6410,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),Z7522,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4272 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1129,Z1129⟩,⟨(R u46 Z1942 46),Z6826,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4516 u103 103) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1313,(R Z5755 u106 106),Z1313,Z1313⟩,⟨Z2239,Z7009,Z2239,Z2239⟩,(R Z3075 u64 64)⟩,⟨⟨(R u15 Z708 15),(R Z5148 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1445 u96 96),Z6106,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7235,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5472 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1773,Z6501,Z1773,Z1773⟩,⟨(R u117 Z2751 117),Z7647,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z277,Z4338,Z277,Z277⟩,⟨Z1172,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1172,Z1172⟩,⟨Z1998,Z6902,Z1998,Z1998⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z548 4),(R Z4584 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R Z5786 u106 106),Z1338,Z1338⟩,⟨(R (R Z2289 u106 106) u112 112),Z7068,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z724 15),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1495,Z6178,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7297,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3875,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R Z5520 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),Z6581,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2788 117),Z7738,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4436 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5669 u106 106),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2123 121),Z6929,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1375,Z5923,Z1375,Z1375⟩,⟨Z2347,Z7129,Z2347,Z2347⟩,(R u128 Z3245 128)⟩,⟨⟨Z882,(R Z5329 u103 103),Z882,Z882⟩,⟨Z1535,Z6254,Z1535,Z1535⟩,⟨Z2611,Z7408,Z2611,Z2611⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4143,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1108,Z1108⟩,⟨(R u68 Z1864 68),Z6678,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z7789,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4463 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5715 u103 103) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6966,Z2194,Z2194⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z681 78),(R (R Z5115 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1415 u32 32),Z6022,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2406,Z7188,Z2406,Z2406⟩,Z3357⟩,⟨⟨Z917,(R Z5365 u103 103),Z917,Z917⟩,⟨(R u15 Z1572 15),Z6330,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2692 u56 56),Z7459,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R Z5434 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1726,Z6426,Z1726,Z1726⟩,⟨(R u117 Z2737 117),Z7534,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨Z1146,(R (R Z5623 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1966,Z6860,Z1966,Z1966⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z490 u106 106),(R Z4530 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1317,(R Z5762 u106 106),Z1317,Z1317⟩,⟨Z2243,Z7020,Z2243,Z2243⟩,(R u128 Z3085 128)⟩,⟨⟨(R u15 Z712 15),(R Z5152 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1469,Z6122,Z1469,Z1469⟩,⟨(R u46 Z2456 46),Z7252,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨(R u68 Z1016 68),Z5500,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1793,Z6513,Z1793,Z1793⟩,⟨(R u53 Z2759 53),Z7691,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z304,Z4368,Z304,Z304⟩,⟨Z1176,(R (R Z5642 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2032,Z6907,Z2032,Z2032⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z557 4),Z4600,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1344,(R Z5796 u112 112),Z1344,Z1344⟩,⟨(R (R Z2294 u106 106) u112 112),Z7077,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z767 15),(R Z5259 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1499,Z6194,Z1499,Z1499⟩,⟨Z2560,Z7304,Z2560,Z2560⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3880,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R Z5545 u106 106),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z6606,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),Z7751,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1221 120),(R Z5680 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2131 u106 106),Z6936,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2977 121)⟩,⟨⟨Z599,(R (R Z5060 u32 32) u96 96),Z599,Z599⟩,⟨Z1386,Z5966,Z1386,Z1386⟩,⟨(R u46 Z2353 46),Z7137,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u128 Z3291 128)⟩,⟨⟨Z891,(R (R (R Z5341 u32 32) u96 96) u103 103),Z891,Z891⟩,⟨(R u78 Z1545 78),Z6274,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2658,Z7429,Z2658,Z2658⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4180,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1116,Z1116⟩,⟨(R u53 Z1885 53),Z6716,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2898 120),Z7809,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4467 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5724 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z6977,Z2216,Z2216⟩,(R u121 Z3029 121)⟩,⟨⟨(R u78 Z689 78),(R (R Z5119 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1420 u32 32),Z6042,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2410 15),Z7193,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3376⟩,⟨⟨Z941,(R Z5371 u103 103),Z941,Z941⟩,⟨Z1594,Z6350,Z1594,Z1594⟩,⟨(R u120 Z2703 120),Z7476,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z958,(R Z5381 u106 106),Z958,Z958⟩,⟨(R (R Z1603 u79 79) u96 96),Z6370,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2721 53),Z7504,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4252,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1121,Z1121⟩,⟨(R u117 Z1917 117),Z6761,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z7846,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4488 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1291,(R (R Z5732 u103 103) u112 112),Z1291,Z1291⟩,⟨Z2225,Z6995,Z2225,Z2225⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5125 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1430,Z6070,Z1430,Z1430⟩,⟨(R u15 Z2417 15),Z7200,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z5440 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1750,Z6466,Z1750,Z1750⟩,⟨(R u117 Z2742 117),Z7586,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4314,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1160,(R (R Z5629 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1974 u110 110),Z6886,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2933 121)⟩,⟨⟨Z535,(R Z4552 u103 103),Z535,Z535⟩,⟨Z1329,(R (R Z5769 u106 106) u112 112),Z1329,Z1329⟩,⟨Z2259,Z7038,Z2259,Z2259⟩,(R u128 Z3096 128)⟩,⟨⟨(R u15 Z717 15),Z5170,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1474,Z6142,Z1474,Z1474⟩,⟨(R u46 Z2465 46),Z7263,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5512 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1815,Z6542,Z1815,Z1815⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7718,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4398,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1181,(R (R Z5651 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u120 Z2072 120),Z6914,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z566 4),(R Z4652 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,(R Z5818 u112 112),Z1367,Z1367⟩,⟨Z2334,Z7095,Z2334,Z2334⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z843 65),Z5283,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,Z6222,Z1518,Z1518⟩,⟨Z2601,Z7359,Z2601,Z2601⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1097,Z1097⟩,⟨(R u68 Z1853 68),Z6634,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7771,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4449 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z5686,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2147 46),Z6943,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z634 78),Z5080,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1392,Z5986,Z1392,Z1392⟩,⟨(R u46 Z2362 46),Z7164,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3331⟩,⟨⟨Z905,(R (R Z5346 u32 32) u96 96),Z905,Z905⟩,⟨(R u15 Z1565 15),Z6306,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2666,Z7444,Z2666,Z2666⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z5407,Z967,Z967⟩,⟨(R u65 Z1692 65),Z6394,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),Z7517,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4262 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1126,Z1126⟩,⟨(R u46 Z1935 46),Z6795,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2914 57)⟩,⟨⟨Z436,Z4504,Z436,Z436⟩,⟨Z1305,(R Z5745 u103 103),Z1305,Z1305⟩,⟨Z2236,Z7004,Z2236,Z2236⟩,Z3072⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5140 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1442 u96 96),Z6090,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u15 Z2421 15),Z7224,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5462 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),Z6494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2747 117),Z7603,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4322,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1165,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1165,Z1165⟩,⟨Z1984,Z6896,Z1984,Z1984⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z544 u79 79),(R (R Z4564 u106 106) u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1335,(R Z5774 u106 106),Z1335,Z1335⟩,⟨Z2268,Z7050,Z2268,Z2268⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z721 15),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1485,Z6162,Z1485,Z1485⟩,⟨Z2507,Z7284,Z2507,Z2507⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z6562,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2785 117),Z7734,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5665 u106 106) u112 112),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z581 68),(R Z4670 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1372,Z5826,Z1372,Z1372⟩,⟨(R Z2344 u110 110),Z7122,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3237⟩,⟨⟨(R u65 Z854 65),Z5324,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u78 Z1532 78),Z6238,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2608,Z7400,Z2608,Z2608⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4128,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,(R (R Z5596 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u68 Z1860 68),Z6662,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2847 117),Z7782,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4460 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1265 121),(R (R Z5708 u103 103) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2160,Z6956,Z2160,Z2160⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z651 u79 79),(R (R Z5089 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1397,Z6002,Z1397,Z1397⟩,⟨Z2403,Z7180,Z2403,Z2403⟩,Z3352⟩,⟨⟨Z914,(R (R Z5351 u32 32) u96 96),Z914,Z914⟩,⟨(R u15 Z1569 15),Z6322,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2674,Z7455,Z2674,Z2674⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5431 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1703 65),Z6414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),Z7525,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4276 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1134,(R (R Z5619 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1951,Z6839,Z1951,Z1951⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z466 u14 14),(R Z4520 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1314,(R Z5756 u106 106),Z1314,Z1314⟩,⟨Z2240,Z7010,Z2240,Z2240⟩,(R Z3077 u64 64)⟩,⟨⟨(R u15 Z709 15),(R Z5149 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1446 u96 96),Z6110,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z7245,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z5476,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,Z6502,Z1782,Z1782⟩,⟨(R u117 Z2752 117),Z7649,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,(R Z4344 u112 112),Z281,Z281⟩,⟨Z1173,(R (R Z5638 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2001,Z6903,Z2001,Z2001⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z551 4),(R Z4586 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,(R Z5787 u106 106),Z1339,Z1339⟩,⟨(R (R Z2290 u106 106) u112 112),Z7071,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z725 15),(R (R Z5244 u32 32) u96 96),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1496,Z6182,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7298,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z5530,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z6592,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2789 117),Z7739,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4438 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1212 120),(R Z5670 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),Z6933,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z589 68),Z4704,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1377,Z5954,Z1377,Z1377⟩,⟨(R u46 Z2349 46),Z7131,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u128 Z3246 128)⟩,⟨⟨Z885,(R Z5330 u106 106),Z885,Z885⟩,⟨(R u78 Z1536 78),Z6262,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2623,Z7411,Z2623,Z2623⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4148 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1110,Z1110⟩,⟨Z1865,Z6680,Z1865,Z1865⟩,⟨(R u120 Z2895 120),Z7797,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4464 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5717 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6972,Z2198,Z2198⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1416 u32 32),Z6030,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2407,Z7189,Z2407,Z2407⟩,Z3359⟩,⟨⟨Z935,(R Z5367 u103 103),Z935,Z935⟩,⟨(R u15 Z1573 15),Z6338,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u120 Z2693 120),Z7465,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5435 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1729,Z6430,Z1729,Z1729⟩,⟨(R u117 Z2738 117),Z7558,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4302,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1153,(R (R Z5624 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1969,Z6871,Z1969,Z1969⟩,(R u57 Z2929 57)⟩,⟨⟨Z493,(R Z4534 u103 103),Z493,Z493⟩,⟨Z1322,(R Z5763 u106 106),Z1322,Z1322⟩,⟨Z2245,Z7024,Z2245,Z2245⟩,Z3088⟩,⟨⟨(R u15 Z713 15),(R Z5154 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1470,Z6126,Z1470,Z1470⟩,⟨(R u46 Z2458 46),Z7254,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z5501,Z1018,Z1018⟩,⟨Z1799,Z6522,Z1799,Z1799⟩,⟨(R u53 Z2760 53),Z7692,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z310,(R (R Z4370 u32 32) u96 96),Z310,Z310⟩,⟨Z1177,(R (R Z5644 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2052,Z6908,Z2052,Z2052⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,(R Z5800 u112 112),Z1349,Z1349⟩,⟨Z2295,Z7079,Z2295,Z2295⟩,Z3158⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5263 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1500,Z6197,Z1500,Z1500⟩,⟨Z2576,Z7348,Z2576,Z2576⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1087,Z1087⟩,⟨(R u4 Z1837 4),Z6610,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),Z7754,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1224 120),Z5681,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u46 Z2137 46),Z6937,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u15 Z615 15),(R (R Z5075 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1388,Z5970,Z1388,Z1388⟩,⟨(R u46 Z2354 46),Z7140,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z895,(R (R (R Z5342 u32 32) u96 96) u106 106),Z895,Z895⟩,⟨(R u78 Z1546 78),Z6286,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2660,Z7434,Z2660,Z2660⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4186,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1117,Z1117⟩,⟨(R u117 Z1903 117),Z6719,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z7820,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4468 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5725 u103 103) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6983,Z2219,Z2219⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1422,Z6046,Z1422,Z1422⟩,⟨(R u15 Z2411 15),Z7194,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3378⟩,⟨⟨Z942,(R Z5374 u106 106),Z942,Z942⟩,⟨Z1597,Z6354,Z1597,Z1597⟩,⟨Z2706,Z7480,Z2706,Z2706⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26710 ok26710)
