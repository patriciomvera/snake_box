import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s20395 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138546787336197) (lf 155659) (lf 155659)) (node (lf 91277957943849737030778894) (lf 1144016568389943354) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653084887) (lf 5903651740395191353366) (lf 135804653084887) (lf 135804653084887)) (lf 13872496542763149099064)) (node (node (lf 918813498284261508) (lf 102260219002908) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8120639513) (lf 1144052852273938516) (lf 8120639513) (lf 8120639513)) (node (lf 193520556769360) (lf 114359947362336) (lf 193520556769360) (lf 193520556769360)) (lf 3440943)) (node (node (lf 14429642899) (lf 102260219002924) (lf 14429642899) (lf 14429642899)) (node (lf 8338874188302428700867) (lf 16845684774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9150634525732254580904) (lf 3285391)) (node (node (lf 15033704600) (lf 1008901980485795886) (lf 15033704600) (lf 15033704600)) (node (lf 8707854109071898132676) (lf 7010438366023221690382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974965) (lf 112155286667271))) (node (node (node (lf 7158066364012550996100) (lf 1144040757645852679) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 9371873843126332932172) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 999895884366217238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007675)) (node (node (lf 2214731791) (lf 1135019264605519900) (lf 2214731791) (lf 2214731791)) (node (lf 9224227823600260169882) (lf 1135043453861691482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 999913477626265638) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490125)) (node (node (lf 12416393365) (lf 125351037141036) (lf 12416393365) (lf 12416393365)) (node (lf 7896134315035445444742) (lf 124809469689944) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859787) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 8486421107193269551156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 113813078204559) (lf 990879888481452046) (lf 113813078204559) (lf 113813078204559)) (lf 2056419) (lf 837765192095219719))) (node (node (node (lf 1630343) (lf 125351036813340) (lf 1630343) (lf 1630343)) (node (lf 31339638464533) (lf 963883575726997582) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 7969714100451206758426) (lf 136903762043033) (lf 136903762043033)) (lf 14093884496544902529086)) (node (node (lf 14027202705) (lf 1026938369496236060) (lf 14027202705) (lf 14027202705)) (node (lf 8389042221) (lf 1022401787338113038) (lf 8389042221) (lf 8389042221)) (node (lf 130307766132901) (lf 118759604551736) (lf 130307766132901) (lf 130307766132901)) (lf 3178841)) (node (node (lf 102264984453258) (lf 1135032458745249836) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638012103) (lf 999880490532110348) (lf 15638012103) (lf 15638012103)) (lf 16980484325) (lf 95666437472284)) (node (node (lf 3825606697) (lf 918836584202731578) (lf 3825606697) (lf 3825606697)) (node (lf 114912858316945) (lf 999917874062229518) (lf 114912858316945) (lf 114912858316945)) (lf 7852564533) (lf 1135009369739460666))) (node (node (node (lf 1646761) (lf 1135002771930857500) (lf 1646761) (lf 1646761)) (node (lf 16577454265) (lf 1117010363385823316) (lf 16577454265) (lf 16577454265)) (node (lf 16913268957) (lf 118757591285786) (lf 16913268957) (lf 16913268957)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 1135033558256893980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 15234940950) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 999917877820325958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375461)) (node (node (lf 4228128783) (lf 9297996778346138517550) (lf 4228128783) (lf 4228128783)) (node (lf 13893197963) (lf 990888684440387596) (lf 13893197963) (lf 13893197963)) (lf 17114718415) (lf 126450682527749)) (node (node (lf 3959808043) (lf 963872580610719802) (lf 3959808043) (lf 3959808043)) (node (lf 117661905731730) (lf 999887088138846228) (lf 117661905731730) (lf 117661905731730)) (lf 17114800375) (lf 125353251864660)))) (node (node (node (node (lf 1138821) (lf 1135030260326170720) (lf 1138821) (lf 1138821)) (node (lf 105015240155279) (lf 9371954898024021098554) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631495) (lf 990876590483390486) (lf 122609976631495) (lf 122609976631495)) (lf 136905641238713)) (node (node (lf 1171471) (lf 1026922976333217820) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 1144031961552732246) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212121) (lf 14765260832) (lf 123710025212121) (lf 123710025212121)) (lf 3359035)) (node (node (lf 5972893719) (lf 1026922976333217836) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 15235219512) (lf 55531042086981) (lf 55531042086981)) (lf 909355) (lf 3424627)) (node (node (lf 2617548835) (lf 9150611976940543574062) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 999881590177972238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 811091) (lf 125353251864620))) (node (node (node (lf 565253) (lf 1144050653720461432) (lf 565253) (lf 565253)) (node (lf 11289668610479358230546) (lf 1144026463994544204) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 66526963769431) (lf 990896381692985366) (lf 66526963769431) (lf 66526963769431)) (lf 2072701)) (node (node (lf 3288473613) (lf 1035941170838618140) (lf 3288473613) (lf 3288473613)) (node (lf 1024059) (lf 9372081021903331885156) (lf 1024059) (lf 1024059)) (node (lf 843875) (lf 104465416306736) (lf 843875) (lf 843875)) (lf 3490127)) (node (node (lf 14564139161) (lf 117653784674348) (lf 14564139161) (lf 14564139161)) (node (lf 8486466157489704943750) (lf 15235530972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1663147) (lf 3359103)) (node (node (lf 10846892702916925472774) (lf 1008905279020630068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8781650092566125297862) (lf 999890386271125518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859763) (lf 1135002771930857477))) (node (node (node (lf 1253511) (lf 139646432804892) (lf 1253511) (lf 1253511)) (node (lf 134702591025301) (lf 8486466157483194499150) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 990883187821690906) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555360443547838)) (node (node (lf 1812111379) (lf 123151745499164) (lf 1812111379) (lf 1812111379)) (node (lf 516155) (lf 16845488142) (lf 516155) (lf 516155)) (node (lf 9003074085041039229124) (lf 999907981678657598) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359067)) (node (node (lf 15944730714125) (lf 1144050653250650156) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335817) (lf 7674539165976971395084) (lf 14564335817) (lf 14564335817)) (lf 7449927759) (lf 98965106622492)) (node (node (lf 11879653543) (lf 8486421110491804434490) (lf 11879653543) (lf 11879653543)) (node (lf 14027432137) (lf 14899331086) (lf 14027432137) (lf 14027432137)) (lf 16712114357) (lf 1026932871938015239))) (node (node (node (lf 10403029131) (lf 927840484519739420) (lf 10403029131) (lf 10403029131)) (node (lf 12013854871) (lf 126450683035732) (lf 12013854871) (lf 12013854871)) (node (lf 123710025162959) (lf 90170691190816) (lf 123710025162959) (lf 123710025162959)) (lf 3277077)) (node (node (lf 83418980732527781374738436) (lf 1144052852273938460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259873) (lf 138003474497562) (lf 4228259873) (lf 4228259873)) (node (lf 66527500755045) (lf 14899871824) (lf 66527500755045) (lf 66527500755045)) (lf 3506533)) (node (node (lf 4228046863) (lf 927837186387722286) (lf 4228046863) (lf 4228046863)) (node (lf 12249124497688531386436) (lf 107761535320076) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16040927409) (lf 136347495137287)) (node (node (lf 12550758539) (lf 1116994970223018042) (lf 12550758539) (lf 12550758539)) (node (lf 102762974708232082422267924) (lf 990888684977258516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114783975) (lf 138546787287045)))) (node (node (node (node (lf 1204359) (lf 1117018059967332357) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 9298194943326812946490) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 7969714098252183502870) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521802424)) (node (node (lf 5301985295) (lf 1144016568389681180) (lf 5301985295) (lf 5301985295)) (node (lf 1116994424494424216) (lf 9372081014206750490710) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025179297) (lf 96768029491236) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 3825475609) (lf 1008918473160097836) (lf 3825475609) (lf 3825475609)) (node (lf 1026930679425286276) (lf 16845930564) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941731) (lf 3408249)) (node (node (lf 1351717) (lf 9371981913024715604014) (lf 1351717) (lf 1351717)) (node (lf 12322920481182758551622) (lf 7231817309306648477710) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056437) (lf 126452763508780))) (node (node (node (lf 1613957) (lf 98959536521244) (lf 1613957) (lf 1613957)) (node (lf 1466531) (lf 1035940071327088716) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 999913476552523798) (lf 53332287332377) (lf 53332287332377)) (lf 139105000128748)) (node (node (lf 10805715087) (lf 117653516222492) (lf 10805715087) (lf 10805715087)) (node (lf 8389091357) (lf 1022398488668962828) (lf 8389091357) (lf 8389091357)) (node (lf 1859747) (lf 999913478297354288) (lf 1859747) (lf 1859747)) (lf 3391829)) (node (node (lf 6107144219) (lf 125351037190188) (lf 6107144219) (lf 6107144219)) (node (lf 5973286981) (lf 2056414) (lf 5973286981) (lf 5973286981)) (lf 7315693645) (lf 3473791)) (node (node (lf 15503581351) (lf 1135006070466101300) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092016033906830) (lf 7969849201842958352398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389599349) (lf 1026919680013271092))) (node (node (node (lf 1253509) (lf 927837185984806940) (lf 1253509) (lf 1253509)) (node (lf 9002839869819446395028) (lf 1135020364117262414) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454455960) (lf 990896381961420826) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3514795)) (node (node (lf 10403094675) (lf 139646433181724) (lf 10403094675) (lf 10403094675)) (node (lf 1040447) (lf 124809334915092) (lf 1040447) (lf 1040447)) (node (lf 1892455) (lf 14899724350) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 2214830101) (lf 7600896323561772761134) (lf 2214830101) (lf 2214830101)) (node (lf 5302231115) (lf 84671790792716) (lf 5302231115) (lf 5302231115)) (lf 7449731119) (lf 9060384796)) (node (node (lf 12416524453) (lf 927843783457488954) (lf 12416524453) (lf 12416524453)) (node (lf 15101206729) (lf 5903651739295679725588) (lf 15101206729) (lf 15101206729)) (lf 1135043461982748852) (lf 1135019264605519877))) (node (node (node (lf 11476787339) (lf 1008905279020367900) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974287270054) (lf 1135030259721961556) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1144037465621446862) (lf 101165807632416) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3490079)) (node (node (lf 810731505810817156) (lf 918833285130780716) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825606689) (lf 138003474546720) (lf 3825606689) (lf 3825606689)) (node (lf 15638257893) (lf 15571075176) (lf 15638257893) (lf 15638257893)) (lf 3457383)) (node (node (lf 1318945) (lf 9298086850338686091310) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 14899314700) (lf 114912724082829) (lf 114912724082829)) (lf 15906513073) (lf 138547525812252)) (node (node (lf 3020201997) (lf 8486466146488078221370) (lf 3020201997) (lf 3020201997)) (node (lf 12618104419557713788998) (lf 990899680093700116) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2023655) (lf 139647037456468)))) (node (node (node (node (lf 1597579) (lf 1144039658738401380) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 9372080998813587701818) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 999889287296352278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056315)) (node (node (lf 927837190414786694) (lf 112156226453532) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1126004372998078634) (lf 1135032458745249882) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890896033) (lf 96768163708966) (lf 123709890896033) (lf 123709890896033)) (lf 3211591)) (node (node (lf 10805780631) (lf 1026933971449659436) (lf 10805780631) (lf 10805780631)) (node (lf 56630687948871) (lf 16845946950) (lf 56630687948871) (lf 56630687948871)) (lf 1958115) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 8412553066105004310580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912858300559) (lf 7010483402019495477262) (lf 114912858300559) (lf 114912858300559)) (lf 2056439) (lf 138547525812268))) (node (node (node (lf 581639) (lf 5637505052) (lf 581639) (lf 581639)) (node (lf 31339638579221) (lf 9298194953222417596492) (lf 31339638579221) (lf 31339638579221)) (node (lf 103972048106303450790821912) (lf 14899396630) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1720444884832141422)) (node (node (lf 11879456909) (lf 138546787287068) (lf 11879456909) (lf 11879456909)) (node (lf 368669) (lf 124809334849548) (lf 368669) (lf 368669)) (node (lf 107598678076773038304280612) (lf 14765391920) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359063)) (node (node (lf 10403070090) (lf 1117015860944044076) (lf 10403070090) (lf 10403070090)) (node (lf 7047159881) (lf 7674485122781442850828) (lf 7047159881) (lf 7047159881)) (lf 7315497005) (lf 138547525812229)) (node (node (lf 3825541159) (lf 9298185932829023305780) (lf 3825541159) (lf 3825541159)) (node (lf 12396644407632502259728) (lf 999906878945787918) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8389566565) (lf 918836587491065914))) (node (node (node (lf 1384593) (lf 1008901980485435420) (lf 1384593) (lf 1384593)) (node (lf 12416606375) (lf 9371981930616901648462) (lf 12416606375) (lf 12416606375)) (node (lf 12765696388194831515674) (lf 990900780007997466) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211529)) (node (node (lf 12013723795) (lf 1035953265466703900) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 1022405086409916438) (lf 8523341871) (lf 8523341871)) (node (lf 108203214755541699262988326) (lf 14765555780) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408225)) (node (node (lf 2214813711) (lf 8264979110216524578862) (lf 2214813711) (lf 2214813711)) (node (lf 13893214411) (lf 999887087601975308) (lf 13893214411) (lf 13893214411)) (lf 1958063) (lf 9060433948)) (node (node (lf 15637881001) (lf 8486430117691059191866) (lf 15637881001) (lf 15637881001)) (node (lf 6107603027) (lf 84672327663636) (lf 6107603027) (lf 6107603027)) (lf 8121147479) (lf 1135020364117164037))) (node (node (node (lf 42334217805837) (lf 1135006070465789980) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989973884518550) (lf 1117019159478976596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1144037465621446862) (lf 104464342564896) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3162407)) (node (node (lf 5838675991) (lf 1035926877187244076) (lf 5838675991) (lf 5838675991)) (node (lf 14161584323) (lf 15235055652) (lf 14161584323) (lf 14161584323)) (lf 16712016101) (lf 3391851)) (node (node (lf 6509830173) (lf 1135002771931168814) (lf 6509830173) (lf 6509830173)) (node (lf 121510062301325) (lf 990873291411587086) (lf 121510062301325) (lf 121510062301325)) (lf 1071986469257216176) (lf 95666437472300)) (node (node (lf 34637904994319) (lf 1026922976333479994) (lf 34637904994319) (lf 34637904994319)) (node (lf 122610110882003) (lf 990906277163565076) (lf 122610110882003) (lf 122610110882003)) (lf 66527500640313) (lf 123154228576346))))) (node (node (node (node (node (lf 286731) (lf 138547391594586) (lf 286731) (lf 286731)) (node (lf 97318524510351) (lf 8412724206189379584058) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881943) (lf 7010456384819777716246) (lf 122610110881943) (lf 122610110881943)) (lf 136905775456473)) (node (node (lf 918813498284261508) (lf 963872580610506780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416622761) (lf 1008923970718351446) (lf 12416622761) (lf 12416622761)) (node (lf 193520556769312) (lf 999917875270189088) (lf 193520556769312) (lf 193520556769312)) (lf 3457327)) (node (node (lf 963853893275631750) (lf 963872580610506796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1613893) (lf 15235153968) (lf 1613893) (lf 1613893)) (lf 909421) (lf 3482023)) (node (node (lf 15033704592) (lf 1135002771931217966) (lf 15033704592) (lf 15033704592)) (node (lf 8117504253868195217548) (lf 7231799294908138962958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958547) (lf 113258623778860))) (node (node (node (lf 106501) (lf 1135043453861691397) (lf 106501) (lf 106501)) (node (lf 11879702673) (lf 963882476215369804) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 96767089967126) (lf 1777753) (lf 1777753)) (lf 2072827)) (node (node (lf 3288473615) (lf 113255335444508) (lf 3288473615) (lf 3288473615)) (node (lf 483381) (lf 1144052852273938522) (lf 483381) (lf 483381)) (node (lf 1013431976446263456) (lf 14899527718) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408207)) (node (node (lf 14563877013) (lf 136347495596076) (lf 14563877013) (lf 14563877013)) (node (lf 8486430125394151096454) (lf 1044959922616074328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859755) (lf 3441021)) (node (node (lf 1026919682161262724) (lf 9150503893848021368884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 122609439662223) (lf 999887087736193038) (lf 122609439662223) (lf 122609439662223)) (lf 2056403) (lf 963865986829303854))) (node (node (node (lf 335889) (lf 126450682658844) (lf 335889) (lf 335889)) (node (lf 3557072917) (lf 113255738146894) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930377) (lf 990879889286758426) (lf 136904298930377) (lf 136904298930377)) (lf 140203773386943)) (node (node (lf 7674638256168252850316) (lf 1117010363385823260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8388976669) (lf 1022405085873045518) (lf 8388976669) (lf 8388976669)) (node (lf 134705812644037) (lf 14765457464) (lf 134705812644037) (lf 134705812644037)) (lf 3211609)) (node (node (lf 18143888236565) (lf 1144039658134208556) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027399365) (lf 81373255860236) (lf 14027399365) (lf 14027399365)) (lf 16980484301) (lf 95660598853639)) (node (node (lf 7046832169) (lf 7896125300132025040954) (lf 7046832169) (lf 7046832169)) (node (lf 14027448521) (lf 118756785979406) (lf 14027448521) (lf 14027448521)) (lf 7852433461) (lf 1144016568860000314))) (node (node (node (lf 7379454317793767374980) (lf 1144009971319816220) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416508055) (lf 1135024762163740756) (lf 12416508055) (lf 12416508055)) (node (lf 138553499295948) (lf 122060555894810) (lf 138553499295948) (lf 138553499295948)) (lf 3260685)) (node (node (lf 1220629) (lf 1144040757645852700) (lf 1220629) (lf 1220629)) (node (lf 139650796044462) (lf 16845553686) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394278) (lf 14899789894) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391845)) (node (node (lf 1812127759) (lf 9371783754641110941742) (lf 1812127759) (lf 1812127759)) (node (lf 1679437) (lf 96766418878476) (lf 1679437) (lf 1679437)) (lf 17114718383) (lf 126452897726492)) (node (node (lf 12550791339) (lf 102260621869114) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 87970862596116) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791) (lf 126452897726548)))) (node (node (node (node (lf 1204357) (lf 1144037459580928096) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 8486529196882861523002) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631447) (lf 84672461881366) (lf 122609976631447) (lf 122609976631447)) (lf 136904835801273)) (node (node (lf 3154255887) (lf 1035930175722176540) (lf 3154255887) (lf 3154255887)) (node (lf 16711622809) (lf 9371954913417183887446) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 14899478560) (lf 123710025212113) (lf 123710025212113)) (lf 3391803)) (node (node (lf 2214797333) (lf 1116994970222805036) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 16845832248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 614443) (lf 3473779)) (node (node (lf 3422855203) (lf 9298185929530488422446) (lf 3422855203) (lf 3422855203)) (node (lf 8707854109071898083468) (lf 82472901722126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 679987) (lf 125351036813319))) (node (node (node (lf 1155205) (lf 1144052852273938437) (lf 1155205) (lf 1155205)) (node (lf 1482931) (lf 963882476483821644) (lf 1482931) (lf 1482931)) (node (lf 66526426882121) (lf 999903580947726358) (lf 66526426882121) (lf 66526426882121)) (lf 1711436586065756268)) (node (node (lf 5435957261) (lf 1117005965339246620) (lf 5435957261) (lf 5435957261)) (node (lf 3959857197) (lf 9298276032309361573990) (lf 3959857197) (lf 3959857197)) (node (lf 1876195) (lf 107763951239216) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 7969822190145161576596) (lf 1026938369496236076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5436416071) (lf 1859804) (lf 5436416071) (lf 5436416071)) (lf 9224444023323630321834) (lf 3383707)) (node (node (lf 10847144904496058220550) (lf 1026919677798547508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781587041621250719886) (lf 990888684574605326) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1728691) (lf 1135002772535476270))) (node (node (node (lf 1384583) (lf 810743593928343580) (lf 1384583) (lf 1384583)) (node (lf 828761849185206420) (lf 9298122896727891165262) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454570648) (lf 990888685379911706) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 9408965512754617893054)) (node (node (lf 3422724115) (lf 125351037190172) (lf 3422724115) (lf 3422724115)) (node (lf 8523341883) (lf 1022401787740766228) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 999913479236878398) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391835)) (node (node (lf 1946378261) (lf 1144052852273938476) (lf 1946378261) (lf 1946378261)) (node (lf 15638077641) (lf 7969687071156861091852) (lf 15638077641) (lf 15638077641)) (lf 7449927727) (lf 112159246352412)) (node (node (lf 12416524455) (lf 9150503897146556252218) (lf 12416524455) (lf 12416524455)) (node (lf 15101206733) (lf 5682272796012252938260) (lf 15101206733) (lf 15101206733)) (lf 16980549861) (lf 1035940073407561804))) (node (node (node (lf 11476770955) (lf 98961684070428) (lf 11476770955) (lf 11476770955)) (node (lf 12819161239) (lf 138546787336276) (lf 12819161239) (lf 12819161239)) (node (lf 140202833862871) (lf 999895885037305888) (lf 140202833862871) (lf 140202833862871)) (lf 3162391)) (node (node (lf 83418980840614172431630340) (lf 837765192095219756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466993) (lf 15234973722) (lf 466993) (lf 466993)) (node (lf 66527500738633) (lf 14765719640) (lf 66527500738633) (lf 66527500738633)) (lf 3359079)) (node (node (lf 1288063580436119574) (lf 927837186790375470) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 100344827885064449117683724) (lf 990900779068473356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040730801) (lf 136348502523932)) (node (node (lf 3288703013) (lf 1135009369000935482) (lf 3288703013) (lf 3288703013)) (node (lf 12544308434414017740820) (lf 96766955749396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783959) (lf 138547391594580)))) (node (node (node (node (lf 1597575) (lf 1117018060839911524) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 9371981919621785370682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 990879889018322966) (lf 135804653068439) (lf 135804653068439)) (lf 9187586568371679461560)) (node (node (lf 783705509597364358) (lf 927853678659469340) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1531963) (lf 1135030259721961562) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 101166076067876) (lf 123710025113761) (lf 123710025113761)) (lf 3522881)) (node (node (lf 5972959257) (lf 1135019264605519916) (lf 5972959257) (lf 5972959257)) (node (lf 1026932878448541828) (lf 124809469542470) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056429) (lf 3424633)) (node (node (lf 55528357404707) (lf 9298276001523035996206) (lf 55528357404707) (lf 55528357404707)) (node (lf 12322920481182758551566) (lf 990876589946519566) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2007267) (lf 136348368306220))) (node (node (node (lf 122887) (lf 102258474057756) (lf 122887) (lf 122887)) (node (lf 1466515) (lf 1135019264605634636) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 122060555862038) (lf 66526963769417) (lf 66526963769417)) (lf 139105000128732)) (node (node (lf 11879456911) (lf 6040485916) (lf 11879456911) (lf 11879456911)) (node (lf 434221) (lf 1022401787203895308) (lf 434221) (lf 434221)) (node (lf 1876069) (lf 114361021104176) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 50031738724379) (lf 136347495645228) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047028805) (lf 15571116136) (lf 7047028805) (lf 7047028805)) (lf 7315693613) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 9298167918430513791028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 990896381156114446) (lf 1712209) (lf 1712209)) (lf 8121131109) (lf 1135006070465789957))) (node (node (node (lf 1384581) (lf 95663149137948) (lf 1384581) (lf 1384581)) (node (lf 1098977826827436180) (lf 1144027563506221134) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558312547387064394) (lf 999903581216161818) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3547567)) (node (node (lf 12013707411) (lf 1117015860944044060) (lf 12013707411) (lf 12013707411)) (node (lf 4228341807) (lf 15234924564) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 7674737355146901635140) (lf 57731273252903) (lf 57731273252903)) (lf 3539291)) (node (node (lf 2214830093) (lf 837765193840148526) (lf 2214830093) (lf 2214830093)) (node (lf 6107537483) (lf 7674566187574735667212) (lf 6107537483) (lf 6107537483)) (lf 1958119) (lf 117653515763717)) (node (node (lf 15637749925) (lf 7896134307331279798330) (lf 15637749925) (lf 15637749925)) (node (lf 15101206673) (lf 7674539170375017906196) (lf 15101206673) (lf 15101206673)) (lf 2023543) (lf 1135019265209892940))) (node (node (node (lf 13624270987) (lf 1026919677798285340) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287270038) (lf 1144037459110920276) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123160269340878) (lf 7969849211738563002400) (lf 123160269340878) (lf 123160269340878)) (lf 3522847)) (node (node (lf 98966046916740) (lf 98961684070444) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441185969377509408) (lf 15235022880) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 16712016103) (lf 3506535)) (node (node (lf 270365) (lf 95663552102446) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 5534689832924518449166) (lf 112713566560397) (lf 112713566560397)) (lf 15638077617) (lf 139646432673797)) (node (node (lf 1433647) (lf 9150548933142830039098) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 107762072190996) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2023639) (lf 1035945571099918422)))) (node (node (node (node (lf 1335443) (lf 1135033558861054054) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 927853679062138956) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 990883187553255446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1024123)) (node (node (lf 927837190347636870) (lf 1008918473160097820) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1126004372998078618) (lf 1144039658134208602) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709622460577) (lf 101166210285606) (lf 123709622460577) (lf 123709622460577)) (lf 3375437)) (node (node (lf 12416393367) (lf 1117005965339246636) (lf 12416393367) (lf 12416393367)) (node (lf 98531217785703672605851654) (lf 124809469624400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056431) (lf 3219847)) (node (node (lf 88255274414894044227608580) (lf 9371783757939645825076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 122609573945543) (lf 7231844330904412749838) (lf 122609573945543) (lf 122609573945543)) (lf 2023651) (lf 139646903238700))) (node (node (node (lf 1171591) (lf 117653515894812) (lf 1171591) (lf 1171591)) (node (lf 3557187605) (lf 9371981929517390020684) (lf 3557187605) (lf 3557187605)) (node (lf 103972048137830297584074776) (lf 7010483408616565243930) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902529086)) (node (node (lf 14026940557) (lf 139646433132572) (lf 14026940557) (lf 14026940557)) (node (lf 1024045) (lf 15234859020) (lf 1024045) (lf 1024045)) (node (lf 107598678058756990325784612) (lf 14899609648) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424599)) (node (node (lf 12483518610) (lf 1135030259721961516) (lf 12483518610) (lf 12483518610)) (node (lf 13490512069) (lf 990869992742436876) (lf 13490512069) (lf 13490512069)) (lf 1941733) (lf 2953019397)) (node (node (lf 7046766631) (lf 9150620987438333214772) (lf 7046766631) (lf 7046766631)) (node (lf 12396644407632368042000) (lf 990900779202691086) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8389566549) (lf 102263507550266))) (node (node (node (lf 1646737) (lf 1026916379263352860) (lf 1646737) (lf 1646737)) (node (lf 12416606359) (lf 9298276019115222040654) (lf 12416606359) (lf 12416606359)) (node (lf 139103322218701) (lf 7969930273233320935450) (lf 139103322218701) (lf 139103322218701)) (lf 3227913)) (node (node (lf 14161207443) (lf 1117018059967332380) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 124809469149206) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288199) (lf 14899773508) (lf 135805324288199) (lf 135805324288199)) (lf 3440993)) (node (node (lf 4228128795) (lf 8412553062806469427246) (lf 4228128795) (lf 4228128795)) (node (lf 13758980291) (lf 87970325725196) (lf 13758980291) (lf 13758980291)) (lf 17114718439) (lf 125351036682245)) (node (node (lf 1400875) (lf 9150512904345811009594) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 6789122476433113088020) (lf 6107619411) (lf 6107619411)) (lf 8523800679) (lf 1135020364721520718))) (node (node (node (lf 80999653353768227677749252) (lf 1144013269854748700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515577) (lf 1135033558256894036) (lf 1515577) (lf 1515577)) (node (lf 139652943757518) (lf 7305793446681575456800) (lf 139652943757518) (lf 139652943757518)) (lf 3211559)) (node (node (lf 5838659603) (lf 1116991671687872556) (lf 5838659603) (lf 5838659603)) (node (lf 13624729795) (lf 16845668388) (lf 13624729795) (lf 13624729795)) (lf 136904835899593) (lf 3457387)) (node (node (lf 6509830161) (lf 1144009971320127534) (lf 6509830161) (lf 6509830161)) (node (lf 130306155323533) (lf 999880490666328078) (lf 130306155323533) (lf 130306155323533)) (lf 130857723101360) (lf 98964972404780)) (node (node (lf 34637770711055) (lf 1035930175722438714) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748167) (lf 999913476418306068) (lf 119311441748167) (lf 119311441748167)) (lf 13872496543863466164312) (lf 125353386082394))))) (node (node (node (node (node (lf 548883) (lf 138546787336199) (lf 548883) (lf 548883)) (node (lf 105015240155303) (lf 8486511182484352008250) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415303) (lf 7231817313704694988822) (lf 135804250415303) (lf 135804250415303)) (lf 136905775456441)) (node (node (lf 112159649513604) (lf 102260621656092) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416622745) (lf 1035945568885227606) (lf 12416622745) (lf 12416622745)) (node (lf 193520556703776) (lf 118757993938976) (lf 193520556703776) (lf 193520556703776)) (lf 3522863)) (node (node (lf 1677910037) (lf 102260621656108) (lf 1677910037) (lf 1677910037)) (node (lf 55531042021443) (lf 16845766704) (lf 55531042021443) (lf 55531042021443)) (lf 893003) (lf 3359091)) (node (node (lf 123156108083344) (lf 9298167915131978907694) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707800064226900869260) (lf 7305586271203111387150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974931) (lf 8926167084))) (node (node (node (lf 172037) (lf 1135043454465704056) (lf 172037) (lf 172037)) (node (lf 97318457376912) (lf 112156226519116) (lf 97318457376912) (lf 97318457376912)) (node (lf 53332287348821) (lf 999900282412793878) (lf 53332287348821) (lf 53332287348821)) (lf 2089211)) (node (node (lf 5435957263) (lf 963883575726948380) (lf 5435957263) (lf 5435957263)) (node (lf 483373) (lf 9372081019704308629600) (lf 483373) (lf 483373)) (node (lf 1013430876934635680) (lf 101166881374256) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440975)) (node (node (lf 12416458905) (lf 138546787287084) (lf 12416458905) (lf 12416458905)) (node (lf 8486466154191170060422) (lf 15235481688) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056395) (lf 3473789)) (node (node (lf 1026919682362613892) (lf 9298086853637220974644) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 131405532684431) (lf 87970459942926) (lf 131405532684431) (lf 131405532684431)) (lf 2056371) (lf 1116988373152940037))) (node (node (node (lf 79791760605869320014184452) (lf 136347495268380) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 101716973740181) (lf 1117005965339295822) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930329) (lf 999887088541499418) (lf 136904298930329) (lf 136904298930329)) (lf 1148555360443678942)) (node (node (lf 1204243) (lf 1135024762163740700) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1022425976594284558) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 14899675192) (lf 134705812644005) (lf 134705812644005)) (lf 3227993)) (node (node (lf 18143888236557) (lf 1144040757645852716) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270277) (lf 999881590043754508) (lf 14564270277) (lf 14564270277)) (lf 1957999) (lf 95666571690012)) (node (node (lf 7046897705) (lf 918836584605384762) (lf 7046897705) (lf 7046897705)) (node (lf 15101206735) (lf 122060555796494) (lf 15101206735) (lf 15101206735)) (lf 16980582645) (lf 927853682484691020))) (node (node (node (lf 1006739467) (lf 837768490630152220) (lf 1006739467) (lf 1006739467)) (node (lf 16577405079) (lf 1144031961552699476) (lf 16577405079) (lf 16577405079)) (node (lf 16913244364) (lf 14765211674) (lf 16913244364) (lf 16913244364)) (lf 3326221)) (node (node (lf 46732801187861) (lf 1135043453861691420) (lf 46732801187861) (lf 46732801187861)) (node (lf 516145) (lf 1022405086678351898) (lf 516145) (lf 516145)) (node (lf 9076870067985174806694) (lf 999917878491414608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 4228079639) (lf 7600977388355065577518) (lf 4228079639) (lf 4228079639)) (node (lf 44535388921925) (lf 990896381021896716) (lf 44535388921925) (lf 44535388921925)) (lf 16040714415) (lf 136347495137285)) (node (node (lf 11745452171) (lf 1008908577555513402) (lf 11745452171) (lf 11745452171)) (node (lf 12544308436063486623812) (lf 90169885884436) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712130775) (lf 136347495596037)))) (node (node (node (node (lf 1335429) (lf 1144037459715145824) (lf 1335429) (lf 1335429)) (node (lf 96218744414351) (lf 9298185936127558189114) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 7010483406417541988374) (lf 118211661586583) (lf 118211661586583)) (lf 1121531563521933528)) (node (node (lf 5301739535) (lf 1116994970222805020) (lf 5301739535) (lf 5301739535)) (node (lf 136901614280873) (lf 9371981935014948159574) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025212065) (lf 127554087092256) (lf 123710025212065) (lf 123710025212065)) (lf 3506491)) (node (node (lf 3825410069) (lf 1135009369000722476) (lf 3825410069) (lf 3825410069)) (node (lf 918844288368394372) (lf 15235317828) (lf 918844288368394372) (lf 918844288368394372)) (lf 109412288176133264657432618) (lf 3252619)) (node (node (lf 11208532131) (lf 9150620984139798331438) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 5903651735997144842254) (lf 1695823) (lf 1695823)) (lf 111830139851395718072385586) (lf 125353386082348))) (node (node (node (lf 1220741) (lf 1144052852743716988) (lf 1220741) (lf 1220741)) (node (lf 12550840499) (lf 9298122895628379537484) (lf 12550840499) (lf 12550840499)) (node (lf 53332287332425) (lf 999906879482658838) (lf 53332287332425) (lf 53332287332425)) (lf 139104664527069)) (node (node (lf 5436088337) (lf 1135020364117164060) (lf 5436088337) (lf 5436088337)) (node (lf 3959791645) (lf 9372081023002843512934) (lf 3959791645) (lf 3959791645)) (node (lf 1892579) (lf 999907980739133488) (lf 1892579) (lf 1892579)) (lf 3260753)) (node (node (lf 1269787) (lf 1117010363385823276) (lf 1269787) (lf 1269787)) (node (lf 5973286983) (lf 2056412) (lf 5973286983) (lf 5973286983)) (lf 1941613) (lf 3408255)) (node (node (lf 10847144907794660253702) (lf 1116991671688134708) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8781650092566125297806) (lf 999895883829346318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224480056518695862450) (lf 1135002772669693998))) (node (node (node (lf 1646727) (lf 837765192095219740) (lf 1646727) (lf 1646727)) (node (lf 1098979476296319140) (lf 1026933971449757774) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117012018962432152) (lf 96767358402586) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162371)) (node (node (lf 3422773267) (lf 136347495645212) (lf 3422773267) (lf 3422773267)) (node (lf 516143) (lf 1022405086275698708) (lf 516143) (lf 516143)) (node (lf 8707908163813707907236) (lf 999917877283455038) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440987)) (node (node (lf 1946378253) (lf 6862999539014284247086) (lf 1946378253) (lf 1946378253)) (node (lf 15638143177) (lf 990876589812301836) (lf 15638143177) (lf 15638143177)) (lf 8523735119) (lf 113258757996572)) (node (node (lf 15637749927) (lf 9298077849736501100602) (lf 15637749927) (lf 15637749927)) (node (lf 123709085556881) (lf 5903633724897170210836) (lf 123709085556881) (lf 123709085556881)) (lf 16980549813) (lf 1035940073541779532))) (node (node (node (lf 13624254603) (lf 963869282075574300) (lf 13624254603) (lf 13624254603)) (node (lf 16577454231) (lf 139646433181780) (lf 16577454231) (lf 16577454231)) (node (lf 140202833862863) (lf 96767761055776) (lf 140202833862863) (lf 140202833862863)) (lf 3408159)) (node (node (lf 810731505810817156) (lf 1026916379263352876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466977) (lf 16845586458) (lf 466977) (lf 466977)) (node (lf 66527500738601) (lf 14899937368) (lf 66527500738601) (lf 66527500738601)) (lf 3408231)) (node (node (lf 1288063580436119566) (lf 8412643134799017001006) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12249124496039062568972) (lf 990906276626694156) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 15906709713) (lf 138546786828293)) (node (node (lf 26941055082509) (lf 963872580879171642) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 101165002326036) (lf 1761367) (lf 1761367)) (lf 2089207) (lf 138546787287047)))) (node (node (node (node (lf 1204363) (lf 1135032458745249797) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 9298276008120105762874) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804116066455) (lf 999887088273063958) (lf 135804116066455) (lf 135804116066455)) (lf 1121531562716496056)) (node (node (lf 927820697673220230) (lf 112155823800348) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 94905178124557991190806554) (lf 1144037459110920282) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890961617) (lf 14899511332) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 5973155865) (lf 1144026463994478636) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878649892996) (lf 1044959921408114758) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941707) (lf 3449251)) (node (node (lf 55528894341157) (lf 9372080992216517935150) (lf 55528894341157) (lf 55528894341157)) (node (lf 12322920481182758518798) (lf 999883789201260558) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2007251) (lf 138546786959365))) (node (node (node (lf 188423) (lf 112155286667292) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 1144026463994593356) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 14765178902) (lf 66526963769369) (lf 66526963769369)) (lf 139105000063196)) (node (node (lf 14026940559) (lf 123151745450012) (lf 14026940559) (lf 14026940559)) (node (lf 434205) (lf 1022405085738827788) (lf 434205) (lf 434205)) (node (lf 57731139018789) (lf 999917876343930928) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 6107127827) (lf 138546787336236) (lf 6107127827) (lf 6107127827)) (node (lf 5973352521) (lf 16846225512) (lf 5973352521) (lf 5973352521)) (lf 8389501005) (lf 3539327)) (node (node (lf 2751782949) (lf 9371954894725486215220) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412365) (lf 999903580410855438) (lf 53331750412365) (lf 53331750412365)) (lf 8121131093) (lf 1135006071070359604))) (node (node (node (lf 1646725) (lf 963865983540641820) (lf 1646725) (lf 1646725)) (node (lf 1098979476296204436) (lf 9371954909019137376334) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558312547387064346) (lf 990899680496353306) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3383707)) (node (node (lf 14161191059) (lf 1135030259721961500) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705583) (lf 16845537300) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 999907982081310788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 1946329101) (lf 7896044228741662457902) (lf 1946329101) (lf 1946329101)) (node (lf 6107553867) (lf 7969714092754625363980) (lf 6107553867) (lf 6107553867)) (lf 2089199) (lf 117656804573212)) (node (node (lf 12416589993) (lf 927843783860142138) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 7969687075554907602964) (lf 1728595) (lf 1728595)) (lf 8523817079) (lf 1144026464598868044))) (node (node (node (lf 11476885643) (lf 1035926877187244060) (lf 11476885643) (lf 11476885643)) (node (lf 1107986675349635222) (lf 1117018059967332436) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139653010940118) (lf 990896382364074016) (lf 139653010940118) (lf 139653010940118)) (lf 3260709)) (node (node (lf 98966248267908) (lf 98962086723628) (lf 98966248267908) (lf 98966248267908)) (node (lf 13356277955) (lf 16845635616) (lf 13356277955) (lf 13356277955)) (lf 15638257865) (lf 3309929)) (node (node (lf 6509830173) (lf 1008901980485746734) (lf 6509830173) (lf 6509830173)) (node (lf 121509793849485) (lf 5682263785514463297550) (lf 121509793849485) (lf 121509793849485)) (lf 130857723298000) (lf 139646903238684)) (node (node (lf 34637904994343) (lf 9298122885732774887482) (lf 34637904994343) (lf 34637904994343)) (node (lf 12618104419557713690646) (lf 990900779605344276) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2039929) (lf 1135024762163740677)))) (node (node (node (node (lf 1597587) (lf 1135033558995271782) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 927853679464792140) (lf 3288719405) (lf 3288719405)) (node (lf 9076770979996205891734) (lf 999890386807996438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1040507)) (node (node (lf 1187857) (lf 1026932871938015260) (lf 1187857) (lf 1187857)) (node (lf 1126004372998013082) (lf 1135033558256894042) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714764496) (lf 990896382766727206) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440973)) (node (node (lf 14563877015) (lf 6040485932) (lf 14563877015) (lf 14563877015)) (node (lf 118211393167559) (lf 15235416144) (lf 118211393167559) (lf 118211393167559)) (lf 1958091) (lf 3375485)) (node (node (lf 810740302977712260) (lf 7600977391653600460852) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 122609573945487) (lf 7674566188674247294990) (lf 122609573945487) (lf 122609573945487)) (lf 2023635) (lf 810743599364210734))) (node (node (node (lf 1237127) (lf 6040158236) (lf 1237127) (lf 1237127)) (node (lf 3825639461) (lf 9298276018015710412876) (lf 3825639461) (lf 3825639461)) (node (lf 103972048137830297449857048) (lf 7231844337501482516506) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1720444884832141374)) (node (node (lf 11879587985) (lf 117653784674332) (lf 11879587985) (lf 11879587985)) (node (lf 1024029) (lf 16845471756) (lf 1024029) (lf 1024029)) (node (lf 107598678076771388835266596) (lf 127555160834096) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473751)) (node (node (lf 12483518602) (lf 1144037459110920236) (lf 12483518602) (lf 12483518602)) (node (lf 14027399367) (lf 7674512144379207122956) (lf 14027399367) (lf 14027399367)) (lf 2072813) (lf 2953019399)) (node (node (lf 3825541157) (lf 9372080995515052818484) (lf 3825541157) (lf 3825541157)) (node (lf 123709085573325) (lf 999907978457432078) (lf 123709085573325) (lf 123709085573325)) (lf 8389566517) (lf 1035930177937129530))) (node (node (node (lf 1384601) (lf 1035923578652311580) (lf 1384601) (lf 1384601)) (node (lf 12819308711) (lf 9372081009808703979598) (lf 12819308711) (lf 12819308711)) (node (lf 138553499295948) (lf 990906277566218266) (lf 138553499295948) (lf 138553499295948)) (lf 3260681)) (node (node (lf 12013756563) (lf 1135032458745249820) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 138003608682518) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 127556503011396) (lf 128108608413863) (lf 128108608413863)) (lf 3490145)) (node (node (lf 2214780943) (lf 8486340039101441851438) (lf 2214780943) (lf 2214780943)) (node (lf 13758980235) (lf 90169349013516) (lf 13758980235) (lf 13758980235)) (lf 16040911055) (lf 125353251864604)) (node (node (lf 3154485291) (lf 9298086856935755857978) (lf 3154485291) (lf 3154485291)) (node (lf 14430134467) (lf 7674566191972782178324) (lf 14430134467) (lf 14430134467)) (lf 8523800663) (lf 1135020364855738446))) (node (node (node (lf 81000833945388945089052676) (lf 918836583665713180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639541) (lf 1144040757645852756) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 107762877497376) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 10256777027746147745798) (lf 1135006070465789996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161600707) (lf 1022425978204897318) (lf 14161600707) (lf 14161600707)) (lf 16712016073) (lf 3506539)) (node (node (lf 10805772432) (lf 9150548926545760272430) (lf 10805772432) (lf 10805772432)) (node (lf 130305886822541) (lf 5682272792713718054926) (lf 130305886822541) (lf 130305886822541)) (lf 130857454665904) (lf 102263641554988)) (node (node (lf 91277957943850287122169894) (lf 1116994970223067194) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748119) (lf 14765162516) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543863466164280) (lf 126452897726554))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456474) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 9298167921729048674362) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 7969687076654419230742) (lf 119311441649815) (lf 119311441649815)) (lf 136905641238745)) (node (node (lf 112159850864772) (lf 1008908577555300380) (lf 112159850864772) (lf 112159850864772)) (node (lf 16711622837) (lf 1135024762163773526) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401054597152) (lf 122060555943968) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195187)) (node (node (lf 2214797335) (lf 1008908577555300396) (lf 2214797335) (lf 2214797335)) (node (lf 55531042054213) (lf 12348842040) (lf 55531042054213) (lf 55531042054213)) (lf 909387) (lf 3391859)) (node (node (lf 123156108083344) (lf 9371954891426951331886) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854109071898132620) (lf 990874390923231246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974899) (lf 8926216236))) (node (node (node (lf 303109) (lf 1135043453861691399) (lf 303109) (lf 303109)) (node (lf 1466419) (lf 1135019264605585484) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 7969849206241004863510) (lf 66526426882133) (lf 66526426882133)) (lf 2056379)) (node (node (lf 2214731789) (lf 113255738097692) (lf 2214731789) (lf 2214731789)) (node (lf 483357) (lf 9298276031209849946212) (lf 483357) (lf 483357)) (node (lf 827491) (lf 990896383437815856) (lf 827491) (lf 827491)) (lf 3457359)) (node (node (lf 14563942553) (lf 139646433132588) (lf 14563942553) (lf 14563942553)) (node (lf 8486466157489772093574) (lf 16846094424) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056363) (lf 3506557)) (node (node (lf 1368103) (lf 98962086985780) (lf 1368103) (lf 1368103)) (node (lf 131406606491791) (lf 990883187016384526) (lf 131406606491791) (lf 131406606491791)) (lf 1859795) (lf 1116988373152940039))) (node (node (node (lf 1187975) (lf 138546786959388) (lf 1187975) (lf 1187975)) (node (lf 101716973625493) (lf 1135020364117213262) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570696) (lf 87971265249306) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1148555360443678910)) (node (node (lf 1543675923) (lf 1144031961552699420) (lf 1543675923) (lf 1543675923)) (node (lf 4228341807) (lf 124809469083662) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 999906882167013438) (lf 128108474179749) (lf 128108474179749)) (lf 3277145)) (node (node (lf 2214830107) (lf 1135043453861691436) (lf 2214830107) (lf 2214830107)) (node (lf 15638012101) (lf 5903651734897633214476) (lf 15638012101) (lf 15638012101)) (lf 8523735143) (lf 98964972404764)) (node (node (lf 11342766245) (lf 8265060181606887161914) (lf 11342766245) (lf 11342766245)) (node (lf 14027448465) (lf 14765113358) (lf 14027448465) (lf 14027448465)) (lf 16712114405) (lf 112159246467148))) (node (node (node (lf 9597722763) (lf 918833285130780700) (lf 9597722763) (lf 9597722763)) (node (lf 12819259543) (lf 123151745499220) (lf 12819259543) (lf 12819259543)) (node (lf 138553499295948) (lf 14899429402) (lf 138553499295948) (lf 138553499295948)) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 1144050653250650140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228325409) (lf 124809334964250) (lf 4228325409) (lf 4228325409)) (node (lf 1908841) (lf 14765654096) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 4228079631) (lf 9150503890549486485550) (lf 4228079631) (lf 4228079631)) (node (lf 44535388872717) (lf 990899679556829196) (lf 44535388872717) (lf 44535388872717)) (lf 16040927441) (lf 136348368306204)) (node (node (lf 12550758563) (lf 1035930175722389562) (lf 12550758563) (lf 12550758563)) (node (lf 12544308436063486623764) (lf 990883187419037716) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2040055) (lf 136348368306260)))) (node (node (node (node (lf 1138823) (lf 1035953267681312868) (lf 1138823) (lf 1138823)) (node (lf 105015105904783) (lf 9150620990736868098106) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804653068487) (lf 7231844335302459260950) (lf 135804653068487) (lf 135804653068487)) (lf 1121531563521933496)) (node (node (lf 3154239499) (lf 1135009369000722460) (lf 3154239499) (lf 3154239499)) (node (lf 136901614280857) (lf 9298276023513268551766) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025179345) (lf 6789194542823244169252) (lf 123710025179345) (lf 123710025179345)) (lf 3522875)) (node (node (lf 5972893717) (lf 112155823800364) (lf 5972893717) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 13154345028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958125) (lf 3375481)) (node (node (lf 11476967587) (lf 9298194936729743179822) (lf 11476967587) (lf 11476967587)) (node (lf 44535523106831) (lf 7010456380421731205134) (lf 44535523106831) (lf 44535523106831)) (lf 2023669) (lf 126450682658821))) (node (node (node (lf 1351813) (lf 95660598984732) (lf 1351813) (lf 1351813)) (node (lf 1532083) (lf 9371909871923351961676) (lf 1532083) (lf 1532083)) (node (lf 66526963769429) (lf 999907978994302998) (lf 66526963769429) (lf 66526963769429)) (lf 1139548161054703836)) (node (node (lf 9731956877) (lf 1144027563506122780) (lf 9731956877) (lf 9731956877)) (node (lf 8389091373) (lf 9372081032898448162936) (lf 8389091373) (lf 8389091373)) (node (lf 1859779) (lf 108863462883376) (lf 1859779) (lf 1859779)) (lf 3375445)) (node (node (lf 3959660571) (lf 123151745499180) (lf 3959660571) (lf 3959660571)) (node (lf 5436416069) (lf 1859806) (lf 5436416069) (lf 5436416069)) (lf 8389501029) (lf 3441023)) (node (node (lf 15503515811) (lf 1008905279020679220) (lf 15503515811) (lf 15503515811)) (node (lf 8781650092566125265038) (lf 96766553096206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007157) (lf 837768495663366196))) (node (node (node (lf 1187973) (lf 918829986595848220) (lf 1187973) (lf 1187973)) (node (lf 1098979476296319124) (lf 1035941170838716494) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9150593986187843141784) (lf 7969849208440028119066) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3416479)) (node (node (lf 10134659219) (lf 138546787336220) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 1130511268542185492) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 14765506622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473755)) (node (node (lf 18143888187405) (lf 7527109347266800336942) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 999883789067042828) (lf 1663051) (lf 1663051)) (lf 8523735087) (lf 5637373957)) (node (node (lf 11879653541) (lf 9371864826031473524794) (lf 11879653541) (lf 11879653541)) (node (lf 14027432081) (lf 7969669061156398088212) (lf 14027432081) (lf 14027432081)) (lf 16443547829) (lf 1117004865827602437))) (node (node (node (lf 10403045515) (lf 98962086723612) (lf 10403045515) (lf 10403045515)) (node (lf 855785096216887446) (lf 1026943867054456916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 140202699579599) (lf 7969822190140798730272) (lf 140202699579599) (lf 140202699579599)) (lf 3473695)) (node (node (lf 83572884127876) (lf 837768490630152236) (lf 83572884127876) (lf 83572884127876)) (node (lf 401441) (lf 124809335013408) (lf 401441) (lf 401441)) (node (lf 13282196222757367775272) (lf 1818844) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424615)) (node (node (lf 1288063580436086798) (lf 9150512897748741242926) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 121510062301387) (lf 14765096972) (lf 121510062301387) (lf 121510062301387)) (lf 15906709681) (lf 138546786828295)) (node (node (lf 3288702989) (lf 8265105217603160948794) (lf 3288702989) (lf 3288702989)) (node (lf 48934106488855) (lf 999903580813508628) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975) (lf 139646903238740)))) (node (node (node (node (lf 1335435) (lf 1135032459349426276) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 9372062984415078187066) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571270) (lf 87970996813846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1121530463204868280)) (node (node (lf 7600842263877932630150) (lf 963882476215304220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015911211163) (lf 1035953265466703962) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961569) (lf 990888686185218086) (lf 123709890961569) (lf 123709890961569)) (lf 3342661)) (node (node (lf 10268893333) (lf 963883575726948396) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 15235334214) (lf 1630279) (lf 1630279)) (lf 1941675) (lf 3506553)) (node (node (lf 88255274414891845003001860) (lf 7600896326860307644468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12322920480632667160590) (lf 84671925010446) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2007219) (lf 138547391594540))) (node (node (node (lf 319495) (lf 113254932512796) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 9371954907919625748556) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 1044957169407819798) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087)) (node (node (lf 10805715085) (lf 136347495596060) (lf 10805715085) (lf 10805715085)) (node (lf 1024053) (lf 1130511268005314572) (lf 1024053) (lf 1024053)) (node (lf 107598678076773038304280644) (lf 118759067680816) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 6107389979) (lf 1026943867054456876) (lf 6107389979) (lf 6107389979)) (node (lf 7047094345) (lf 5903597691702104670220) (lf 7047094345) (lf 7047094345)) (lf 8389500973) (lf 9059926021)) (node (node (lf 3288670247) (lf 9150611980239078457396) (lf 3288670247) (lf 3288670247)) (node (lf 12396576851988690042896) (lf 990899679691046926) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121131061) (lf 1144013270325116980))) (node (node (node (lf 1253521) (lf 95663551791132) (lf 1253521) (lf 1253521)) (node (lf 12819308723) (lf 9298185947122674466894) (lf 12819308723) (lf 12819308723)) (node (lf 1558312547386998810) (lf 107762474844186) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3178761)) (node (node (lf 10403111059) (lf 1144037459110920220) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 1022401787874983958) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 999913479639531588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375457)) (node (node (lf 2214813719) (lf 837765194242801710) (lf 2214813719) (lf 2214813719)) (node (lf 6107521091) (lf 990879888347234316) (lf 6107521091) (lf 6107521091)) (lf 1958095) (lf 6040027141)) (node (node (lf 15637815465) (lf 8265069188806141919290) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 999883789603913748) (lf 5839167571) (lf 5839167571)) (lf 8121147495) (lf 963883579015348302))) (node (node (node (lf 13624369291) (lf 1116991671687872540) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974287171734) (lf 1135032458745249876) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 139653010940110) (lf 999903581618815008) (lf 139653010940110) (lf 139653010940110)) (lf 3309861)) (node (node (lf 1237015) (lf 1026919677798285356) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1130511269615927332) (lf 13624713411) (lf 13624713411)) (lf 15638257833) (lf 3359083)) (node (node (lf 794657) (lf 1116988373153251374) (lf 794657) (lf 794657)) (node (lf 121510062301381) (lf 5903624714399380570126) (lf 121510062301381) (lf 121510062301381)) (lf 130857723297968) (lf 139647037456412)) (node (node (lf 26941189316623) (lf 1008908577555562554) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419007622332438) (lf 999907978860085268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 66528440295513) (lf 1135024762902249558)))) (node (node (node (node (lf 1597603) (lf 1144040757645852677) (lf 1597603) (lf 1597603)) (node (lf 3288719401) (lf 9298086866831360507980) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061472918) (lf 990888685111476246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007707)) (node (node (lf 1140973581) (lf 1117004865827602460) (lf 1140973581) (lf 1140973581)) (node (lf 1126002723126591642) (lf 1144040757645852762) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8302034753247350751392) (lf 999907980068044838) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457357)) (node (node (lf 10805780629) (lf 123151745450028) (lf 10805780629) (lf 10805780629)) (node (lf 127008023109831) (lf 16846028880) (lf 127008023109831) (lf 127008023109831)) (lf 1958059) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 918833285667848244) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 122609439695047) (lf 7969714093854136991758) (lf 122609439695047) (lf 122609439695047)) (lf 2023603) (lf 837765192095219717))) (node (node (node (lf 1368199) (lf 123151745122332) (lf 1368199) (lf 1368199)) (node (lf 3825639445) (lf 9372081008709192351820) (lf 3825639445) (lf 3825639445)) (node (lf 136904298930391) (lf 7674566195271317061658) (lf 136904298930391) (lf 136904298930391)) (lf 1720444884832075838)) (node (node (lf 14027071633) (lf 1008923970718318620) (lf 14027071633) (lf 14027071633)) (node (lf 3557138461) (lf 1022399588314824718) (lf 3557138461) (lf 3557138461)) (node (lf 130307766132933) (lf 107764488110136) (lf 130307766132933) (lf 130307766132933)) (lf 3490135)) (node (node (lf 102264984453258) (lf 1117018059967332396) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564270279) (lf 7969660049559096819724) (lf 14564270279) (lf 14564270279)) (lf 1941709) (lf 95660598853637)) (node (node (lf 7046766629) (lf 7600977394952135344186) (lf 7046766629) (lf 7046766629)) (node (lf 14027448525) (lf 990910674807488526) (lf 14027448525) (lf 14027448525)) (lf 7852564565) (lf 1135009369605242938))) (node (node (node (lf 1646745) (lf 1116988373152940060) (lf 1646745) (lf 1646745)) (node (lf 12819308695) (lf 1008923970718318676) (lf 12819308695) (lf 12819308695)) (node (lf 15034196172) (lf 999917874867535898) (lf 15034196172) (lf 15034196172)) (lf 3293449)) (node (node (lf 14161240211) (lf 1117019159478976540) (lf 14161240211) (lf 14161240211)) (node (lf 140200551866543) (lf 1044959918186889238) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 999913479773749318) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 4228128791) (lf 9150422825756193669166) (lf 4228128791) (lf 4228128791)) (node (lf 13893198019) (lf 990883186882166796) (lf 13893198019) (lf 13893198019)) (lf 16040911023) (lf 125353386082332)) (node (node (lf 3959791659) (lf 9371873833230728282170) (lf 3959791659) (lf 3959791659)) (node (lf 14430134419) (lf 7969714097152671875092) (lf 14430134419) (lf 14430134419)) (lf 7986798679) (lf 9060434004))) (node (node (node (lf 79174300680324) (lf 927843783054671900) (lf 79174300680324) (lf 79174300680324)) (node (lf 8120639529) (lf 1135043453861691476) (lf 8120639529) (lf 8120639529)) (node (lf 53332287299617) (lf 108862389141536) (lf 53332287299617) (lf 53332287299617)) (lf 3408175)) (node (node (lf 14429659287) (lf 1144013269854748716) (lf 14429659287) (lf 14429659287)) (node (lf 14161633475) (lf 15235072038) (lf 14161633475) (lf 14161633475)) (lf 16712016041) (lf 3539307)) (node (node (lf 123156108083344) (lf 9298122879135705120814) (lf 123156108083344) (lf 123156108083344)) (node (lf 130306960629901) (lf 5903633721598635327502) (lf 130306960629901) (lf 130306960629901)) (lf 129757943038128) (lf 112159112134700)) (node (node (lf 91277957943850287122169870) (lf 1135009369000984634) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881991) (lf 14899380244) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543863466033208) (lf 136347495645189))))))
set_option maxRecDepth 524288 in
private def p20395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44c23f83b90d561c34362843d08760fb45648325003a0bd458883e315aa04840774ac987da1894292851b16320fbc5718b310236018c05983ab08f502062c885991b72168427f851b0f4615ec3eb86c109e617d41c68b1f15ea02b46da8611164e044c23f8081064e2b240598b0081032c7c5938335071a168c2cc83ed08761b1438686ab07760204564841d0166046c031408186c60c8c12a801916220d9c0408abc9b6b36d4220806301662b241ff8b309b6b0e343128327159202cc0318b31088a11c23dec20503651b063de87990c2119ae36087190cd536c622280628f3304943cc47d78a36149401d8041075636d43058db115921f5a383c7210e0e1632564cb1f16320e3c56447d78b4600f40208599083a1f5c59383ef163136c601e8ae28f4716846dc8db10b3216446dd86110ae613fc3d18b018516018a3d1cb27160a168c2cc85270a3600f401d803f00822b8c5648b01042a2c6420e81f707de1e8a6decdbd01d21b0e36186678e36199a6d8c3d31b6136f6198843c9b7715cc3058dbd017e2c2c6dd8b049b7b182c2b984ff16162c146da8063024e36ee1788af49b6b00fc01e85990b4a09d26d8c3cf1b6136ce1e980629b4b00f401f827891fb0ad415c88fc8e131c54384858c9aaf176c2a383ab062e19046ab84d4966b0a9415188fc8d7b177c1f886bd09a91f0617182708f7b049c3ccc0bd00c516863be8db90b42166428d85910aee15d43078db303aa03043de87c100c634d402084e30f3220723dec7bd0f8300bc0188b3515f612d458847bd818216442cc860f03aa36cc0318d350a3616842cc84e30082189c3cc82a90f791e6659a8b0109a62c623becdb90b42166428d85911b6a369427c85770aea132430781d5018200c403187990c4e0aec154877c8f33189c3e082a50f3136e62cc851b0b2213f42ba83490c1936de05f80629b4b189c6d282bb055224226dac5990c4e16446d98db50c222c2c09382ed15e936d627c828f1b6a283415189b89b6b0a3c27c8999856e0aa44cc4db38b32164430681290c1d36c622e8b2c9b5f10f432ec0450cba1b1a6d5cdab0cb536b61dd86c51b571c343554da9816a018a6d3c12900c5369654c8627141a23740998aed027b189c09dc13d002a04ea6d1c559042d368667d85bb0a0a18aa6cfc27904e2035c08d81029acb18942b18d649a3718942f4855b0c8d1b2668d86c88d771c5435d46a98dbe1aa26cec12903aa366e06080628d1f1a5434746f18e061bc26ccc21d03fd365e18f84e09b2b1b642414d938c4204dc22b4d918e421b626adc1e30c4e08bc6ad4d8f8bb6151c31c4d8d816602526c5c31909a936260c08c889b0f21dc15c88fa9b0b01e4184836c9b07104413c4d5f877e0eaa37cc6cb0df2357a6c0c65d008935fe37c87210d4535f629f85749af715642bd4d798df614326bbc5550c8935d62ac82129aab17ac322464f8c9e1c7a32ac1e30a55112e30f844b1aaa1b2431c86550b021c743154d738e561b226aac61f08ae11542838d548c7f187431f4d71863e060a394c54d0c7d1b760bb86518302322a225c61b0e521cb432a864f0e3a1b2c22545838ca21b72225c45708aa14142c1862a888f111c02f844a9adf075c1124d6d8c4e0b74679441f8be609e220cc41f0b3a10626b5c36106be00826b4c61d0c561a1431dc61d0bb6151c31d4d67895a157418f85ef09c9359616f86469ac70b843234d61895a12c40d94d5f88a6162428646f78caa1bdc28646d18ca21b42687c61d1abe18ac38e86550d921ca46874d5f86aa153430e85810b0618e468c84529abb1c843654d5b85b60a6268ccd190d95356600e813885ff01dc17f80df0041355e6a4872e9aab161431c4d53895e12c40104d518bba18e234fc7030d3d353e22d85430c69353630e863a9a9712ac2e58541099535060f182168d0b350439446538ca61a126a3c61d1a8d352638a86ee8d7b1bc438186bc9a8f0774167821d1a7f190469f81fc9a8b0f5c1f846398c3a18e26a1c6c91a831cac38e46838e061a0a16ac61d03c20b5410086411a7f1a0c38187308cbb1c0432e425585ea0c8a125c02f038e06340d041878496165c12a40d5817a061a069c0d501a616b269ec22d053134ee2f9810280ff1564043807f0a7e01b40f2852a880300b42e480f4830717c40c143f987f210042d64d39805a048403144df895a137c2954d37831a067a67ac04105f60d64190439f873e33d4193832507360bd41c04cf586760cf41c0439f873e33d269ac03f0396018a076c0d101d934ce068812101d9103e20784090b5934c6092817c9a5f01041a080629a5b02dc0be4d2b805601fa694c1250309349e1698d25812205b2040c0b90101348e31185410b9618c2690c34b00c5347e06780f29a3b1a8428686510df91a2639586889a371cac36b4d198c9e1cb268bc3b50909340e25385c10a66340a68ac22d04a5344e25584c89a2317cc2d64d0f8c3a15341aa86390b0a114a349c6530d2534361a2860c9a1704dc14a4d09845e16b2683ccf70dad3416313822f05311a2e390868a9a07065425e4d018c3a1b2436586550c9e1c74396862b0a0618e267fc175090533f630e854f03ba18ec286872d0e421be267dc61f19f30f642294cf78e561ca20c1c4ad0abe06c427241818302015c0c14cf585f60ca2679c5ed0c95) (ReplayFast.packedGroup 6 0x342e2da842f0bf5332e18484b69633078414a4b0b8bc21ef62b086448f3702cc04c40fb83ba1bd207cc2f50649001e07c80fb000e195a3ccc4270bf51cae1a98cfa8e4318746ab471b8c3a34fa38cc03b1b2d08ce1198b0a8d7b12a435e47159b4a367a389c61b1b4101fe015807e899312ac264470b8bbe362a382c54f1a8d0b562a782d4873f01041cf46218c42342a381c4a919951c063128d628cb712a432d46ff807e1ef237ec1d50f311bae30e879a8dc7179458c44d98952136225bc4a7096d039e01280e689ab12a426a4199804e06620cbc027032d0c2e014830a80f7008c03d407d804601f207ec03501f903ae01280ea835700dc0d541a9806e06a20cdc027033506b601b81ac81d30094074431b80720c6a31ec61d0c79135e25484d68d631c8435846df8e421b8a343c72b0d0d1ae639586ea8d5b1cac35c46758e0219d2331c7010cc51a5638086ac8ce71a5433946bf8dbe1afa35bc6df0d6d1a8636f86a08ce31b7c33846f58e0635e2359c7150e251a5e38a86b28d231a4434b46d58daa1bd233ec6d50cf919de36a867684531c6c11440078e32001a33cc7190cf11636385858c8d0f1c142c6450d8dfe143232fc6fd0a1908a63438228808b197c02246598cb2011232bc65700891b2e39687210d961162394c61d0e510a5631082948c57186c31544578c3e115a229c61f08a5115630f845488b3187c22c44b9894e12e225dc4a7097512f625384bc999301046644c138076304a180c4af0601200e31288028d4718943514d8d80763632320c4ad0c812c461df8b10956f14fc55b40818c4602026bbc6251aed35563128d549a7700f469d4dab817234aa12ac04104a9353e3118d4e9a7b189c69e4d37838e34da699c02d1a6503b601680ec9aff01a469541b3807e06ca192c04106490ca6020832886470104191432180820c82193c041064d192631286488c8f189432346458c4a1912325c6250c9533ce3128cf2833f00bc0cf42a18c4e0a82319c6230c650216015808481e700b407940ef805a03ba04bc03b012d026e01d809a89cb12b42724d1f805a347a081c03d0205026601d8098812700ec049409580760252041c02b0105021e015808681e300b407840f5805a03d2265c4ab0995138e25684e289c312b4270419d805e06720d2c02f0349068601781a0834700bc0d1430f80620c3a186c03106190c4e0188312862300c4188431580620c5214cc62705310a6e313829a853b189c14e429f8c4e0a7a266c4ab0999133e25584ce8c6b188c31a46318c4618c2317c6230c5d0e6601d839897f7186c5fd4bf18c362fc22d0c53b0b41358601f8d6096bb35fc286464d83de07ac5ae40078c9a001a6cbc09300e23646039852a9ad3011407386670cb1343e29181e903ce16b467cc3dd07be00823c1c10f00521e0a665c54709ad0e6605a83991825332617d832298ab164c2cd860c982701cc04a4c0f83c60b6c10b47d7895a06c43eb4bfb8c3e18844ff4bf78b8e13e43064bf18c3e18745514ba18bca155c25684f31b2d185e30b8b9b808210621c9c351076a0e4a580ccc505e2322a145c28b160113262e38d0d0991185e2f2841908360bf419146158c2a163c30b4b67964e1292180c33f068a0c02593c4431b612c7e08e811b0c212c66220841c875f155c1d74b118aae0d641d64b0b9b4a006c06b81b304f12c06144806295f72fec5bd838f17ed2bde5da8ccb071e3322571cb9b181e058c61e4ad59886304c0b18ba0959f003c008813895932fc462a814916cd2af60b9817711a92ade2ab83bf0af520b667b86e08e3f364438f481b895a1f5a401c5e10d451efe1aa8cfa8df31be43df877d0fb70af43a347d789e6178c32047d3834e086c0fe47cb82e62f8c5ad8149188d1efe15b86f88f77155c1e2857a8f7313cc3d1c5530aed1e6e1ed84548d4f1c0c353478387c636f21fdc3fb0b591dfe3cb82a50f7d1be63cb87830df21dfa3c1c5c90eff0acc3da477d8b921be2386c51f0af51bee23484a28df300b4017822b050e0942377c557078a15d2372c55903c60b6c10c46c5809e014c11246a38aaa191a320c55309c518662f2843f0c19168625585a08b4b1bbc38a86a48b43171c27c84c88a3705dc64540818c4e146c29386190c4a1df42d084e709e6020435186c5076615cc2d283bf0c811b1601580310a4a0e1436287d28d47020401580310b4213cc3be86250a4a189c29785b90d460e1437286c50f961ee41658d688dcb0aa43e146a38efa14bc040802b005e16842b985a5077e1b943bf86a28dcb00ac01786250efe1e6a351c7831a1e1e1a320c4a7100620b43df881b0f2e1f6c0ef85db0a8e14cc1aa86f90e421a8c376872d0726135c320808903f6069c10a87aa8b4b13cc25386250c32189c38685310b4a200c41687bf10361e5c1a981df0a8e143437d87030d9e0d4c67c87ea8b4b189c2d286e48dcf1c0c373477f960a2bec0f68abc8e1b1ee43e982af0efd1b963dd82af0f091696016802b005e00c42d2859106122adc5678af703e2090c129877a8d8b2c7c588836715791aae312862704120b8a32dc54709a91666386865b00890ee66d58044810302042c885991b72168427f851b0f4615ec3eb86c109e62bd41dc860b05da2c2a21ec6e50e2a1c8a1dccb1f0b2216643608af5015a17d43088b27066a)) (q (ReplayFast.packedGroup 6 0x1c2a729c3ed08e6394c23a4efb8aaa394277cc11902053bde3a188609deb18ac6a18d569b6b11bc6da4ef3863e17bc20b4dfb9bf6214a778c5e71a113bbe70388569ddb215c70388529dd70b4431f4ee98e1e3b9e67b8e129be3336c6f88cec9dcb04dc6324ed7860612da684c6271a1137fe0e782248e870aec417473f9d9217fa199c84f10c105ee2ea884f10b23b243a1873f10a6215c21783d91cd21cbc39687330d2e1acc6ae858307ca17fc6ab8db109060ccc140827f02f60ee26f4c1771bfd216e2fd8de909a91c5e7668716909f3b7c2e5885b10a6353c42783090a6217344258ec910ae3b9476b84bc9dcb06544174ee39aaa218a770c369076615d276fc53d0c613b762788edb8aa615d276cc5ed1aed35562aa8d549c0311b47004b0b88da2c2a76bc35307b21b846b984529dab1b9c3674ed3896e0da4350c6a10dd1343618a83471a193b460e981a49d970d1c18a4ec99d963b2469188609d9f04dc6234ecd82ee39ca765c85b0b7e214a764c5bb10a53b1621788529b4308b468a824d024203ba4d6c9ad0e5d049e0938da08ca7189c3294cf58b7618aa133cec5023a040c1fe826719e93b1e27f86f900c53b1606c80db19e939ee05f849b02fd33d630386030b590c86192832119ea39ea761c0db01b216b2760c067015e34aa075c0c701d50e2e287851d07090e0e1c5851507050dfe1bf83750a553afe11a81e7053d3af608f80ee9d7715b42b3852a897f0d1c29f84be9d7314ec2804eb7892a15ea757c039006a30ba348c55b0c95146e757851a8ccb11fc676430b86161a44332444f80ba113a75ac057089d3ace1a083269d63143c28e83869d5f11f40c04ead819e03ba1bdc22b032d0dc62f8855f0362138a13bc37106f614aa137c2770b3e09ba2c6c6f10b1912fe25f830e81bb03742d64eab845616b2754c0e7000201ea753c0d101dd3a96132825b0b5909a613485ac9d47131c1884ea180d2020a74fc07502713a7603380af01293a6e0e781a0835707440cf41978bce09c20c4c189032e06ac25984d10a013a662638314935b1acc2fe45c18b7e17042d989ac9d2f0f6c1eb8a6a920f241c15d8a069d2b176421483f09d2710f425b4e9184c2097432046ab8166082435587189d1f33e420d40f9867603e2746c5db0c763784359872e9d170a8c15982b510653a2610480b304493446313822f1a213a1e09180f49d0b165c14f4e6d845e39b2741c2d10e513a061758c709cff02c404c4e7d8aba06bc2724e7b8aba14aa73cc069027139de03781389ceb058c5cc4e738b06120a738c22f05ba0a6a737c425090538b62988e2c9cdb0b6c735c1e3054119ae1a9836c887319ac21c4e698baa18f2733c0df07c2006409c4e659a1e0a6271ac5e71c69398e2ee863c9cc31c4c72c872d0da218fc2838cfa9cbf035c0814233846606cc00b81389cbb161428384529cb70b340ee8e249bab0a1c6ea4e598e661c9c31f863d0a06395e2c0862a9cab04ec6234e538ac239462f682dd0c8d37de2118df69c6b172471a4e4f8bce38d2722c6d30da21a3c3998e449c9b015c077471b8a9e1c6a725c55d0bde0c7c2704e4985b218f2723c1371c8b0b5c31f8e438c7a14242c382949c830b6471e4e3f8a5e18aa71ec54f0c7d37561158dd49c77173431847018bda158c3804e398b8a184271bc5d70e1108c611881b29c6b0a1c3084e338b9e16b2718c1311c5f0f6422a4e2d861212f2329c22d1a1e34f2286c6530a191a1631586850c7938ae687829e9c0715747014e2980ce00821f9c42707e5389e21383e481f7154407d4e25812215440ff4c2782ae056c61346878d0e1c72711c12708a2016c0c24e219a86115a70fc5830e2d3876116824e9bdb0f5c6f64e1b8b76370c6a1872a9c3315942954e1787ae0f92683c63d1a0e120a11cc6970d661c241f382390bfd385619b81c507730ee41db4e1385a218f2708c6d10e6618f2707c5d50b623402706c52f0b7218aa705c071013538260358d2a9c0f0f646fd4e05824a018a701c31f075138062f4855b0c89340668084530a0a141c31586850c7137ee2dd87131a02114c3968dfa9bff10a42414dfd99ee114c6fdc5070c7137e60c08c789bef139c30646b5861214c42df83d707ca1ad435786e70d5a12dc1f88df589ce0c5c27046b78d6e1c9a6f9c0b5042d377617a832089f716c42ec8ddd084e33ec18b86cd09f613826e7c5b307b6109c6a34c8188b6373a63fcc8118fe0e3c5d24df187c62ffa6f7cd5d08a537b621383f09bd715042e5862e9bd31ae438744fb8d66139c2fd44c989f613226a3c3091a8d379e03780929bcb193c3884de3825211426f0c5b309d217f26efc4251b2b1c4c6ca46f386aa0f6c37686f31aba1aa435f8459072e058c1fb4ddd87b6109c67d83f10d761b326edc13118813766037809a999714c46654d479a8e1caa6ebc72d1aba1caa6e4c17502623722389cd5d0c9e1c4a6eac5c9049d374e0bb84829ba30d441cb4dcf8a8618ba6e6c06f0129372e24b86149b931154364c6c90905371e25b83e51b8b1adc3744dc38a6a18aa6e0c173190936fe29a8d9f1b7b350c3154dbb816a02626dcc5430c6136d62b08d549b6310bc2404da1817e05fa6cfc3db1b2f0d4c2294d8b8ac211b43224d79839e06926b1c5c50c1d355e1aa84529a8f0f9469fc6970d99) (q (ReplayFast.packedGroup 6 0x740794f9380b6017c0be4f918bb2109c2ff4f8f839606ca7c6c0bb1afd3e2e08e81029b1b02f40be42138426363410c4f89889a0474094826e8e0f187c1ec87069f0f14fc2ab835916220ea476080af07093c4e1ac853f16223b041c34def9aa20f6c6f7872c9b4301a404241ab845a36840688d150356093a6d0c22d1b42067c02e81d11e251f4e2a985790fa619027c2c11b02053e0e0f18d3c8a1b154410e81dd0a193e0629785b9097114361aa850d1c493afe7bc8ebe9eff14f4351858f0c613df615a82b310713d0e2a780911e8635327bdc22f053d3de600b801b027136ce1e88db2831306d40c44007806a001a763c4fd1d8d38ae3138e2a9ccb189c732472189521c82036c12100d9343e3138d0e9c2f16ec70b4d478b7e351a6dbc03d1b6d131608684c49c6712ac7194e7b823e39ea6f0c5d71bc13cb608b8f2c9e530d1c794437b850e0dea385c5490e153b7629d8edc9cfb17c473e4853839e067a381c5db0e05196e2ed865a8dff072437f484d82f62132348c11f1d4d02be19d885280cf02bc03345e98bd21a426eec33b1bb90206289808084ab0cec12a4d37805e34da682c2dd1a093c6e0878f1a9eef17846bb4f7585ba200a186c30d09c129be48f853314de14dc6918a70935b26b431c4f73858a3dc62f686469edf34646a643978122154416c8d4d0e621a0c35382010a160e5a7b6c34d08a1360e0c181b11b05369e0ea8da695bf048456f4f6b8176021a56fcadf080136462b28de68997018402d8559044908462e384ca83cb07941088d909ed302d41ce8dcc9ecf155c2bc8f658a2a0eb274cc3471d313d8e05c8d7e9ec302ec1bc8ea0841f083c2954ea3833e007c7514d2183ae348203ac07700ea14aa7afc55706b214fc2954f5d8a6a0d4c1b44db7823236da7adc5eb0d453d6629f835916223d5e1058f5581661c627a9c35106d13d462e28c809e9f16542ce86109e9b0cf41914f4b823e05f275ac05b1d693d260488b8917820fbc5de4f478e4a1b9c25e4f439e8605b27a2c0b11b993d0e338873299cb02dc6bf4ce1978233941c78ce09e830c6427486bc8d8f3604363843a9e7f14ec26540dd81be0372788c0bb1e2105fe24b817e9e7b00546954f3b82523caa79cc34706213cde1a0832490a304a4305834d0899020e05b80828d33214434c4f35816e34aa719c22b1c650c3617a833b061901f6055836700f9192e2f5846f0c953cce0ec80629e6313e429d85769e5f3b0c0814f2d819e040a130c26104ae16b2795c1d905213c5e0688f16801300240078062848b0914077440181a603ba124c05700b61142078c0f1048b1004069406d81e2091412485ac80d701ac036852a9e4f100c7934f29898e0c3a751c3471d453c56012810f066a3c52793c11d1cbd3c9601580b700c5192e2b0864a9e470be41894f218a761bba1d0c3a1074a14aa105c203041614aa262c0c90482039a125c4c504953c7e08e840302053c7600f81a09e3703a436184369e33102c06d81029e2f048c0774d218182348256fc24915712ace0a9814715651bb61f78ade8dbf1b7c3764f159b0219a40744e9b895612c474d4f1381de093a756c1171d593c461bc80829d530a7c1714acb82a2051c565466182423a9a2ccc5990cb219843338ea8956305445584f0f801e011c0414863848e218a033c067012d2ac60a98ab09a770cfc69d4f0d828603243c14f0580b2015c1484ef780be01841484eef893218ba776c11902f93b8e08f80f49d9303440794ec589122cba74ec3431aa53a5625584ad03b2140402f829090c712ac25888628737166c2d384ad095e107420d839b0645394e1a685009b8f14c41848dc69c9f2c341f18b249bf70e7474e4d6d87b611526a9c4ab095e0c4236ac6d5008934ee25684af07fe0c923a4c7470e92018a590c343061d215601688549573048407a46799572053c5684345895612bc1a283108caf19e432b486383a2068242ecb1316420fbc56d485581a201a46a9443986aa115a07ec2910bea10e407e465d8cba10da10bc50f0a2e085a429c2f50621105620684150b59214633380e684d334ec134423587b63a520f3c23503ce0a62417c0b901820e1236ec5710ad614aa0bdc82f02f6218442786dd10b105ee42b817b1bf62152425c3db08b11d162aa8d6c8e7f0d641df8e0282f73bdc4178ee30a7a05ec784885e834b07440d2417b8baa17d4427853d105e05ec6c7863910ba15344288e4b09ea18c418f85ef0b2a3bcc210811d08a105ee39786b302f6212c2ea884f10b209f4762417b909e216429e85cd0c5e214c217873f02f60d8c22f473f8e821d146c78e6910ba0b142f7865282f7175442788591d921cbc39986b30b061cfc2fd848305ce05ea417cefb10c620bc727885f1ca63bb476f88609ddb3bec4318e4f10be214c2ea8eee9ca717542e68eec9c9f1d143a08e5310aa20bc313822d0bca1724687829f1c9e37542208ea6905f212c782885f105e0b044308f0b8a7a3c262e286309e0f154c27985749e0b3bec43185d51e0a3bb677688609e0b213c42c8efb10c6175413e8f030e5e1acc762cec50e7d3c0e1688e689b2b10bc6ca4f018a7a38ea77fc70f0bfd34062f382728aff17741ed8d008afb15fc287857c9ca7394c427886110ae37ee1ed8efb10c617746fd4efd8a7e0f2c2ba470b8952) (ReplayFast.packedGroup 6 0x13c42664de589d2379268ec3511a390ed61da8f5296bb0d445ae4de59bca342a6fac46b1aa917be2f78df4861f14f431a42f585ea0c3a772c55707553b862738d0a9daf15e41c084e71dad375e6eb8d4c9cb73fbc6a94e4588d212726fccabd1bf1384629e87ba9beb0c7c2104d538a9a35324b8c54f12e134fe0a68b5a92e315344b84d13879615f2679c09117691c262da8708830f038c0c34c758aae1022503c553140d317e2a9893c97d316d46794687894e1a1c7064b658a7a172c1864a078a76281a596cd3d0a2e38ea552c54f0dd634646a84a93884e317a52ac3bf1f0d1c261eb8708810701a40414a3787ce34fc2294a0789e215da501c55106a21bda4fbc3551f91191e2f686470c92158423949b58bda1a8a4d7c54d0c711c0e2748702930b24f436649818e4624f62ec842707ae1aec35983f11bea1e6249dcd431c5d24be7b58f990af5226e3418fbe8ff300bc01682528ca7173475542938ff2175432989110526194c3fc85d51412226a488cdd71c25194e4978653056626ba329c9110ca61fe42ea893b1412235249dc65307b2383c3fc480b843a396a186c55306191fe63fc89b510151fe63fc89118b9a281a3fcc93b13ee24f43fc822d058a0a6c0968f83052616d44c08f9b0da21c9c48882cd130926061668980927b280c55282bb1279280e329829308ba27dc3fc85b51ce20b740968f9b0da236840c0872716ca31d4488815311a9194e3298a9293ef0a4c51b89b59df61fe24d9c5cd13691fe64d98b2d0ff1271e2788e4a936726cc3fc430d89e20c3468948bf826e391422a47f98ff222fc14985b51a4629545f489f7138e280c545c53106120d4c2aa853d0e561b3c373869f1516332a5f4c5cd1fcd2a567658315068615d2545c4e71dc12a0e368872a94ab22fc503c293136b117c319498786123eaa483cbfd19d60f8c66c48bf9dca241a329c2bb125d0c7670886ea852717d418e84470526060432985d505a211d445f84270baa18f4641872f05da3e4245fc8bf14122a0a406c3bf1fb23e8a329c2930bea0c742238a8b084e06046e088d6863b194c18e85d5101a26d44c349ef8baa281c70949b594120acc41f4987941221c2406c9af056a232218ec9ef0639194e6a9831d0526194c405c9b5056a235a329ca951016203411786230be617346878e2b1ab6194c7bc8987058a04b449e8fd7043a07747af8be914a93fbe68c8d56965b17545964d5385261fe42ea89b3165b27dc4438a099c2604c4503cd191c5d26ce26182a5125d1fe609d818114123f8c46b44c3826e39147db431d85261fe418e85f50be611847728a07045e3fc42308b2b165a14fc32a8f59077e155c55b853f0aea075c112805b008e20bc6a984c292773fbc4d982b31275130e313853f0a5615d42bd8d0f03ae08942e884c3105d0c761498ee50bea1184503831d1fe30d647acc47719dd0c765968b2b0a7e195418e8cee8cab156432a4a0793ee281c7f88a089c67072411244099eb22ada18ec53f0be611dc1df8557156e15d47aa81d70756102418e831f1c6614023fcc80b10121fe47f8c5d51c0d3e762138dc09eb70f8c65f4ddb827605cc0988c469b7b32245fe814f16dd27be2a18e3a93af36f43df429393ae0a4c7f88efb030217d422389ef110e04ec21381731bb5275e6da8f5b058a0a4c7f887011df6221c4eb895902623e727f8cefb13ed3f9e15182a710e13f8e0b9812f188d0a4e0c0829302763f8c7f88137188e05cc15188709fc73f9c29f8e3b1fc53fc615189ae9fdf0af415b88709fcf0aec15e883e9dcb11841498fe702763b944644fe391aa05cc14988d508c23f8a789c3bf1e253e8e29f83bf1f4519fe33f8e2492230aec315853512213fb61df835907093fae09b8e2f17d21b4c17786731a4d3fa61ec8dc88d931b243df4fe7852605cc7f14fe5849a2b7c129414180ea05027f1c181027604bc6214fe18d9238ba7efcdd3026e1b646ae8e2e9a3b34747a94fdd806200bc2674fcd8bd6105a6a3c3d91a8d378e77b8de299e70f5c67943f387ae0fca7c8c6b31f2138de2548e368e13109c3cc8fcd07c917de34b85bb0c36129c66583090e1217dc1f24fdb8be6343a7eccec107553f5e2c984ab03553eae38e8d731f360f6439186970e4a1a7c7d5866a9fab350c7064fd3826e04bc46846138bce172414386129fa30c247a94fcf81ca1eda7e6c4e70606344a7e5c5e309c13f262a886f49f8f050c1f34fc5807e01042724fc380c206ca7e0c12d1cd93efe1668e249f7b05cc4664fbb831a06ca7dcc02500520faa7dbc1371c5d3ed606980f28fa717c43e94fb38a6612da7d8c2a711d11a86350866a8f3316d43cc4f918b6a3e42713c3d71c4d04fe034813e9f5f0c441c14fad8be206c413a47998bb21e627d5c14907d53ea615388e499e7109c1f346f386321bcc38543bd86b20ef2107c359041e0ef22b1c56305c233ca7d3c12f026e233a7d2c2a7054a211a1f9c5d907e53e8e1ac8386828303740a04fa19e0a34c27cfc05d00ae08927cec3d906aa116436986731a4b05cc6924e6b884e2a425f4ce251c5e19fe6ae867e96c3075411243bd877a0eb21becbe9189605245b0437386e60df429542df85be39aa7cdc3d91f352f6e0b98bda9f370d4c22c4f998172021a7cbc50f0a3a0e0217bc2f70625356600c8d589f2b)))) (q (q (ReplayFast.packedGroup 6 0x163c3818de1034e09ec3e0408d85ae173437880fb0daa165c2c7808d14f61c0c6f081a704f609d407b817702d604bc45c408d8b9a25e43f487ed01f617542d7859709a20dc40c181b109ce17f42fd8177050209ec13f843308523eb453180f7082235c40b78ca3148e023432b81ac8cdf0dc44bf461d939203ea277cf0301f50cde2e6818108c2322216fc52f19e9077e232849c81f71b540ef8a5705be077c07d83370b9213bc4f482d11dd6141c1f5450d863e17bc7018e7d020235aa277c1df01f60b7c2e482d11c823bac28383eb1ab625da1f5ccfb0da2396216fc5c9119a0af40ef40fb81f62522161c3091a3903ee0ef80fb0b920aec49940fb8daa077c297861b094e1724161835505be0fac706872501f6248a1f5c2c303be1b5429785af13ad0b7e19b82c30daa077c29785c90b5e165c4eb835512ee27a416f8e0d025a388219bc2a903bd0b0e0ef82a90b92077c507833703be173c2e482c305ba276c2378e1b14aa272a161c64b05850cde0ef82bb07d60cdc0ef85c9127213bc49643eb8b920fac49144ef82ee377a1f5c2bb03bd0cde2d785c90daa077c2c78d8b066e3ef41f5817311550fae297817313ae22da19bc7010b1e362c0ef85c905860cdc42f82b11df6257a19bc58f0d460b1436a81df0a5e129c2e48091066e13bc1f5816d026e04c444644ef919a0ac44fe43eb8cda3574337861b0f7e27dc0f089e8858722ac161891a83bf17242e681df1f5228520efc5cd0b92077c55783378b1e0b7435141df8b92173419b8993059e17342e489470b9217340ef8a5b15420cdc4c9861d0daa129c299850c83bf17242e685af0daa208c4138a7f03be2a840df8a3d07d6285419b89930b2616447af81e9128e13bc7e48dab156d13be1df83590aae14fc36a85cf0b5e164c2c88303015e0eac7aa857909ce39044168fb287d717342e481df066e264c53f88e5154204bc71786d30da21a3c39986210b0e39221b6c5010af90da61ec830907d5062633e867703110cde2e485cd066e285453f84c315410cde2e685c903be1b542d78aa9154229fc51e8827104606fe1a983d90a620c2430e84a71a2e1cac6a386cf0d9a1b9c34f86f50d2e332c1b683690a8e0fac0df83370156043c2774aa983c6077c30e85cd0b9229fc36a84a70b2616447af8a5b154215341aa87bf0d9e251c29986f483bf0b442e485cd128e07744c981df142a076c284850b154229fc1ec859705b60a8409684590da22a9e399863e8d430c243508e2c94ef01e45b44a579fea1cb2509c0af19b928462ee8e06941f0aec4914a0d87b63bd2379c5df0de525262e485cd155e239c16189489417186c25389f70e4a383214ac58b052913ee2d7858f09f624f42828a098e4618aa502cf9b1a863f5a4fdc56f0a551b5636a85cf13f60aec42049fb857a1b5249dc93b19e927c629f865493cf0aa444449d99d9a1c9a36ac5cf0b9a276455485c9154e29dc36a82930b1e1a8c54c8a7702ee10bc7f0813705ba28324ecc5cf0b92173453b86d5154e0a4c4e4c5d5085e31824c5c2db05a237e236ac5cd0b9e29dc2e48aa711ba1b545548a990baa2822375cf6f0dd51b562e685cf11ba29dc2c78d8b14ae1b545068d6513162a640988e2f0da619cc445c2cd1a491b562e685cf14ee1c044c5858f1b16295c0f082d31fd62a62264c5c7099118d627c857c899315542f084c889df1b54277420f841e28446838a050c6a37ac44589fb027604c4633848d02e6311a31ac20f1422341c50289e7141618d45078f510b8a2724184888b13f604ec39581310da2315c3998d0d0ba627c231ac20f142214f44ec8a130baa18d46838a0513b2284c1078a1113ce116c4e4891113f5341e23e89fb0276222c09881750302311a630c17705a2341a4f8c9d91c26284a4ecc9fb13b227c44f38c61140a10941eb8f309a2f1cac76a8e2c98c3083c50889fb13b227c44f3888b027604c46338c650912116c63089c9084e283c2f0853d0aaa3fe45fb8a9518ad27664ec846b13f63ff444549d9940a27ec6da89d9041e28444f387bf1ae61b5c7ff842f141e171468b8db913913ffe4f38ff38f7e35cc36b8dd29e633724445420f841e18a4230820f1b12083c7f98a04841f3cc4509820f13e2279c2ee8e0713f53cc64fd89e7041e27c41eb8f31139216ec389871112ba276477a852d0a5e282c1e585550aea139c27c8799141d25762368ed8841f083c6fa8a12841f3cc44e489fb13ce1c4c3968e4112ba0b44741853f1dd63ffc66889d90a8a2cc4597820e9e63279c7eb871d1ae61cac4fd4d9d867e0c9268bc1771a2d132629d84f91e622fdc26485751b3a183a7ffc46908d627647418a129e670d2c7994ffd827604c46334ffb9792057461c4def8a9a37ba7fcc303061216845054ff78bba39227fac64f1c1918e62ea86389fe705e44454ff185a222427f7c0b31eaa155c04c4fed8b8a18ba7f3ccb717d60f8c6554fdd877e155c6be4e1983c638627d5c53f1f553f661a986f48cab189c32a46538c46194a7d2c2a91f4938b62df8e2c9faf16ec6e14fc98a7e3fb2665c5bf199503f608480fc847316dc11c4fbf89ce13a42708aac9d6314fc2bb438387960e1c1c18eb106b63ce477e4fab879615ea7c8c2c505293e1e0488bc29ea7155477e4de59bca38322a0c5411fb90ed618483b4899b) (ReplayFast.packedGroup 6 0x64600386d50b2e164c2c88f5f03220e545298e0d0e3a35cc717812d026e0a7c4ef43958daa06440038e0d0e3a35cc3df82f7857a23420c8c191025a173400385930b223d7c52e82f70da619cc2cb88e902760a641628d2505b626520c8c5cd000e165c14f8fb11431061e04482930a5e33d439287230dce1a5c3598f811a1618040c8858504f6061c1f34357852602246e488e8860314cc4a542f78f7e2a8a13fc3d91b8d064e0c98cca819b001c2d786d501f60c0413f8357019a0a5470d83531c1a1c746b9842a819b13b427484eb046e28ec410881f14fa0c241ec852f1fae28143928723130e1b9c34f86970bee3d74335836907ca0334055810f1ad109fe36a80fb09d2001c54f839506ae0a5418084e7000e03ec36a82f71c9609fc54442f7872a0c041ab8295000e0bdc5294395800e29b21abc6d5060214bc07d84e909ce001c1ca835714da2a7c2a983f719e910ae22b813111750d5e36a80fb000e139c1808395085613a453e85530a7e3bf42ba8a7307660d5c242442b8daa0c0407d84e9000e10ac2ab85530ab229644c8852f141607744a2442b81f6139c1ca83010daa38341fbc7270b0614fc77e8575052602241d9848687eb20bc1da439589ce0e5436a83010a5e03ec00385af1fba0fdc14983f502f223421fbca7302f222ea1fac29302f2275c4574395872a139c2a98efc876b164c2c8838500d634aa1cac3010daa03ec2748007153e29f41ec8fd5072a355c52c439589ce3f721b2c5d91bd90c0607d80070b9a2a04180808905261b542748aad0aa6139c551836514ba1efc6a38d73052a1b5c29f8575076636c21b2ce4b1fba2a446e78a3e8603001c2e680fb0daa13a4556855309ce2a0477e8a3f0b1e0e541da8a5d0b9e0c040578364876b392c54884270bb21ad21cac6d5000e173407d83cb147e14c41e28a5d0766173c2c78301015e139c2748aad1502129c1ca8fd10d360ed41b8899503ba280a1dac309161d0e5600385cd12950d9636a84e706120d8c00385cd05ee23a42be894b1f3229da180c4e9155a154c7df42f781f61b542978e0d0e4a1a7c1da82931fa20ecc18485cd06c6173c2ca846519b20bdc189831500b6017c180817d09490a5600382d5146a0b540038295139e173451f86d51c1a04dc38e8d7307290b561b2829505aa0aa44e242d581f60b541fa829306ca0a5436a858f1c1a1c746b987bf0552362c4df43f5852a2704154836485ab0d9414a86d507ea27045128e0d026e1c746b9868908aa364c16a858b0a163e421fac36501f610bc36a839793b20b7a1b2c29501f617342c78a27139a0d9414980891fbe28ca1b2c55b06ca28b451989851f6d0a5600385cd052a28fc2ad8e50852b001c14a82ea872b001c7178a2885d70aec48a42958daa14bc07d85af0ab60bac14a82dd1c1a13ec4eb871d1ae638bc09888930c96225a1b2c46b0c890a5616e82eb0ab603ec36a858f0bd238343918727127a160c14a43578e3e3832175c6d505ba383438e8d73144a0b54098889485ab115422b83db06aa288c3258a1a852b28ac2358293050302246e9427f884e07ce1848fd70d6e385a0d6c4e910b5064e21e8fd68313155c1d4416f857a22ca0b5c4ed037a3e02047cd731bf902363df8d19135d02262178292808b1b9c665400782de001c277872d1aba38bc096808f0b9a05ac09880fb011a0a4c39587bf1cda0f642298507069e142c2d7872f0d2e3ee435987310d061b9c36a876f02f62284456884705b201146cc83cb0aae238404484e90e41023e0b7816b011e001c2e684ef0e5a35747178131111d05be0c484ef02d617340b78d5b130506260b5808f0b9a27fa0b7c16b0b9a24d416c854f0e5e1acc39886f10d061b9c0b580fb011a001c14985d50daa129c2e6853303ba33f41a788051002011410e8d99153a389404484e909aa294418b8557078a0eaa08ac54d0a9e2542047c2a70b9a0aa400384c3119d001e04782a9011e001c15e8880811f001c2e689eb0b9a249415688b8808b0b4407d86d50a6617542e482370b5e163c2a781dd0e0a36640d3808b0c82139c27b84f50bfa17ec7d984b90312045413f83310089001e2e6816b0fd2023453880fb0baa1b5425385af0b1e0b4427787310e5e1b9c34186bb0d66356c4bc854f02de29ec2a989250a6633f40ee8705043a36640d38e25011e022c32084e5148e139c18b831f14d617f42fd84b914c60d5c13f842b03260f6c00383f682df173407d86d51ab625e42ea84e9124a153c16884a70a6633f40ee821d069e36647128089148e155c1e28720811b023423e85cd02d6262c07d861d02d617344bc8e410e6a1a4c39985830e621a0c37382d90a9e1fa43f685d50daa129c2d7817718c212142198435124a14cc0ee8d99043a33f4048808b05e617e413f84b706ca0ee20b5c0fb0baa1b542d7852f05a21a12046c6d509de295c30e84ef0e6619c4396868b0e5e1acc35d87310d4e17344f5808d02d629ec2a981e105ae03ec2ea85cd0b1e05bc27384e309c2069c18b82d5072e291c7258a6308520fd41f88163052905be0f0854f05ae03ec2ea85af0bfa17ec13d816f034e0bac38d416f8b9a03ec2148a630b2e163c2728275062e0c7c07b8a4701220e5423f816e82d713bc398872f0d661ccc338861d0b9a27ac04681f30de203ec31b86d50b2e)) (q (ReplayFast.packedGroup 6 0xd6c4f840cd9ae633dc22b84550a0e16146a6402180d20082065cfe5000f08dc2d786d501f6061c06685d907ae109c09a861f000e14bc70686870e4a1c8c38e86e70d2e1aec3598d7304520f941f385ff0bf60c14065810d09d21efc1eb83f11c5e0c6c0988698800f001c2aa813501f603340c3842707ae172436a85cd0b5e164c2c78d770d46373c0b58d8b02ea287c101824882eb001c2c785930b5e17342e480fb030e033409a85551aee1a8c0b5842707ae176477e84e70bf61c446ae86b102ea0d3c22941758aaa3eac1e5853f0b5e0fd418183e482d7109c1f685d90526111c2398ceb08ba14fc7ee8ab706b20efc27386ab0bf60eac38783170d5a08d209ac007026a156c0c580fb019a061c2e6858f02d629447008293127a1b6c0ba88ce82d7163c003813501f603340c386d50ab6260416f413581f603340c384270daa17340c88293026a0e5c54e4135830e064407d80cd05261b542e684e9026a05ac46741918316001c2e6858f032207cc6c58a5083e703ec0c385d90b5e033421386d509d217ec388864f1c7d06466c58a4e831703ec0668187084e176400386d50b5e080414a8293032207cc15786b30bf6139c7a9818a855f080436a852f0b5e282214ac427072d080610085cd157a0cda100c0070b5e1b5407d80cd030e109c0c885cd0b1e2a7462f86810d4a1a8c16285551df60b844ff898303c215440488e250402086c0d38fab09ca28cc18b8dd082eb05d473742498b9a0a5451c42038a923d020c5c00705aa28c20c3c249019a080c36a85af07ee03ec06681870526001c6fa8249000e062c16e82a913d9080e07d80cd030e0a4c0c5800705ba0924101858f1b16274c15888a48493001c0c582e105ba0b1407d80cd030e0a4c2e6858f1b1609241578df514950abe6fa89f512fe07847f5424981f603340c382930b9a2a1c101cdf5000d062e2c786a3000d061e0c3818b040603ec06680070daa092409a8d1b150909262e68a86840703ec066842f0daa17341018249153a175c27487171a15092610180070c9603ec066842f08fa17242e685970b1e17a46c1898314a202440bb82cd055e0264058824918e50abe5d88e231731080e36a820301f508a618384eb096d062e36a80fb0316080e06682df0e4e160c2178dd2835315546be418b800e0b8416e818703160e3407d80cd085e11f400386d50b9217345fd898313fe07842a8809102ee080c519851b0c8614fc0d48dbb0f3615ea0d4cbc31c462e920c5c007030e17345288db5150d061e066800701f61b542e682370b5e061c0d4852f1c1a275c0c5872283530b7421781a904520abc237851a855f3f7c4fa42299fbe27720d4c42f08fa2af43644187819a03ec2178ff30352033407d86d5046e16bc0c3818b885e0f6434b83e5060e0f9c6a38e0d1b2a1c4c38e810b0db235cc6d88e2f015a3f1c06480e70cd21a541db418781f6033421783d90b9a062c07d80cd085e0f6400385cd030d06a606683d901f610bc00386d50b9a1b3439187bf05be061c0c5cdc91159061e3258dc91189033616981a9019a061c4f282af123d061e0d486d501f60c0470687270b061c746b987250de20334154818b1ba62784211818713a20d541148456830f033400380fb0daa1654237864b1de63f3410783170bae13a40c382e112a50c061ab830105a603342e68177027622cc0c0812f08c2310a180ca6705a7033418082d313c50c0606686d5000e06a418082a90a5e16bc6fa8a0d13c10d5e06689e286030334003858f05a6362c4e842d3855206a2114c131110106a62e6822912f203344f582d303c206a4003858f1bea29ac5318d8b026e3a5c5238355035a1164177867e84531c0400341a98b9a001c0d4858f04521ef452342298352173406689eb000e08a42b18978845329c453582d302ee06b2101c4a70a622d741c941a98b9a29c406689eb000e29ac0d4846f148e0b240bb81ad0e0225e20d6c13706aa349c3368d5d0d1611642c58b188353173453580fb14e2298c74b84291b9222e20c8c5d9063215240d6418b9c1a1c9c2c18de8819b3bec003c0cd000e22ec15c8926830f152c26a416b82ea1e6470f8e6e826b175c6f240cd8322186c0c380cd000e03ec36a82370b5e16542c78e0d0e4a1c8c38e86e70de21acc6b98ccb1f021e6414a8a35145e28ec1ec87bf0bae378471b8a211bca17ec0b5818b0526108c2348417062e135426c85070a9606a422c867b026e04d41144191830e033400386d50b9a28fc66586e11ae62a8c7cd813111d1061e06680070daa17342d78203154614bc18080070b9a080c55181910a52147c29f80cd01f61b542d78303030e0f2c1fa857a86033a4c706420386020e541df81910a5214fc066800701f61b542d782030a5e061c70687130e4a1c7438886e71ae61e6425b8e2f06060e147608b1108d204c4463420386020e541df83d9032214a428f853f019a001c07d85cd0b2616441ab857b081211a454884270bb21e6438786ad07e20c5c1d582031fdd0d5e00385cd07b20d5c07d430187b217340c8800701f61b542d783f706ae001c2e686d5060214fc1e5851f0b9a15ec5f8852903b60ed436787be876b0f2c29f80cd000e1b5425385cd0b5e1b9c4fb84b7132a0c0c11183b487ef14bc4eb4395800e1b542e68a5d1c1a1c746b98e31115d) (q (ReplayFast.packedGroup 6 0xb6016802f1926090c5f641e5899a0794028804f00a6015415c80970e91133615981e5899a17642d08797012e14f407281e50ef61e4c2d985d50d8a17e22d0c4cd0b4117e613e8e490e5e1acc2fe8de109ce1e8c3c845d9812e03943bc879d057e1d0211ac55304690cee29d833a899b025c15d82b70ef50cee0178031099907963cb81e50f110396072877d01ca176419d85a19e161e5a19dc5d90b42383438e8cf701ca0cec3eb8d8f0f2117de29e8fec8bb30acc2ec45a181ca00c42fb85a10f6117de159878901ca00c42d0433d8a72361216ac5bf037d039616a82bb01c90b563c2833b01ca0b542ea8e070f0d0b5607282bb0f250396072879301ca025c3bd805300a20a4413e80e5067a1e12072c0e51ab61dfa072c0e505aa014c02885f7046e0a440ca802f04fa324a16ac5f7032a00b401787e705aa1d9a2fbc0970bb30a946ad87ae81cb079407280970f6103960f288130fc20144029823704fa0a440f2802d0eba03945f64205840a09d22e8ce6d045e35c40d885f10e2916be5ef8b55029231022a0c1631829137e2448644874b2e9460b8163188d0e861548b34872b30ec73a8c0c867b0144016803100aa2fb465f8cc507c6330c660848908a10cee3808d5b012e1f0c15187b685eb05dc62342f190521fbc02880530f6e0a441ca827d0eea0144027802d02fa2f6a106c5bf1b8d07b61848d0283cb172c2a04097800e08ac3fc4073807e00f42d5859d04f100de039853f00e63abc29d8097041a30c401b8c1d00e614ec69b8c1903ca2d141b387810f9207b425a8c210ade30da106c037183a01cc29d8d37183207945a28eaf067a15c42b682f5184230dc61681ed096a1e2a0f2c0331d822e2204bcc2d06760bd2039c033171201cc0588c150166308401b8c1d012e09741788c24812f00cc5c48073016230540598c2105d230aa039c033171200dc60e8eaf15ba2b6c0f28073074a1c62039c0970032005c038807309be3f0c19141e580662e2401b8c1d1d5e2b7456d820d03ca0e8404a442185a20b244b143079d0e001c200427f860e22d211cc27f04722244210888d000e2194440888507b209f416942399102001c43285d904fe221c2d785c50b9622344448089110a08e4545887c84ff001c43285af0842223413e827f0baa174444785cb1102222444289111dd221f46f085fd0a860f2c10784e71db51746210888d04fe22042ea8e071109108600388650b8a176213fc8911bea155444288830bee220444485f5000e164c2c88dcf0ba221f413f853d084117de00388650b96176615b888e88433eac035838284ff09fc2e2888d0b96222444288810112221c22f823987b2187c253800710ca108444885f71106176411c86db1ba517de6da8ff310fd10861ec85d5011a023c43f870f1dc23f7213fc5c5111a22042e5888908b6221443e827f1b9e1cac44186d108d211ac399887f0492224213fc8810b96222422d887d061218b42e2888d0b2a163c210827f0bee17e450984168bef2204444887d061213a41078553152a336a13fc4210c5a171444688810b9622242d784230bee125413f84e91db6083a2fbc4210b8a223444085cb1112111c6aa88910baa33c4274820f1c9621fc04688848843171444688810b9622242d785950b1e139c2fc8d55112217542fb8423069a09fc7b6805d023a17ec28084210e1e0c7c67b89af10fd17de2e584e70bf2220400385950b1e105c20d80af0bed17e62e2888d1102172c44485af11060f5c2138dc710fa116c2238cec8bef347c6f8427f88b6221413f887c8a1f335c1c78cd4805700ac25884af0a1d0e6e2cd85a7083a0cf41cd45e9895a12bc7a645d78656360227bc0b309ed072e28c8523095a12c40e581b31a6a09740608df28b9f2b9c0a18ad08b9b051c57345c9807200dc57e458b96461bb458a456383b234e2237c5190a2211bc2bd455b89a21fca1f2cb0d0a3214441f28e9d0ae9154658d838f1625008601e80d7004114be2cd85a70a3700f4020841c8a1f00ec714450b86f23daa010c4b1095e00ac01042078392081c6b044fb8a623b4a032c06500f513de1048de689eb02dc69844ef816234c2276c0c71ad1138e271815702b22afa275c05d02f913960588f4a89c72b640b18ac289a3134459944e18a5e16e47a38e0c89b30fbc36344d195fe134c58b44c38a4616a425584b10b2606ac14f44b996662c3425a8af8896f2b4c7868aea893702e4004c0091a55121e28885930c6111be0eb817488b314642888574887b0b146d244358a3214442bd44339c9e2b4a215cad71582057457243f5839a06ca093c49b024d0f9e2cd85930c210f9625584af1e710ede05b8f4a876b2c241768af2872f125c0c041f38be60b740f943959f9e1dd21c9c5170a3e15da1abc0bd16c10cde1a48db308a10c6e1a48da8860f0a4c0864305991233ac23f8ce68603007c0d7832285bf143c7b242d581ca2f92169c5d50b6a02240478efe85630f6c70742af9b1e083a14ac557008200ec1ac8d5e8493153431c423589e63f2a114c03d00821082101c2d91e8508061f78c3883c33c1469441ad859206b41aa81e1026e1164177889b0d9d07ce2358648832305645da418b808a1cc20c3c5dd1a9905d625684ab0a0105ae253853106a2197a09ac1d3033d01ae0358daa821b234c15c893881f7) (ReplayFast.packedGroup 6 0x932066ce59038e06fc06687330265071e0e381cd019a1ccc31d898f1ab6083a099c63d0c7e177409941cd8e661a3472341c78e6638f20dfc0cd0e6639a439383b0819b03343998e690c761a3437485f70c7e153c3198007037e071c15189ba837f18fc2a7863d0bba174c2c08729039a13846ad8deb0a9e151428185f712ee25f43d2898912de06fc17883bf06b2190a0e6c63f0a1218f42c386208063171427987b91e0e3f146b1860d069204a401840cd819a3c2c0e640cd86c203343998e690c76298453c87290c7e29142a78d7112ed0ec631e85dd076107363998e630e6639a40e68727076318ec394863d0c7e1604281854f0c5606ba0e6c7330e4e07341b0863d0c7e1604281862b02650d863998e62863f178c11a84f3062e183421183f0839b1ccc31f87330e4e140c0e68e570c790736399863b14f6033623e80cd08c104ce2a784f30cde2e843eb8970819b0f64399863d0b0218fc28384530d9a1a5c7dc854f0bba174c39480cd1cd23c2c0998e69026e0732099c3b109c204cc45588c31ae2217a0d7c361155503360d787331cd2033418f41bf8a12153c0df40cd819a1abc1ec8e690e5218f431f85810ba61774281854f1f7224ec1d884e113ea25846b889dc89c31384785895e89c33c2c4f98d7113b50ec62a2854f0a1211f42308d5b07623c2c4b743b1837e150c78583bf12fa0bc42bd41bf9e162d943d38967037e26221b0ca8f132635c452d431f835e11f418f8f0b08c10c7e3998e3d039b18ec0e3c20f1ab626320d7c7330d1a390c5534101838e3eea038c5f10aba3f146b3831f1c9606bc08085a30d0e0d8470183b100e23aea080ce4b1ace07340d7831f0be215747e2850d082e17bc080811d0cee0c6c1d844bd86b220bc05980f9075512ee30f8fd8810b021404380151c990dae27c8574804f0dac25d8027097900a62f2843f17ed009e323802700520af4270875a8d3b151c6a84647857a171c39b84f9099218643b9874f14221d4a309c5e10c2112f61b582bd0ead12ee1b582bd0ec90fa6273864886d70dac78587e506d63c2c3ff8023004e353c3e786471a4620421b5c6ad0e72208c25d8423087e1fa43fa85df0f2a0dac1f488150d6214ec26487d910560c646a286bf0e6613e42ba8e490ab21ea21f4c7e9004e00a42df8533097a37141f4436b887e1fd42ef87e90846008c01483b307960f143e887d906a214e418c836b0d3a1aec6a244bb90461ab430984bb0fd11ade36f865a8977208c35b87310dce009c01486b10aae20542df8e2d09761f442738efc8d6f2c2c6c7882a8c271adc30987b3056a1db235ec5e717ed1ade35687d909ce13e440a86b70a9200a40138df51056176c1688d4d0e621b9c25d85bf0fd11ade3fa864910011ad62a383190d791ac627c8f2087d300a40128423087e0fa41eb87f48d5b1d8415c878e8397177472d400b8016072a18dc00b06350cde00583368a1b002c28644c980161322353c00b1fb51a860058db28d37002c6db46998016369a347c00b1c551a2e0058e8e8d13002c7324687801633e2342c00b1a1d0bfe00582fe8d03002c5b3428b80160a2a33fc00b164d19f600586c08cf7002c37e4677801635aa031c00b00c519662a786588cdb1a446ea466b887e127232fc00b0692366a169c47d05a5175e01c85d687ef16fc1fb46598bba1baa32bc5bb13ad18e62ab86388c9f189c70c464b8b6a389a1b4c5bf06d119262a486f28c8f14c4350461b820a186a2e8c2db0ba103ee25780fa8b23001c70e424d800e0932129c00704a5093e003824e806f00d401b406d8b22164c2ca858f00d9191609081230c29190e29f8ed68357001c0d5464180ea04e21c1c53f070518e61ac880c8c5b0b64679430d8a760c3230ec1311115186e06380e685f30be479c424b800e092a2ebc0ad0bad18066458cd102c22f22160c2c110f509be15e826e84e309e413880db1f0917e661a8163178d16960ac8b8689ab163c2ca841c899f044c08885fe888330bc1c78c3088131cac76a8cca874f3f741df83590aae12bc25683e51e6e0c0c1d58ec11f910cee0058fdd156e075c1df855706b22c441d4840901660d0469785930b4e166c0ba8441163e106a183cfdd156e075c1df853f06b23e8c1c080b906060f9432a822485e3189c1ac83bf0a7e155c256873f063e195417883aa84a3001c12842fb82363c6475242f18f360e9c7aa429180163cca137c2b7057620c2118c32f005202b40888658832f0a240cb41f98c8e11d20fac4d50b4a0e420f2c00b0b3a18347a781d91c090616137823104e503960918306812f0a1c003822f1a6e094202ac0bf1e95014e0fc81f7193901465d58ba703ea2eca027c00b00c6369c0eb860e8063002c0608d211b4e183a017c2fb1e6d00b613986ff04e9002e04b800a801b14a41c2400b801600b43ed87b4801707942fc82f1056e014c02885f9052200b4072804f00160034017803100aa209413e8601102e14ec19d87eb099e06cc2c7859704ea040c6fa8809030a1144044817718dd18062fc802d104a09f407287ab00a60144148879701ca00bc10e81950d8a323a2fcc02d0df117665b181f1192100b6016809705720acc3a3402d80a2014c78580970f260a443bd827d0059168611782788a1f143c5dc404589121cac30686cf09ce0112266c0071a29))))) (q (q (q (ReplayFast.packedGroup 6 0xe9e1d38b5902a22d0228ac5150a3a15d210bc2171af51e1630f810f17bd1e0e0dc81c119311d1e0e8819c8e371c6c5d98c2902c6314238dc747172605945c346478c8e31046398165182107c60f88c8a831f063c42945798e36322a1afc3990ae215ac7ab431386be0c4c7b343ad8a2a14742bc435f8aae0eb47b384f306bd081668085e704091e0627983f48d5f0ea46c883ae8323179c357861082c305840ad819082c3314c0b08b948eff182430285ac8efb145c28f85788c8f309c323431386820eba02ec05d1cbd018618a831300c23c723bdc42511851de645b8429116109de05d8f6b1c1209da3bac3c3078e34e23b9cc8902a62dba3b3cc8902a22ff2160c2c111d11d8605d8ea0830b179c0c2475d800e3aaa2dec5bb0b7216f44d5475b8baa26b2391cf7d10d51afe147872289c71afc27143c9879e0f24031452588ea33ba1d5cd9f0da203321c5c557077e0eac55b41418a4a0e2c0a04209841236ec2bd475798ce2dc40a48bfe8ea71d4c5f08b59029231123a9c75317ae05145a04753829e050c5a7436d8aa61d041b6474f8a321444237857489a7338c67884d319451d1e0b3816918111d061a683490af91c9629f872487573d5c1d540a5959e029239fc3d9146d1ce60bb82d118ed088e5e2815918c50886110822300c51cde28a851d0af51ca62a385db1bad0dbe1b7857a8e4b0e2c2bd4723851a018a390c08f0dad0b061608848858f0b3c16388908417304c105435b86b60e1a38fc46719dd0d6e1ad8fae8e37056c66845258a2614941c246438c862faa38bcec102b91c161ac8c128e073fec64546ff81ae39e237ecccf186a05a45e342718b5609c2018c53d006103ae08280ea8df3182c79d461f8216187a0fac54903e91bd65808cba88430b3421046f385923fc2378cbf518b205245b5424197fe090466246ed8a4214641d6424184823252074c10b01d11bae0a38ae88dd33d8c6de46df96f22cec0a48b928d831b0464346db9916319c0ab8c388db305cc64546d58daa31b2357c59704e919be0a98151168501f603e8c668ccf31945fe814916dd15062a08bd30d5e30fa2a0c5410d5e051459e45418a822f720afcc2302be32a2321c14f16c518be3178bfc89c73e9441982bb111d10ae271842a8c5f32240a18c648bf33a2c15c88ee8b4b2eac60f8163189514362fc8c64841308243cd44b58c8631b41768ca4829b199c0a6404f8172013a1d2cae3096a05640ab8b8282bb0e942868b9702ba302a286c15902ae2e2a0fdc62f1899014e337850d0b4a2b52028c05300a207ec65346d597d6050c62646c597f22db40a48c5c8d83318c0ab8c32801b145c0064345868a1ab2333c1470ccd1afe15382bd05722432357c143029e2d22356c5110a420e02353c26f108e0acc43c41fb83f6325a346c22b049d0e5601a83948ceb018433a467780b6015c226467580ba1132337c50d1811113e030844e8ccf054c5a6414d96ae0534621466595662bba029c05300a1188619f83268a8305245a9439580721882052c0a5072912d65c8815d18090d7e1d7835f06490e561ca8541171a05a460041eb896a07ac06541c9807e0724031465998da2ebc0ae8c228c5f31b40ab8c22815702ac3174647980e057c62745c3960a2c0c2d640ab815605640ab8b7281572f340b18b76814b15042e1816102be2df204fc647013e02ac0528b36813f2d4c04f8b9c8c8f029c05680a11671133e2f384ce8c870bbc740410f8216043a317cb7517a205745e5462180662e12032c1ef00c9043e08781051821187e0838113179d17ee1778c8c8463199c11845ef87de1fca2f1cc9b036e32922ecc22f0d4d0b4e1ec82d28ba33a2c43282a51061170e6018c3b02ba2e3a2a0c54102ce056c0b28b7e8a830e540ac8157170101f603e854102ae2e2203ecc450a822e8a002c17702e621c2000c78307c60004002807c8b83339c5b7836719b1168e0de81c11921166632685d88b0f10fc37d431b800e12b42f88eaa8063178c018419b894212740ccc125017e0a4203dc0d11cf1010e01d831a8007186c33486630cea066c0cc8043000601ea2c0c5210a320eaa049c0150125157e01285988abb001c317454182b21502286c0f715aa055c0ae8b928a0f131c76844838dae120a261cbff0286322a1f8c5c50c6636e422f43a782aa054c5f041f18cca33a20d5c1f1096a032e49881ab0a0e2424420813105b623b41f88941058a130c4a182b511ee196406585f312550cee19d83a718e906ae0d589090a0f0a9c42043f1857a21020d5c22f03ce0a6c0d583f110810dee1bd8d370431140e2238cb48987130c77d890889871c044768ed9098624dc4ae846b123224c449584e187b606b2261c4e1127e130c49844e19df6242478582a91281133e00382870c1d130e26183d91241130e261845502622102261c47d1ae61b5c6e98089124109462e28db88197001c1538909098608b431182510b5a032c200819f003e006c1f044018196001c02e81d10802093a128c25107e30ad447b42518f1a001c116868f1d7e06aa10cc22b050e0942109c55f03c60b6c0d88e6d0ba2084c0378218876317044db85c314e90c2e05685ff0bf6133c70a407d80fa0d9c18543618956171c2d642f1950603320e6c0cd0c7a18fc3688e5c838f10246fb8d46837f08ac1264133839e) (ReplayFast.packedGroup 6 0xcc02181bc80171bac005404380023a52005c5a70b520384015842a8003010c0058000808703cc2978041007a000402783e506061d5442e8043091a124c356820681e70004079800b824e002c0d58147008506ae00583970001051e0008491165103ce62a80010016166c2c981990c21010e0c080008017166c2c9861101e600061da85230b5200040058f17053e218c28885930c62182c02783e5060612ac25c813e80170a1c288800104620754094804f07ca0c0c2908e9b0016051c41786ad0692010c3a4414784623a6c000860b1f320f942558b33157606ac57c404395a6090c57c400b828e08c400081291d3614440ea860b07ca0c0c290882f04f20e141a4800b00860894372827684f31444000860b0a320de42ba42778a22164c31883e5060612ac5698af90972266412189b884632bcc2c9859b0b4e16a417785c2840f0f942558278828f051c22f41bd87ca2bcc58e8af915a62bac58481bd046213120a3cec5000100ce01982070b9104fe4f388dc80032cac2888f0908c20f9c00083e506060cc409f804f0a42144414882771fda0a3c1c481468663013c1f2859b095614442c9848b0c1a0a442b9811b0f760f2c1cd85e910ba225c4608309116104fe2cd85930c2204fc000812105230ecc027859b0a2212b42c9860d09ce15cc0ec87bb07961a843b1852f0eaa1d343a585df063207d61a881f484f31d7c3a883090e9500062cd85930c221334000414787ca12ac137872311ba0c24450400188fa051c000419f9ab604ea0a3c5190a22198409fc5f508fa2bcc1f284b7164900ce01c8033158900061f28b250662013c2fa83e5164a2c745698001157501a65358a4714f61924531404f84f20a440cf8069033e013c148850b1e2e1542034cf170289013e0cf804f099e0d12027cb2f028e01a41f283030a42144402783851e12119c09f8664809f0a44091834d0b361464288859301de013a1a2ce870521051e33782911a7601a42d38511028e100c78486e30a3a11841a2451d85220d342cd85190a22164c787804f809e15ea148c2790b36164c308851d05220a1c699429187ce051414885518b9a2bba148c51d0242166c2c9860d0522121c2a8429186f202ec78782908aa3166c2c9860d0a3a0484077843501723b1a28ec19f04f301a40c0419f833e19e413c851c833f01a428885930c6211820a3cec100d212b42578f370b0211ca076c3e506061484288838508c9037e2a88ac680d32cbc06f806901da12240a3866481db166c2c986110e2e04840cf8e3501d91c5e03480df0cdd01a60348489165501a6034819f833e148c2d4829e80d3037c13b80691e221bae28c85110cc33d8c2bd44cd9c6a2ae20a5cacb15ca052c56642778b3614642c9860d094a15cc7d58760833f144478484e2828f19e409fc59b0b263c5c330861081bf12442c9859b0c22049424980de81e7049406fc5190a2236342bd4085810a03cc00380df0c4e3ab417d859081bf021406f813f028e021407980071d5a0bec346413f81ae04fa06fc13b0f1d021606f819f0aaa189404280b9010e14fc0354085833e037c26680f3000e155413b80850a7e15ea042cedf08ce02143174277833e189406f855504ed133677d813a828f2bd40a38aec81df004402480ee833f037c0cf871686eb1bac578419f81be04ec03d86271d8203cc11680070ece3d8423a847708be103c1ba8ee482a702244a940df82a6067c3b980df1efe118206fc19f01e6001c266813b08ea037c68844cd82763a7c69e419f833e03443b9813d0f52190429e853f08c5067e079813b0f523afc2c884cd03a204f40798007033e14ec32080df04c105d6026804b02e9136e77284db1e6e1df23cec7371dc915a62b489fa86df14fc1b7852a897f14ec29f84bf164215f23c1c3350f390dde1bb846684f30f941818da11f1a1ab2079c7b101e609e22f1c7830bc51ed612f815c8f6714fc2ab806b156d1ec613c81811ec635fc78284b4828b2aec579814515d509e60c0827902a519be5588ab502aa2b3213cc1810cdd09ce13c827280ef01dc09c46798cf22bba079c18101e616ba386c5690ade01d22d7c70d0b5e2f8a3d7c57d1d7215ea3d5c5530a01136e3be84db1dc903e67e4835901f20e2a3d4c5550aae11da3d3c5f304e910ee19a8dad087508862ac82211d6d1e962f2843f1c7119be764866e82a7054c69f8c4682a7051c0a98b508f47078c6d147859ec219ba386c1510296311a337c66f16b605545f145af828e2f620a1c1430b5d1a2e2f28f4f0839187e28b870c8b1f13741fa40f381ea03cc02b8f3c8833352c188410f8c3e043a202c41900821a2a1fdc58f0b2a106a0a7c40507f5043e087878502122f320a1c143167e05145ea4143829e050c5a5479d865a0cc46694071895a01c23ccc26f11f910ee19a843a8bf30a9c2fc4447888e32121bfc0b91c120dfa078c11f01e1092612487be8907023c24140318aa600c21b5c53b06d5152e254854b09750c9600f83248f2f110c34c479582a22ffa1c3c3cb0a7e0e1a3c9c2b513790926368873304910b0e25382c28f2317746eb478b800e1e2a3c7cead0f951e365b7815517f91e2e35f86108f13179c71a80e51ba9167e2cf86108f0f117c2fb42799f1e09e22c6c3d70b19173e0f1822486db0db42bd451d8b9e2bba261c4c318cd)) (q (ReplayFast.packedGroup 6 0x7920bfc53d0aaa116c0bf8f7683cb11bc29e85551bea116c09881731f360ae4366869712060794622890b02ff122c2648a9502fd11be15c890088db1554497445990fa22541ec895d0e02224c0d6c1ad109d1146152895d0e02213c0d68836886727044e5842713850cf602e81ec857f00c410741ed87ce116c780842b057e07b443782b3107907b619e8f0103da219c159883483db3c0439586cf0da21b9c399843308a211640f682d11e0618ec46d88df061b172c18644599e062112228cf0310ed10ce01886bd086611440f68d8f11b111466c788428867363c43a433d90723c04159886a857f0f9c15f82b51e0210ca15fc3e708560afc22d833d07b23c0414886d10e66114415a8f031345114601882b51b1e268219ec42b06a60f6478082910d9e1b4434f873308a20cf47858d23056a3c0c4db445187b20a44368873308a20ad478188fa88a30f6414886d10e6600c415a8d8f11f10afe1f3845b1e02114448782bf133d11461f38f0108a2269c15f891c88a30f9c1a98f010262115c368873308a23c2c15f8f031245114615c88f288573c04215887b089b0acc424442b9e0210aa186c5f1061910e644882a5109110d62ea891088670ae447a442b856a0ae447f44158f0a16ba207c0af09161b62200c6b719950fe6145861487cf02bc1e584648003000475d43e5800215a21e0c0010e190dbe000836e81f3000407c43b580021eca042c0010109053e000814e81e3000407843a580021e221cdc0010efd0d7e000835e828300040a0439780021d721c5c0011e5d0e26000840085f7000417d437380020dca1bfc0010c9d039600080e480d70004035437980023fba1a6c0011f690d160008654866300043294075800201d2194c00115bd0c860008f5e84c30004130424580020912185c0010db909e6000841484e700047614269800209a2133c0011a1108a600083208417000413341f380021aaa0f3c0010e31034e00080d280ff000403f41b380020fe20a3c0010c8104fe000852a81bb00042d640af81ba02bc46782bb107902be06e80af027e22e41ec84a308da22b402e8279111d04fe06e80af03e6082c251846b028e16ec1ec81b30e263bd43df83f70e2214b43668697027e132415481e704721c24441420b88da128a0f9c05d015d079e380822883670aa443f414785522202057c0dd08ca051c47488b907b202bc45f888e815f128c31388b911d206cc47280af049222b20d9c62711720f64474853f1e0e02bc47088ad0bb60b4472d414781ba11940d9827703ce0f640a38e070bb614fc78382a9041d079e23280dd036609dc25183d91c1e079c508871311861cb4234820683cf189c29f8f07015e381c2e985db17ee22a41fb88d8815f11a405741b381ba06cc15488908367119406e84a31176189c0578469115e195c29b8848828f22fc707888c815f000429f847b028e0d647af8557156e0e2c76e837f015e00320a3c0010a7e11ec07c855706fe2ada06ec0dd028e0af419841af9fc6278a0a3cddb01bb037402ec2dd03ce08bc16e85ed03e61c047388d1b0e2a09cc02e81b281bb0af40d780dd028e05cc185820b1ca90c2e0b982d10df6294474187310d06294463c82db1306202c49a41af86520af406e814705a204c41f686fb06161b443998f031d06390431d81ae86630a9c4ff4329857a0ca471a82b513610ca615e80dd028e04c42c3830b0da21ccc71a8e83056a2692185c4391c5e291a181c0d708390a46098845481bb051c15e8aa31502128c2348a5d026205cc3df86d30ce60ad44de8e550002001c551846914ba18744ca81730c4e08b420785f31cda037473b8c7e851f14fc783407780ee39e41c2414788ca0a3c0a341bd8e1e0c2a0a3c4a3028e0af40de8a6b150e3e7455041bd857a11ec1ac8131037a0a444f78a62852335b436887331e0506f60008131151e2a944c989f10379051e15e81471b810a3e0008465094611ec29f8081156e155c783837f01f109e60d6870110c109de15d883884e339b40bd42318a2e147c2ba422991862234270885e841704c47d389fe840f3a0c45541e5884e2fa40718142837b2854156894683570c2418c8c7a815702ac1f183a482ff30f461f8367168d05d60688e7682cf35940bd40b3800202cc10541618002181456f414b8296058462281671745052e0b08c76828f2abc7358a80828b000477841278b2e167a079c0010c120bea076c0011de218240c840e18bf2174206fc59d04e1013e1e084bc808716540f240338dd218ba015c89f0612236a005c3c508f50006595800b00920004023817f009e002a000c00b00920134000802b08a2002c023800f1a56010c019404f8a5e00040ba8041007e00f42568b2515c213442f78b168087002c5678144806714bc0008175008200f425584ad0eaa1dac3af876309d2162a015c001001605d4020803f007a166c2d384ad005608a4019849510ba156a019c00b0056169c2cd822900920134000844d094500ae2458001001601343a7400b8a22164c005402181820d2434c400b8c621184005848b165d002e762848701da002c05b848d076e3bb437585a70b36106c2d484ad095e038401586ed0652217406f83e5060610cc520400b81da002c756800b10aa3b04215400b801616a4010814b000212ac258843510a6094c22c846f0682) (q (ReplayFast.packedGroup 6 0xf402080130d15005e3ea87f1100e102440c4013808e34c2004c049002600242f3801709f2139c1e5828f0a7e3d44040801f00fe108c21f80e501f20e0c04b848900d20e9c47488c5115a03dc470401f8092004c00485e7002e13f427f84f907960a3c7a880810096123424b833b1c6a03c402680630516010c08c8191024e106c033802d040a007c7bc8f390eae055a033c3cb1f561c942ac8f39003e0fd2026c5e70102012c24b848d0676002400b84f907960a3c7a880bd1f561c942ac82551e720be420b801d003e3be43c080ed09c5012e004801709fa13e41e5853f06b501260098009002e13f427c83cb0a7e3d447bb804900fe12341ad40498aaa00242f3801709f2137c1c14013802600fe024804702f9004e024803f002600f400485e7002e13e41e5853f1ea2019c025827507063ce421f8607045e08ac07a848902822fec3a9804c80cf00ec00483cb013e0a540208011002600f42f3801709f214fc7a88363010211f42fa860b0c120a1c251834d1e7201dc0878385028a0d3c1f6846b083a01cc1628067028610ec2a040678ee21d643a883eb0eed013614a803f007a179c00b84f909ce0f2c1478f5104ea089c0334009809a0124023801709fa13fc00441458c12004400983e104c202be401847a80cf1dc43aa87630ebe1d443a685b903d9013600b8f510796013427f806700fe10fc02b80b91f5615542ac828f028901fe05784a480cf3d44340867f015d01362f3801709fa13fc27c84e707960a3c7a88081016e019c0268fab156e155403f867f0086018c145878b01e204640c883f5003e0c0479c86e308f6055c6f882bd00d1065e2878afb07c633820abc47b039637c413b407f801e3cd2033c0b7010201fa026c017016e13fc112404b807a00fc0c840178796344c28a8017070e012c1e58515002e0e1c68980670bce02e429f85750ab2147c0d4804d0b2e08946728e331d52065a077c0b91bfd013630687970c1d012e024804b009a126a033cd130796145400b8387094a111422180670096126a033cd130796005c25284430a2a0e1c29f8381017219fc0e78211062200646d54017802e0f2c1eb4017892e12242218445087e108c1e5853f0aea15646898fdd03520a3c7a883e700ce02e40e480ef067a1a646958157002e00547c585e7045e00b219ec7f70f5a1f7419e881c81df125c244843f0c42025c07783f3159e130a1f3c497079614fc2ba85591a260fa404b804b07cd0fce269876287d311141f484cf01e90fa67ee83cb035210fc7a8853f0aea15640e5849709120e9a0e5c8c502f623a445688cf1d2e0b3c0e543d79a2614fc2ba855907ae3d4430a80af03aa0f9e023822487af0d5c6e5433d871a024418c879b178218845de4333808a1282198c10d0526088217acb1f07150a462468489081d09be01e8b9a844309bc53982211df62792137c8b504de0ad44d4426f84de299c098829105af14f42ae429194ce0b5c4ba854f14de112c538426f84de247c15989a884df0b5c4ba82d914ce11842a7863f0e5a3574137829085af08846ad89e4855b22d415e8a70854f039412742198246040410c426f87aa0f6c19885f314bd088615388b4842b01142524213808a127a106c3d909050826640845b07963eac2e583831f2e15f42a98f39068e006428080591a5501ae29e86231902116c7d585cb00d60e0a0f9c2d70e5107b625485df0b1a1c2a0bdc1ed10b205ec4268857030204ec09b82f483db1d0c19941e597c22dec0ac8bd6835f3f4c4488131140103ee07d804482ff187c10a40fb835e025c33a867701f6125424482250afa214437a40fb891218a42328677092a0b6c73680fb02fe18020d7c62909c506b62448044835715e4633417f8e0a379c6e6821302fd061631b842082ff36743574097812e13cc267826e825f0f4c1e883f8812f179c02284891eee1114221843f092a0204314824508ca14fc19d8221028a1e6c0ab822f012e0dac1b0851f025d025e7bb8157012e09ba0abc2e30276052a0a2c0810bce15f430f84ff0c0e182c1c5818505c608bc0a2812f9cce0a7a04bc22f0bce001c1438097071609d207bc3d70d6902ae15b89a680f3333466383e317dd01161f381ed1bea155429e804500f222cc45e80ab119a109c2f6895d0e021a8c453884f04123e1a055c3e7008a01e445981ed067a37d445e83d708b6226429e85550276188c2e285e11eee200c264860d0c26058424588cb152a139c12f857b041a07cc0554079808a0f9c19e845b00f20a9c4e24079808a0f9c22d81ed067a14f42368df5027606bc03c812f02e60ab4620817f1266109c494407987ce07b419e813b08b614f42368045035e37d44f6817301ee27f42138b5500f2241207bcdf513da14f42aa85c50062178458584c90c1a083c75989d513f22a540d54045867a0f9c0f6845b03ca11641f381ed03ca37d402280f707b2114207bc8b112ba1c041ed81ad114501160f283e708b607b419e853d08da15546fa813b1102220c39586cd0d2e1aec022888d084e0fcc1f480f702ae058c4ae87010c8e08245cf4045847217847bb84c9008a22221f4c4271526192c5a5848b06ce316a0f2c3e703da0cf409d81e508b604c40b98c41054e37d44e184330b8a00c42f08b0b0c1a083c1f489be83cb0f9c22d81ed067a14f4236813b054e) (ReplayFast.packedGroup 6 0x1dea033c48d0359012e380817a808f0fc41984043854a20fa020c07d1d5a079201cc0070bc218944018f77050e08ac2678e3509fa082c0d9827504321122016c279083d008e09c815c802b07bc0aa855e8007000c00a8c6c80370d042c784dd064900560c0802d18da000e0b8801503f619640018ec102ea190a001c04302e2005432c8c23197607ec7b48cb3003601bc025815f008205dc01c8b631cee356406280d117d6008c0348003197a03a4334807306c60d9c6558f29008d008e0b8801503f619646118cbb1cee03445f58f790086008c7b48cb3003601bc025803500823604334861b046e090c3a38c90808f32440da8066800701a465e8beb018e2d8c02380e70cd201cc1b1836700da32ac6488599068e0c54259800280e71a541dd406d86c60d9c74c8caa808f011c65e80698376019e12e8c98808f2fac1218c91046e1be42838fe6807300540b88ec10cb1008e0118ec116c5006e19a832b065e32dc6578cab07460ffc6ee4015997605dc00d8cb7008e0fb42088caf1d5a2fac0128067065a00e401e804102e2005432e86c700d20222033c0ad014e02846598b631bf62eba00ac047081600545828067194a178c0e285a3197a092c07f826880d3011465c4067808e102c582811b05f6098c12d8007193206ec65e804d87363caa023c0150206046c021c1710969005600d8cb7007a05c406b8c4d02b2056c5d78ca9002a0e74659847f04be09b410a80cf003a2c14139822106623f9c2e38f390c29005606b8c4d02b22ebc0b880cf0daa2fac06d80d9018a005400e801b196e00f458280950136016c05a8cb308fe0cd402183ed08263c6c65c8fe7008a0c441b08330808700f4380821508f1006e0208171160a04740218047197632a46528f271e3e100c78c8c4d0036005406c80cf04da09ac1cb815917d61b542f18baf009a026c3808479091232e2026c025160a0e741d18cb3195e175c33484c5192206740d183610ce9012e04e80ad012a0e7465940478086097c654404382b631347938cba80832c140898111020e042c65b8ca518462fac0678f2d04ca096c03683fd01b900b665d848d1971005e2208b8880271cac36686971a2e090c1b44001887e000430a8017024a004c014cd8d0af9005e21f80010bca18642ca851b042a004e21f85e5000218642ca851b025d000600080090082226400982bd1465004e00080090082289401484fd062a004c27985e5087e02042e2853d0bee1e9402283290cf634c4777848d1c2202c400b8617005a2872020c001001200a427e8315002613cc2f2843f0102010402185c50a7a17dc3d28045065219ec6988eef091a384405880170c2e38d4206825f008e286c024c2d115ed011e0cb8893056a2672021c041000213cc21f800908ca007c0218a39144e287c2ed808c80870024232843f003e00040148043057a22741fb889280870af444a4041801237d4000804105d628fa020c0091bea0004514802909fa0c5400984f30bca10fc04085c50a7a17dc3d28045065219ec6988eef091a384405880170c2e2884016c40d032d000678584e30012119401484fd062a004c27f843f005a1294020800102323c942e04041802610fc75f801f09fa13cc2f2868700860102000c0130012119421f802d094a007c00084fd09e637d42f280190646107426a83d50b56365c344868f0da20b1433687330f320b0431d88750566210a016cebf0012119421f801f002613f427985e501020f4c2b685670f1600b400c81e900ea0c8c14f829d0b56049c12f841c805b10fc0048465003e004c27e84f30bca1a1c0218041001211940164041887e004c27e84ff0bca129402080bd0cfa173c74240439ab204e419183028083187c7bd402d805a004c21f801f09fa13fc27983d30d42124c07f828b008500b627e84ff0bca10fc33584a10d36101200fc3c51c890006004802909fa0c542798df50102007c2348001091a17dc5f8802d05ee2a8a016c4e70082011c0168a4d03262942023ca9d03262a5a016c02d11960af454c404182de29aa016c5310bb612a42a6835109ce16fc66583090dc213ec67b86b90dee18ec32d84d703b60b141c781a7176e39fc6ba856f01650006009843f042a007c234801309fa13cc27380291bea179421f800901020ecc1e9848b0f1617dc5f88041005a1a2c18b8cc90002076c0238049153e2a8c54d8a530a9214d41614049809229342008a4e80930d442a683910d4a1aa46a4816b0cb62a5a023ca6914da290c2ed81f4805b0c542b1802c80871a2c0958f950645010600f848b0bee004c27f86a1087e13f42f283d30f1600240148315022e00b648380ab14d5007e00984fd09fe10fc004801f0b8a0fec199869b03bd007e004802909fa0c5400984ff09e637d42f2843f010218440cd801707be0f7400f81990cfa3af40218465016214f4708857b0c2e0c8c2ac825f005a294c0cb8a6c805b00b4521862d12e500b60cb807905b225aa00fc013087e0cca00bc5e5087e037412d841a8027002401484e7087e09bc6fa8017007a1794020841d0b560f5423484f300261f143e687c70bb610f472d4013887e00246fa802909ce005c01e85e5008210741ea84f300260b1400f8d970d9e1b4437387330c761f8c665880e803f1fec3fe87df031618ea009c013007a00ec0524013887e)))) (q (q (ReplayFast.packedGroup 6 0x25a44b2830912d9014607980b1016e02f404e85f500a201341be8087024e3122026c1250099025607980b1017a027409285f502f6014404a804d8cda399c02640958b4a021c60d8ba702c63122043c1b703ee2efc5dd8b79008e2e1a038cd3100d701ac0884029805204441e983d1019e2ae2014c12101022ae40b0828d014200a2035c3d307a20252034cf0b00121192002c00500d6361a002c86f00d221ec2ea800510d226bc3968d5d0f7e21aa035c06b029221b2035c00510de21a41aa80691bde21ea002c06b008601a443d886f10d60014168801f085e05146c3406b90de01ac435815310ce0544436808710ca01a4007887b03e601c443a4153810e2194035845b055221e20a8c06b10de01a443d815110ce116c4358a1110f10546035808710ca054c6c3886f07b6365c0aa815110f1055636887330d9a1aec43783db00d221ec2ee85c5059618ec18f887482a721bc034887b056221e422d886710d6373c6918872810f01ac083886f0aae021c43c853d08b615d4435886709ce054c436872b08121b3443986970d66172c35887091b0d054e035808710f2116c433886b00d221bc43d8001086a361a043c62700d6003c043833b10cd0546437806910f60ac42bf8d870b721ac4439406b80d6189c43286230741021e437808702a6361a043c06910f617542d88dc31dce1c72035c1510086155c1e2806b10f205540438d8682ab21bc0a9c0090d62000443385bd1b7e21b2043c86b00d221ec2ea8e0710dd01ae319853d0bee01ac2e58087152a1704433415190de01a443d8151039a01a4168887a82a31cb46ae886f029a219c395886a829b0ed47d1414980020512034c86f00d221a42aa8e5112ba219409d8181000a3b3a034c06910f215541548e5110c901a62aa814d10da14f4034806b0292361c7bb800f1fd905261ed886b10ce365c36686bb06ca373c18c8873061a21d2034c181000a3c2c03481491b0d05366da88691bea21bc002804310d605146c380890d9105167858461028905262fa8446828b00146c4401980d635e4265801882870b5c74384a4810f3dac7cc8087125e15f402d80590f5505062f38140809b095c02641419c6a03941bd40998132155c0f3413582561b7a033c52700cd013e02783b0820f125408341318a52136a097cbfd047e330a095cec1029a1394333412796be05245f3411b80b213aa08ac17302ee010a089c4c1026902e60e984c71d45011e0828025006a0cb426c4043808605ec023870111ad011e02380b911920b4408940438086235c16680470172044c46440438086221c7ba827e822739841564111808a129205cc04711a900667cc85431b560d7400c80b91c120c2c1f284190701042e44182a51075041e24c804482070af43c940ff9d7e068203fce871dc601fa07acf010e460ae407a40fb9f3e3632074c35906fd029e5ff815516e1013e2da85b70b6626aa01cce871dc6011200fce730199004e4ab817b003e255401c895907b6004c2148dc88073255c0bd813b02e604c46338c65091a311a00fc01f12c600e44ac895708d63ff40bd403992a6004c0bd842f1fd2255a00fc04f12c200e400985f5014e254400f8153002617d40278961014e254401c801f12b203a44ad89c7041e363c07d873281d300e40278961014e25444ab80130bea007c4ac87a10f3e03a44a940fb8b0633fc0bd40e98b6617541ec820d1a8e023c0de8076803f14f470886ef03ae37ac00f80e91ca500e6027896101f6256422d894f014e254429e86ef09ce255c4a9872b08121b444ad8733007103ee0bd847d0c6e004c2fa82e30302021439c40a792ae254c1248012809f004c02789591bea258c2ea89531c0e255a027c957014e013c39340a7802616c4315850512a610bc6ca873f02a205ea01cc9c7055d004e4af801312c6108401c8115014e03fc4ac8177030203ea07fc9531ea2253c0098963000225543c88956814f258415d88ea8073004c171842119a2004c01c89550842255c23a89530026258c73089611ea2253c3c88547057d00e60098963084200e4234895712b20334027c6d112a638c40bd403980260b8c2108cd08027004c4a88db5014e256c009895112ae2c2c4ac89550ac2254c2128d47129e14fc1df8ab71fba0a3c0278d6e8027255c2f0803912b2029c004895b129e254c0e380070026253201cc47d071a200c7bb8473007208d440d84f307fe097430a403988fa00e44a682b502f503ee171842118f101a619880690ef103e612e81be81e338bc22b835301e1025e117826704ea063404b40f78be60e5a07ac8f3056a20e2078c90f01e20aec51340f19e02267c15a8894813717ac04d8d0481db0a4c15640e988d201c2033c51f0a2e02d40f3400f801e019a073c00f066501fe007807e81bb003c10940db801e0a4206cc00f01f5011600780448043003c01040d7801e1dd2067c00f0d7d031600783c88167003c32f40ad801e158a055c00f066d029e00784c8814b003c2ec40a1801e1a8204fc00f1e49026e0078684812f003c17f4095801e0a2a03cc00f0cfd018e0078062807f10543b3400f807e003a03bc721090101d6676820119c501ce2ee831c807b07742a5403b8ab205fa011c5d518c100465d4838f1941003e008800f007600f4011406f975a0e3c658406d889e3ad411240698112) (q (ReplayFast.packedGroup 6 0x7846f18c850022022407a402982ee00440c0827d18e10066021801180220c3c0078ed8802f003c64540119e02005c0088d230031004607a8f0100ae001401c842b002e0124691803f0546004401582ed04fa08f411f8be3111a00a45f2402b800a013c02a82431926018465f802b0baa0162008c42b002e0044422405597da3bdc008831500562fca01cc0551e0200e4771814280b32c1c11d82430e0e324c38880611eb617fa02bc0f50856005c780804900ae175415c82b5122223c202bc2b51b0d0156083830e80933c04024404d854a221200cc6230031012601f88f5056a20f201fc2b90566001200cc45b041200641c1403b8bce0e2a016c22b0636060c0d8802d01bd00ae01588b680271c04009403587fa03da013ced11af215da00bc0690bed00562ea847d07b2023404482d30b6a023c106807705ce0132006c53919f9002e0058017001a005430f8f010c4e0444198830503e200ec2314025820a009200bc00d0e8208b4005861f053e34f42be8737000e189c78b824f10a206cc0a78189000e189c1308d5b00920f7c6ec8e7901850056005800d045a15f43138e350c06182c153400d801a0054116800b0c4e005c14f851f04620dac0c781610499005e00680150c4e03447538645078204e200ac00d045a01bc00380151e2e0a7c2e780a50ced00560058015060a04447808016802b002c0888f0108c1003677d822d04a6093c006829b00d61ed2006c22d04a601bc780800b000e005469e8f83044a147c118818f01de016c1b58edd098e003408080a51f12044401340159e02002c3138297006a044400a8e35007e11dc1908464807f0c141984015845a00541274035845a093c01a8627000e13dc0d9825f0e0500d6116824f000e189c7338260802b097c27b8702801708b4313805900ae3bec02a80150ad615c41af805f1a7a0a7c01a824f04be00fc00580e6807f11d4381403581a2051a00ac0551e023bec02b8059045a001c25a803f072634f414f8015048e3cfc01a800305de17ec63481eb18f900d61a1806506ee149200ac4b504be08dc08780630a4a000c7b082ef0bf632145f18c1716b6070c19c80350152005201fc055096a0d2c2b6807100ea091c01f406587a6012201fc4b5046e000c01f82ef05ca2f8c5d28c7904be305c30d86690cc601945ad80bb00910196051806480eb15b40388055096a07641a58efb00ae08b41298f2d015a035c1e984790e05015605f8d3100aa1642038c627073202d41a2809880c70f4c1e880488017002c23a4057845a001c04d8057079e0f1c1e98f0108ee1c7a02bcf01045a015c31385f307120314050806308ba0f0c7ac405f845a030403785ce80af001c052805700be08b400386271a7a0a7c6ad807100ea01242f980f9012e04041858a071a6d01d6116805f00ae01e4038cd3d04be045c2c8405980b237541168059049e04a412981d1015501660918071015608b473d8059024601d41a48049096901e602487a680eb01bc05940718bce189c072406f83aa04ca035c1cf1d110126141828500c50046780801103aa17d47828049044900460088043000601ac00285b704f614f4187806f0a16193441c82d3107901be13d857b0afa1514273875a8023348c00885f50a7a0c3c02281070afa07641b6406b9a460692008c0110bea3c047d0401189c6060431b801100d605c42ea85f504f6356c0bd8e490e6a1a4c179821d1f423c04423406b8c6e01bc0c0801100d501be0c085b105760adc002822d0c4e04940b885d504f6356c141817b06ae392439786b30bfa139c05083ad0efa14ec14f813f025a155c101883680d709ec0b882b7000a0aec2d881250baa356c0bd8e490e5e1cd435986930bfa0bcc273821b050609ec0658e8d0142210c3be8e911a790046168801102f60d5c424821d000500463798011058a3e0a008c2c50de601ac7d08e6d051201bc7a287a3002202f403c406f824a15946c68d3101623502035c2cd02f5009601a802509d90146756862e809b0bc40de40499ab60382023cb6f0302003c5b8403b8f520dba014c11b01fd009e2338524802f03b4086401180d602040008011078a34c405e80b10afa1e7418984f30c123cdc00780f305fa3564130871a802301ac092817d009201ac05e80b1009a1264028803b0afa182400080810c0a0bd42fa84f3004e3acc31a809d001e3ddc014800900e20e54273800f08fa338400b8afb021201d4043809500de011c0db8010812b32b466f8c9f036e0cd436340878a920c643858bbd1a9205a4397818680eb003c23e8ce11d96065c3c18a6512f636bc18c821f195901c603580bd009a12642be86090002020430282f509e63acc03888a50572245a038c00f00e9012603580bd0162013424c8051007615f430480010102181417a85f509e6009c7598635013a01640078f77024a00a4004847d009201d45244049809226447a48a8c80930e542fa8ce1002e2bec063810900920a1c1308f23032e1e0c6d780fd07de32b40db8c9e80a301ac0268499017a02c402c857d09e60964302861f050e097410b823305420382026c06b00520204004800108fa01c41e980bd016212742be80f3009a09641cd8e670a19013605e86350afa18243028d0d09e63acc05880b7010200ec04a8051010e013405740878d8a04d43788ac9071e) (ReplayFast.packedGroup 6 0x1ac009804d03ba09c2003c02100d6013c003806b009601a4039802a800f001c03580690056175402780130c4e384c3968d5d014a0c84078401f825a000a00ec39f0c7100467e08e2e8017124c00787730ec2003c1e68d7f0ee5001603a800b0025000e002801102323ab47c9811b013e1d5c00280110232363400180131cda05ec10e806b009900460088c6718720594668401180b6001476084e50eae001408d8e8919de319c0028ec1008e004427784e5006e00fc08380030afa2ffc61c80c9198a0704054842319d22ffc19a8f1500e20092008cced00be0016598803f01ce00440308011029601f400e80e10e8a001200ec11d0069001600f803f020e004403e814b008200ec0028f8b075e0b7c1de801d067e147c1144041823a038401ac007006a09b41c54005807e004402080e3007603647368079000900ee008807d006a01d2008c0130db6004401d8045007e041c2504045802200fc36d80dd007708bc2038059053d004603a803f00221284008803b002619dc36d80671f1500ee003803b0d81004636d803f008a001c008826d0355019e736809280b3147c294805903c6019c1d440798f2a322a03bc477002a11ea03ac057004100361a9854f0c7e1cb46ae84530b12161400640719be202e4120405f8302124402f406f81f6002a036ce6d002501ae03482bd057620f442482d11cc220e2034cefb002501962be81130af5018e1db868c80c3088c643401782e6005c644405f892e33ba02dcc671872058c5e4405983c6382a002c0050395015e002879880ab00143b64051800a2392027c005119d01360028846809700144624049800a22e201ec00511c100e600288ac80630014450402f800a1dba016c00508c100ae00288e8805300144894023800a2372010c0050d4d007e0028464802b0014235846901b611f400a8021003e124c24880290dfe008a014c005003e3d1409d813d025a0fb461a8ceb0dfa2f1c6738169052e0cd4011807b010613d40978bfd0b2200a471789070da20dcc39985450c7e040a014c109086e1b0c07540238d221e32010c00508d20af4528801502e604b42358aa305a23a0c399867102da02440cf8982803f1dcc03d87668033001403f8ebd000e034a00ac005002a036c095850c802b001406d805102323ab4696866680270014271401184e63e2a002c00502e600442fa8055002500460088f0b0029004e002801100250056086800502f20604009c08519150016008800500260054021883d107236d441b87bf1ae61b5c1408f0b1089005600280211075004e008804300323c2c00980050e7a1cec422801510710066002883c80272124002c0f5000a094400940058032004c2a180291c76001200cc0190042230c00f87bf0d9e1a0c01185eb10160a940b3888c80471efc3688733071a081c473401f8042230c008801907b2004c2a1862311560c840ed8db511ce007c10e817b01d222fc446401f808622ac3b2876907b20d8c08a88bf05a2007c44680cd039a10b421880e90b061cc439a817b090a1a0c349854f03fa07fc17981b901160ee200cc0191df6013200cc8cd0022010c044802311a1004e0088013005e117c466802905ae0012009c02f0032004c01e80291df6239a00cc011008600c416882f0802700c41ec8013003200ac01682f11b2e1b4439980390596363c15f402b80620064015802d802610e2015c00707b2188c1788d97058a0b2c0c286d1005a00aa009c01100863c2c010810b00620d4c1ec84530d9e1a0c02580491b6a361c155804f1016004a025c3d906a6114c6b986d700220a02024c011136500c6018803d802226cc00240318052227c017c0110f0d008602583ed00420b14008818103f2015a013c5390079008602583ed002200842ac85530aae1554265817b08e20c9c167804919c5008602582c51ee214f4013857500960084379853d00960b145968005005200ba010c5c50bce18340108d62805f233447383db059e05ec1b883451cda237c1a7812d0d96363a013c04b058a00bc013817b059e3dc416388e7165a00a400240278ae600bc013804b0de63dcc02540278a7a012c16283ed165a00141a28029069e23341ed80271dba237c22986d10e661a747b888e6804f2cb40028029108a14f400888db004e065464a8f7108e900be29e804b058a0fb4008803110060164596800500be05ec1a2805b005e11c467182d10091017e167844c80b700442fb853d01d2117a02cc2c500b60382025c05f00220fb4025805880bf012c4da405b8c46133c27c814080b311d4668404b80960fb400886370302045423a8c8a80970164468801100860fb40258f0b119a10a417080111f3e019406a81151909012e41e8003043a012a02cc01100860fb402c805b00be0184473842908ea21240bd821d00c63e7c032801101aa04546414065802201b2031c0110a05018602c805b00be04b42e28011109205ec10e83ed0c4614f42f3818108ea045417a8c6b06f201f202fc05900b60b6c0d7405b85ba04dc11c8ede80b303d41ed84551ae61b5c0088043084a00446e9804280af334464582e9000501560088180809f265c01489da809322bc4718319118d00ee08e803a807f0454328403980720b44164899a807300a416882c9142d00ae39982ae805317d400883310bea08dc00881770052))) (q (ReplayFast.packedGroup 4 0x353428482d500910046035800700a201a4015804f0026189c026802d002205ec16c801d007e11dc5d0803d0c761cc40138024803b01ac027804300d200ac008817b05b20334368802d009611d400e83ab1e2600c2008c06b000e0144008806b00d200ac2ed87d70079004600981e300d6189c0088039064201ac018804f00d200ac4888048802301ac027806900560234024400780d6001c01c806900561754026800d1aa61cc43418011101605ea00ec06b009e00e41aa8069009611ec00f884a802301ac027800700720034024806b00d200ac2ea8d5300261cb46ae8010801b01ac03482d10055001e035806900560b4403580690056013c0098627009a001c0968003003a11d40168e690e6200841908031001a01b40bd40218026189c0358069005601340ed81e302f6153c0108023094e14cc25d8025829a00c2010c01303c605ec0f4800300d601344e3803d004e00c47d186391d823cd42088052803b001c096800300d6013c0098069005601341e28469001e012c01080250a2e078c0bd854f1fee1cc43418035004600dc01e8027003a00c201bc06b00d200ac0bd854f09e21f4a01ac01300d60134253853309760c1c018402580d601a401585d50c7a01ac0098627064200c40278007025a000c234804b07b61cb46ae8d968043) (q (ReplayFast.packedGroup 3 0xc0048491001738d403a4009800e000c00b849300ea002408f8d8d1f26046c03480770aae1eec3d785f10a260062004c0070006005c0078667016e34c40314007800e00146728691014d001e009800f0016001c1178d5b05323a7c30f80d101f600ca003c01300ba002c00a800f00ee001c2ab83071ef2356416d805700de1eec03284bf0b3217040358028800f155c6ac813d1d8236847b186ff181e0c8431c8eb1052e04c400d85a0800301ac034802b009e001c02880110002012c2ee83db001a396c00480390d62008a004c06b009e001c0288011001200c4034802b0002012c1ed8d970da21ccc2ee8055005e) (ReplayFast.packedGroup 1 0x400181810009000e003800900060034247800a801b0034001800f00120444222801101c20dd41d240118bce189c122862e801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20395 : (runProg 6 (evenMask 217) (s20395,get4 s20395 0) p20395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20395 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4641 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1155,(R Z5565 u109 109),Z1155,Z1155⟩,⟨Z2221,Z7173,Z2221,Z2221⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4816 u78 78) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1413 32),(R Z5788 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7478 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3539⟩,⟨⟨(R u91 Z535 91),(R (R Z5105 u86 86) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1706,(R (R Z6448 u64 64) u128 128),Z1706,Z1706⟩,Z2716,Z3823⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5285 u109 109),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1971,Z6908,Z1971,Z1971⟩,(R u57 Z2914 57),(R Z4143 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 Z1215 120),Z5662,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2241,(R Z7235 u47 47),Z2241,Z2241⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z339 4),(R Z4847 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1499,(R Z5835 u109 109),Z1499,Z1499⟩,⟨(R Z2503 u128 128),(R Z7620 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3677⟩,⟨⟨(R u68 Z586 68),(R (R Z5151 u86 86) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1813,(R Z6678 u47 47),Z1813,Z1813⟩,(R u117 Z2747 117),Z3875⟩,⟨⟨Z914,Z5358,Z914,Z914⟩,⟨Z2016,(R Z6942 u46 46),Z2016,Z2016⟩,(R u121 Z2939 121),Z4199⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4762 u78 78) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1302,(R Z5708 u106 106),Z1302,Z1302⟩,⟨Z2278,Z7302,Z2278,Z2278⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z379 68),(R Z4870 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1518 30),Z6038,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2599,(R (R Z7726 u64 64) u128 128),Z2599,Z2599⟩,Z3725⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5181 u86 86),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u68 Z1854 68),(R Z6745 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2784 117),(R Z3982 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5522 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2060,(R Z7028 u47 47),Z2060,Z2060⟩,(R u57 Z2955 57),Z4416⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4782 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1374 91),(R Z5758 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z7391 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3375⟩,⟨⟨Z436,(R Z4896 u78 78),Z436,Z436⟩,⟨(R u91 Z1597 91),(R (R Z6230 u64 64) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2660,(R Z7824 u47 47),Z2660,Z2660⟩,Z3775⟩,⟨⟨(R u15 Z713 15),Z5233,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 Z1913 117),(R Z6825 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2846 117),(R Z4029 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z5542 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7079 u47 47),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u121 Z3026 121),(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1163,Z5571,Z1163,Z1163⟩,⟨Z2226,(R Z7184 u46 46),Z2226,Z2226⟩,Z3093⟩,⟨⟨Z281,(R Z4820 u78 78),Z281,Z281⟩,⟨(R u91 Z1429 91),(R Z5795 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2481,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2481,Z2481⟩,Z3589⟩,⟨⟨(R u4 Z555 4),(R Z5109 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1729,(R (R Z6530 u64 64) u128 128),Z1729,Z1729⟩,(R u53 Z2729 53),Z3837⟩,⟨⟨(R u1 Z814 1),Z5300,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,(R Z6914 u47 47),Z1975,Z1975⟩,(R u57 Z2926 57),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4726,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1256 u27 27),(R Z5671 u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2248,(R Z7261 u46 46),Z2248,Z2248⟩,Z3158⟩,⟨⟨(R u4 Z346 4),(R Z4854 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5862,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7659 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3686⟩,⟨⟨(R u68 Z592 68),(R (R Z5157 u86 86) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1817,(R (R Z6690 u46 46) u47 47),Z1817,Z1817⟩,(R u117 Z2751 117),Z3880⟩,⟨⟨(R Z938 u27 27),(R Z5375 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2024,(R Z6968 u47 47),Z2024,Z2024⟩,(R u121 Z2943 121),Z4245⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4767 u78 78) u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1330,Z5720,Z1330,Z1330⟩,⟨(R Z2290 u106 106),(R Z7328 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z4876 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z6100 u64 64) u128 128),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2607,(R Z7779 u47 47),Z2607,Z2607⟩,Z3733⟩,⟨⟨Z657,(R Z5191 u86 86),Z657,Z657⟩,⟨(R u68 Z1862 68),Z6773,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2818 53),(R Z3988 u78 78)⟩,⟨⟨(R u68 Z1002 68),Z5527,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u120 Z2068 120),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2976 121),Z4491⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4788 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1381 91),(R (R Z5763 u106 106) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,(R (R Z7410 u64 64) u128 128),Z2432,Z2432⟩,Z3417⟩,⟨⟨Z462,(R Z4903 u78 78),Z462,Z462⟩,⟨(R u32 Z1614 32),(R Z6280 u46 46),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2668,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2668,Z2668⟩,Z3782⟩,⟨⟨(R u15 Z722 15),(R Z5258 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1945 u46 46),(R (R Z6862 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u120 Z2892 120),(R Z4039 u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z5548 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2160,(R Z7114 u46 46),Z2160,Z2160⟩,(R u121 Z3036 121),(R Z4581 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4681,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1174,Z5579,Z1174,Z1174⟩,⟨Z2233,Z7197,Z2233,Z2233⟩,(R Z3101 u128 128)⟩,⟨⟨(R u15 Z301 15),(R Z4825 u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1446 u96 96),Z5816,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2487,(R (R Z7511 u64 64) u128 128),Z2487,Z2487⟩,Z3613⟩,⟨⟨(R u4 Z563 4),(R Z5131 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1762 u106 106),(R (R Z6628 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2738 117),Z3859⟩,⟨⟨Z864,Z5306,Z864,Z864⟩,⟨(R Z1998 u47 47),Z6924,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2931 121),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4752 u78 78) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5682 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2255,(R Z7280 u47 47),Z2255,Z2255⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u68 Z365 68),(R (R Z4859 u78 78) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u30 Z1510 30),Z5958,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7675 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3708⟩,⟨⟨(R u15 Z603 15),(R (R Z5166 u86 86) u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u4 Z1833 4),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2759 53),Z3884⟩,⟨⟨(R u91 Z961 91),(R Z5395 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2029,Z7004,Z2029,Z2029⟩,(R u57 Z2947 57),Z4290⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4773 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1338,(R Z5730 u109 109),Z1338,Z1338⟩,⟨(R Z2294 u106 106),(R Z7366 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3337⟩,⟨⟨(R u65 Z418 65),(R (R Z4882 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z6154 u46 46),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2613,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2613,Z2613⟩,Z3739⟩,⟨⟨(R u30 Z664 30),Z5224,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u53 Z1874 53),(R (R Z6778 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2822 53),(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R Z5532 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u120 Z2073 120),Z7053,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z2998 u106 106),Z4505⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4792 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1389 91),(R Z5772 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2448 u109 109),(R (R Z7443 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3465⟩,⟨⟨(R Z490 u106 106),(R Z5076 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1623 32),(R Z6336 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u120 Z2693 120),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3789⟩,⟨⟨Z758,Z5266,Z758,Z758⟩,⟨Z1954,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1954,Z1954⟩,(R u120 Z2901 120),(R Z4044 u78 78)⟩,⟨⟨(R u30 Z1093 30),Z5554,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2210 u47 47),(R Z7148 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4588 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,Z5586,Z1181,Z1181⟩,⟨Z2237,(R Z7212 u47 47),Z2237,Z2237⟩,Z3105⟩,⟨⟨(R Z332 u79 79),(R (R Z4841 u78 78) u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1495 u94 94),(R Z5826 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2495,(R (R Z7577 u64 64) u128 128),Z2495,Z2495⟩,Z3644⟩,⟨⟨(R u68 Z577 68),(R Z5142 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1782,(R (R Z6652 u64 64) u128 128),Z1782,Z1782⟩,(R u117 Z2742 117),Z3866⟩,⟨⟨Z889,Z5334,Z889,Z889⟩,⟨Z2007,Z6937,Z2007,Z2007⟩,(R u121 Z2935 121),(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1291,Z5700,Z1291,Z1291⟩,⟨Z2266,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2266,Z2266⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z4866 u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z6014 u46 46),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2582,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2582,Z2582⟩,Z3716⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5175 u86 86),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1838 4),Z6725,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2763 53),Z3966⟩,⟨⟨(R u4 Z978 4),Z5406,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u56 56),(R Z7013 u47 47),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2951 57),Z4374⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4777 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1369 91),Z5746,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2320 u46 46),(R Z7379 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R Z4889 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1573 15),Z6174,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2637,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2637,Z2637⟩,Z3759⟩,⟨⟨(R u15 Z707 15),Z5228,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1900 117),(R Z6790 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u68 Z1016 68),Z5537,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2089 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3002 57),Z4545⟩⟩,⟨⟨⟨Z248,(R Z4797 u78 78),Z248,Z248⟩,⟨(R u91 Z1393 91),(R Z5780 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2452 u79 79),(R (R Z7460 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3498⟩,⟨⟨(R u15 Z500 15),(R Z5083 u86 86),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u65 Z1694 65),(R (R Z6398 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2703 120),Z3803⟩,⟨⟨(R u32 Z774 32),(R Z5275 u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1965,(R Z6897 u46 46),Z1965,Z1965⟩,(R u120 Z2908 120),(R Z4122 u86 86)⟩,⟨⟨Z1137,(R Z5560 u109 109),Z1137,Z1137⟩,⟨Z2216,(R Z7159 u46 46),Z2216,Z2216⟩,Z3072,(R Z4622 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4642 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1158,Z5566,Z1158,Z1158⟩,⟨Z2222,Z7179,Z2222,Z2222⟩,Z3086⟩,⟨⟨(R Z277 u86 86),(R Z4817 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u91 Z1422 91),(R Z5789 u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7480 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3540⟩,⟨⟨(R Z541 u79 79),(R Z5106 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1712,(R (R Z6490 u64 64) u128 128),Z1712,Z1712⟩,(R u53 Z2721 53),Z3830⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5290 u109 109),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1972,Z6909,Z1972,Z1972⟩,(R u57 Z2917 57),(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4721,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u120 Z1218 120),(R Z5663 u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2242,(R (R Z7237 u64 64) u128 128),Z2242,Z2242⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4849 u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5837 u109 109),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2505 u128 128),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3682⟩,⟨⟨(R u68 Z587 68),(R (R Z5154 u86 86) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1814,Z6682,Z1814,Z1814⟩,(R u117 Z2748 117),Z3876⟩,⟨⟨(R Z915 u86 86),Z5360,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2021,(R Z6943 u47 47),Z2021,Z2021⟩,(R u121 Z2940 121),Z4220⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4763 u78 78) u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u30 Z1305 30),(R (R Z5709 u106 106) u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2285,(R Z7303 u46 46),Z2285,Z2285⟩,Z3257⟩,⟨⟨Z384,(R Z4873 u78 78),Z384,Z384⟩,⟨(R u30 Z1520 30),Z6042,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2600,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2600,Z2600⟩,Z3726⟩,⟨⟨Z653,(R Z5182 u86 86),Z653,Z653⟩,⟨(R u68 Z1857 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2787 117),(R Z3983 u78 78)⟩,⟨⟨(R u4 Z989 4),Z5523,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u120 Z2062 120),(R (R Z7030 u64 64) u128 128),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2956 57),Z4418⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4783 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1375 91),(R Z5759 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7392 u46 46) u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3376⟩,⟨⟨Z440,(R Z4897 u78 78),Z440,Z440⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6232 u64 64) u128 128),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2661,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2661,Z2661⟩,Z3776⟩,⟨⟨(R u15 Z716 15),Z5234,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1924,(R (R Z6828 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2847 117),(R Z4032 u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5543 u106 106) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,(R (R Z7081 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z3027 121),(R Z4572 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1165,Z5572,Z1165,Z1165⟩,⟨Z2228,(R (R Z7187 u64 64) u128 128),Z2228,Z2228⟩,Z3098⟩,⟨⟨(R u15 Z289 15),(R Z4821 u78 78),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u91 Z1430 91),Z5801,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2482,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2482,Z2482⟩,Z3591⟩,⟨⟨(R u4 Z557 4),(R Z5112 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1734,(R (R Z6532 u64 64) u128 128),Z1734,Z1734⟩,(R u53 Z2735 53),Z3839⟩,⟨⟨(R u1 Z819 1),Z5301,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1976,(R (R Z6916 u64 64) u128 128),Z1976,Z1976⟩,(R u57 Z2928 57),(R Z4167 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4729,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5672 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2250,(R Z7262 u47 47),Z2250,Z2250⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4856 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u30 Z1505 30),Z5866,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7666 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨Z595,(R Z5159 u86 86),Z595,Z595⟩,⟨(R u4 Z1825 4),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2752 117),Z3881⟩,⟨⟨(R Z941 u27 27),(R Z5376 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2026,(R Z6978 u46 46),Z2026,Z2026⟩,(R u121 Z2944 121),Z4246⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4768 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1335 u94 94),Z5723,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2291 u106 106),(R Z7339 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3263⟩,⟨⟨(R u1 Z395 1),(R (R Z4877 u78 78) u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1557 32),Z6106,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2608,(R Z7784 u47 47),Z2608,Z2608⟩,Z3735⟩,⟨⟨(R u30 Z658 30),(R Z5192 u86 86),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u68 Z1863 68),Z6774,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2819 53),(R Z4004 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z5529,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u120 Z2070 120),Z7037,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2977 121),Z4494⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4789 u78 78) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1384 91),(R (R Z5766 u106 106) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2433,(R Z7431 u47 47),Z2433,Z2433⟩,Z3422⟩,⟨⟨Z464,(R Z5059 u86 86),Z464,Z464⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z6290 u64 64) u128 128),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2680,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2680,Z2680⟩,Z3784⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5260 u109 109),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1947,(R Z6865 u46 46),Z1947,Z1947⟩,(R u120 Z2895 120),(R Z4040 u78 78)⟩,⟨⟨(R u30 Z1087 30),(R Z5549 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2161 u46 46),(R (R Z7117 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3037 121),(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1177,Z5580,Z1177,Z1177⟩,⟨Z2234,(R Z7198 u46 46),Z2234,Z2234⟩,Z3102⟩,⟨⟨(R Z328 u79 79),(R Z4838 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1447,(R Z5821 u109 109),Z1447,Z1447⟩,⟨Z2489,(R (R Z7521 u64 64) u128 128),Z2489,Z2489⟩,Z3619⟩,⟨⟨(R u4 Z564 4),(R Z5136 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1763 u106 106),(R Z6642 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2739 117),Z3860⟩,⟨⟨Z871,Z5310,Z871,Z871⟩,⟨(R Z2001 u47 47),(R Z6928 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2932 121),(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4754 u78 78) u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5685 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2259,(R (R Z7287 u46 46) u47 47),Z2259,Z2259⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5966,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2560,(R (R Z7677 u64 64) u128 128),Z2560,Z2560⟩,Z3710⟩,⟨⟨Z609,(R (R Z5169 u86 86) u109 109),Z609,Z609⟩,⟨(R u4 Z1834 4),(R (R Z6710 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2760 53),Z3885⟩,⟨⟨Z966,Z5401,Z966,Z966⟩,⟨Z2030,(R Z7005 u46 46),Z2030,Z2030⟩,(R u57 Z2948 57),Z4305⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4774 u78 78) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1339 u94 94),(R Z5731 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7367 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3339⟩,⟨⟨(R u65 Z421 65),(R Z4886 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1567 15),(R (R Z6166 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2623,Z7797,Z2623,Z2623⟩,Z3741⟩,⟨⟨(R u30 Z666 30),(R Z5225 u106 106),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u53 Z1879 53),Z6787,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4013 u78 78)⟩,⟨⟨(R u68 Z1012 68),Z5533,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u120 Z2076 120),Z7062,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z2999,Z4506⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4793 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1390 91),(R Z5773 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7456,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3467⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5078 u86 86) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z6346 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u120 Z2697 120),Z3791⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5269 u106 106) u109 109),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1957,Z6884,Z1957,Z1957⟩,(R u120 Z2904 120),(R Z4045 u78 78)⟩,⟨⟨Z1129,Z5556,Z1129,Z1129⟩,⟨(R Z2212 u47 47),(R (R Z7151 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u91 Z3041 91) 121),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4702,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z5653 u106 106),Z1182,Z1182⟩,⟨Z2238,(R Z7223 u46 46),Z2238,Z2238⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z333 u79 79),(R Z4842 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1496 u94 94),(R Z5827 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2498,(R (R Z7587 u64 64) u128 128),Z2498,Z2498⟩,Z3671⟩,⟨⟨(R u68 Z580 68),(R Z5145 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1788,(R Z6662 u47 47),Z1788,Z1788⟩,(R u117 Z2743 117),Z3868⟩,⟨⟨Z890,Z5339,Z890,Z890⟩,⟨Z2008,Z6938,Z2008,Z2008⟩,(R u121 Z2936 121),(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4759 u78 78) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 Z1294 30),Z5701,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2267,Z7298,Z2267,Z2267⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z4867 u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z6026 u64 64) u128 128),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2584,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2584,Z2584⟩,Z3719⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z5176 u86 86),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1848 68),(R Z6727 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 (R u117 Z2780 117) 120),(R (R Z3977 u78 78) u86 86)⟩,⟨⟨(R u4 Z980 4),Z5409,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2056 u56 56),(R Z7018 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z2952 57),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4778 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1370 91),Z5750,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2388,Z7383,Z2388,Z2388⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z4891 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1590 91),(R Z6222 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2647,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2647,Z2647⟩,Z3760⟩,⟨⟨(R u15 Z708 15),Z5229,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u117 Z1903 117),(R (R Z6792 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2843 117),(R Z4025 u78 78)⟩,⟨⟨Z1023,Z5539,Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z7071,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3010 57),Z4546⟩⟩,⟨⟨⟨Z249,(R Z4798 u78 78),Z249,Z249⟩,⟨Z1394,(R Z5781 u106 106),Z1394,Z1394⟩,⟨(R (R Z2453 u79 79) u109 109),Z7461,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3500⟩,⟨⟨(R u15 Z506 15),(R Z5085 u86 86),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u65 Z1698 65),(R (R Z6400 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2706,Z3806⟩,⟨⟨(R u32 Z778 32),(R Z5276 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1966,(R Z6898 u47 47),Z1966,Z1966⟩,(R (R u120 Z2909 120) u128 128),(R Z4126 u86 86)⟩,⟨⟨Z1146,(R Z5561 u109 109),Z1146,Z1146⟩,⟨Z2217,(R Z7160 u47 47),Z2217,Z2217⟩,(R Z3073 u64 64),(R Z4628 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4643 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1160,Z5567,Z1160,Z1160⟩,⟨Z2223,Z7180,Z2223,Z2223⟩,Z3087⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4818 u78 78) u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u91 Z1423 91),(R Z5791 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7482 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3543⟩,⟨⟨(R u4 Z548 4),(R (R Z5107 u86 86) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1720,(R (R Z6492 u64 64) u128 128),Z1720,Z1720⟩,(R u53 Z2724 53),Z3833⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5296,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1973,Z6910,Z1973,Z1973⟩,(R u57 Z2921 57),(R (R Z4150 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4722,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5664 u106 106) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2243,(R Z7245 u47 47),Z2243,Z2243⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z341 4),(R Z4850 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5852,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R Z2506 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3683⟩,⟨⟨(R u68 Z589 68),(R (R Z5155 u86 86) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1815,(R (R Z6686 u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2749 117),Z3877⟩,⟨⟨(R Z916 u86 86),Z5371,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2022,(R (R Z6945 u64 64) u128 128),Z2022,Z2022⟩,(R u121 Z2941 121),Z4241⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4765 u78 78) u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1317,(R Z5714 u106 106),Z1317,Z1317⟩,⟨Z2287,(R Z7304 u47 47),Z2287,Z2287⟩,(R Z3258 u128 128)⟩,⟨⟨Z387,(R Z4874 u78 78),Z387,Z387⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨Z2601,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2601,Z2601⟩,Z3727⟩,⟨⟨Z654,(R Z5186 u86 86),Z654,Z654⟩,⟨(R u68 Z1859 68),(R Z6761 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2806,(R Z3984 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z5524 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u120 Z2064 120),(R (R Z7031 u46 46) u47 47),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2973 121),Z4472⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4785 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1377 91),(R Z5760 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3380⟩,⟨⟨Z459,(R Z4901 u78 78),Z459,Z459⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6234,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2665,(R Z7834 u47 47),Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u15 Z717 15),Z5247,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1925,(R Z6852 u46 46),Z1925,Z1925⟩,(R u117 Z2848 117),(R Z4037 u78 78)⟩,⟨⟨(R u117 Z1065 117),(R Z5544 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2157 u46 46),(R (R Z7094 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3028 121),(R Z4577 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z5575,Z1167,Z1167⟩,⟨Z2230,Z7193,Z2230,Z2230⟩,(R Z3099 u128 128)⟩,⟨⟨(R u15 Z290 15),(R Z4823 u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1435,Z5810,Z1435,Z1435⟩,⟨Z2484,(R (R Z7488 u64 64) u128 128),Z2484,Z2484⟩,Z3595⟩,⟨⟨(R u4 Z560 4),(R Z5113 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1760 u106 106),(R (R Z6626 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2736 53),Z3854⟩,⟨⟨(R u65 Z840 65),Z5304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z6917,Z1977,Z1977⟩,(R u57 Z2929 57),(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4730,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1268 121),Z5678,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2253,(R Z7269 u47 47),Z2253,Z2253⟩,Z3201⟩,⟨⟨(R u4 Z352 4),(R Z4857 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1508 30),Z5868,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7670 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩,⟨⟨Z599,(R Z5162 u86 86),Z599,Z599⟩,⟨(R u4 Z1827 4),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2753,Z3882⟩,⟨⟨(R Z942 u27 27),(R Z5379 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2027,(R Z6979 u47 47),Z2027,Z2027⟩,(R u121 Z2945 121),Z4248⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4770 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1336 u94 94),(R Z5726 u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2292 u106 106),(R (R Z7342 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3317⟩,⟨⟨(R u1 Z404 1),(R (R Z4880 u78 78) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6110,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2609,(R Z7788 u47 47),Z2609,Z2609⟩,Z3737⟩,⟨⟨(R u30 Z660 30),Z5194,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u68 Z1864 68),(R Z6775 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2820 53),(R Z4008 u78 78)⟩,⟨⟨(R u68 Z1006 68),Z5530,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2071,Z7038,Z2071,Z2071⟩,(R u121 Z2979 121),Z4496⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4790 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1386 91),(R (R Z5767 u106 106) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2435,(R (R Z7433 u64 64) u128 128),Z2435,Z2435⟩,Z3462⟩,⟨⟨(R Z487 u78 78),(R Z5067 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R Z6292 u64 64) u128 128),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2681,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2681,Z2681⟩,Z3786⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5262,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1949 u46 46),(R Z6870 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u120 Z2897 120),(R Z4041 u78 78)⟩,⟨⟨Z1088,(R Z5551 u109 109),Z1088,Z1088⟩,⟨Z2189,(R (R Z7127 u64 64) u128 128),Z2189,Z2189⟩,(R u121 (R u91 Z3038 91) 121),(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4685,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1178,Z5584,Z1178,Z1178⟩,⟨Z2235,(R Z7199 u47 47),Z2235,Z2235⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z329 u79 79),(R (R Z4839 u78 78) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1473,(R Z5822 u109 109),Z1473,Z1473⟩,⟨Z2491,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2491,Z2491⟩,Z3620⟩,⟨⟨(R u4 Z566 4),(R Z5137 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1764 u106 106),Z6646,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2740 117),Z3861⟩,⟨⟨Z882,Z5312,Z882,Z882⟩,⟨(R Z2002 u47 47),(R Z6929 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2933 121),(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4756 u78 78) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),(R Z5686 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2261,Z2261⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u68 Z367 68),(R (R Z4861 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5970,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2576,(R Z7679 u47 47),Z2576,Z2576⟩,Z3712⟩,⟨⟨(R u15 Z612 15),(R (R Z5170 u86 86) u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u4 Z1836 4),(R (R Z6712 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2761 53),Z3886⟩,⟨⟨(R u4 Z973 4),Z5402,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2032,(R Z7006 u47 47),Z2032,Z2032⟩,(R u57 Z2949 57),Z4306⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4775 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1340 u94 94),Z5737,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7373 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3341⟩,⟨⟨(R u65 Z422 65),(R Z4887 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1568,(R (R Z6168 u64 64) u128 128),Z1568,Z1568⟩,⟨Z2634,(R Z7800 u47 47),Z2634,Z2634⟩,Z3756⟩,⟨⟨(R u30 Z669 30),Z5226,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u53 Z1885 53),Z6788,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4016 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z5534 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,Z7063,Z2083,Z2083⟩,(R u57 Z3000 57),Z4512⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4794 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1391 91),(R Z5776 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z7457 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3493⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5080 u86 86) u109 109),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1689 65),(R (R Z6348 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2698 120),Z3799⟩,⟨⟨(R u15 Z762 15),(R Z5270 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1959,Z6885,Z1959,Z1959⟩,(R (R u120 Z2906 120) u128 128),(R Z4046 u78 78)⟩,⟨⟨Z1134,Z5557,Z1134,Z1134⟩,⟨(R Z2214 u47 47),(R Z7154 u46 46),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3052,Z4613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4704,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1184 32),(R Z5655 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2239,(R Z7224 u47 47),Z2239,Z2239⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z334,(R Z4843 u78 78),Z334,Z334⟩,⟨(R Z1497 u94 94),(R Z5830 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2501 u128 128),(R Z7601 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3674⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1796,(R (R Z6670 u64 64) u128 128),Z1796,Z1796⟩,(R u117 Z2744 117),Z3873⟩,⟨⟨(R Z911 u86 86),Z5352,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2012,Z6940,Z2012,Z2012⟩,(R u121 Z2937 121),Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u30 Z1299 30),Z5705,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2268,Z7299,Z2268,Z2268⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4868 u78 78) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R (R Z6028 u64 64) u128 128),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2585,(R (R Z7687 u64 64) u128 128),Z2585,Z2585⟩,Z3721⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z5177 u86 86),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1851 68),Z6742,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R u117 Z2781 117) 120),(R (R Z3979 u78 78) u86 86)⟩,⟨⟨(R u4 Z984 4),Z5417,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2058,(R Z7019 u47 47),Z2058,Z2058⟩,(R u57 Z2953 57),Z4404⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4779 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1372 91),Z5752,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z7384 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3355⟩,⟨⟨(R u65 Z430 65),(R Z4892 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1592 91),(R Z6224 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,(R (R Z7817 u64 64) u128 128),Z2649,Z2649⟩,Z3762⟩,⟨⟨(R u15 Z710 15),Z5230,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1907 117),(R (R Z6805 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2844 117),(R Z4026 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z5540,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2123 121),Z7076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57),Z4548⟩⟩,⟨⟨⟨Z250,(R Z4814 u78 78),Z250,Z250⟩,⟨(R u32 Z1407 32),(R Z5782 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2454,(R (R Z7467 u64 64) u128 128),Z2454,Z2454⟩,Z3505⟩,⟨⟨(R Z517 u27 27),(R Z5086 u86 86),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2709 120),Z3808⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5282,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1969,Z6901,Z1969,Z1969⟩,(R (R u120 Z2910 120) u128 128),(R Z4136 u86 86)⟩,⟨⟨Z1151,(R Z5563 u109 109),Z1151,Z1151⟩,⟨Z2219,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2219,Z2219⟩,(R Z3074 u64 64),(R Z4632 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4648 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,Z5570,Z1161,Z1161⟩,⟨Z2224,Z7183,Z2224,Z2224⟩,Z3092⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4819 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u91 Z1424 91),(R Z5794 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7483 u46 46) u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3555⟩,⟨⟨(R u4 Z551 4),(R Z5108 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1726,(R (R Z6529 u64 64) u128 128),Z1726,Z1726⟩,(R u53 Z2728 53),Z3835⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5297,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1974,(R Z6913 u46 46),Z1974,Z1974⟩,(R u57 Z2922 57),(R (R Z4158 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4723,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1235,(R Z5670 u106 106),Z1235,Z1235⟩,⟨Z2245,Z7260,Z2245,Z2245⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z4851 u78 78) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5860,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684⟩,⟨⟨(R u68 Z590 68),(R (R Z5156 u86 86) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1816,(R (R Z6688 u64 64) u128 128),Z1816,Z1816⟩,(R u117 Z2750 117),Z3878⟩,⟨⟨Z917,(R (R Z5374 u106 106) u109 109),Z917,Z917⟩,⟨Z2023,(R Z6967 u46 46),Z2023,Z2023⟩,(R u121 Z2942 121),Z4243⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4766 u78 78) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1328,(R Z5715 u106 106),Z1328,Z1328⟩,⟨(R Z2289 u106 106),(R (R Z7306 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4875 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1555 32),(R Z6090 u47 47),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2602,(R Z7773 u47 47),Z2602,Z2602⟩,Z3729⟩,⟨⟨(R u30 Z655 30),(R Z5190 u86 86),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u68 Z1860 68),Z6764,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2817 53),(R Z3986 u78 78)⟩,⟨⟨(R u68 Z999 68),Z5525,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u120 Z2066 120),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2974 121),(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4787 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1379 91),(R (R Z5761 u106 106) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3413⟩,⟨⟨Z461,(R Z4902 u78 78),Z461,Z461⟩,⟨(R u32 Z1612 32),(R Z6278 u46 46),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2666,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u15 Z719 15),Z5255,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1937,(R Z6859 u46 46),Z1937,Z1937⟩,(R u120 Z2891 120),(R Z4038 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z5546 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2159 u46 46),(R Z7103 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4578 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4676,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1169,Z5578,Z1169,Z1169⟩,⟨Z2232,Z7194,Z2232,Z2232⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z295 15),(R Z4824 u78 78),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1436,Z5814,Z1436,Z1436⟩,⟨Z2485,Z7501,Z2485,Z2485⟩,Z3596⟩,⟨⟨(R u4 Z561 4),(R (R Z5128 u86 86) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1761,(R (R Z6627 u64 64) u128 128),Z1761,Z1761⟩,(R u117 Z2737 117),Z3858⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1984,Z6923,Z1984,Z1984⟩,(R u121 Z2930 121),(R Z4169 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4751 u78 78) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5679,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2254,(R Z7275 u47 47),Z2254,Z2254⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z361 68),(R Z4858 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u30 Z1509 30),Z5872,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3707⟩,⟨⟨(R u15 Z602 15),(R (R Z5165 u86 86) u109 109),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u4 Z1831 4),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2758 53),Z3883⟩,⟨⟨(R u91 Z958 91),(R Z5390 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2028,(R (R Z6981 u64 64) u128 128),Z2028,Z2028⟩,Z2946,Z4258⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4772 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1337 u94 94),(R Z5727 u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2293,Z7365,Z2293,Z2293⟩,Z3331⟩,⟨⟨(R u65 Z415 65),(R (R Z4881 u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1562 32),Z6140,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2611,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2611,Z2611⟩,Z3738⟩,⟨⟨Z663,Z5223,Z663,Z663⟩,⟨Z1871,(R Z6776 u47 47),Z1871,Z1871⟩,(R u53 Z2821 53),(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u68 Z1008 68),Z5531,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u120 Z2072 120),Z7048,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2981 121),Z4501⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4791 u78 78) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1388 91),(R Z5768 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2444,Z7439,Z2444,Z2444⟩,Z3464⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5074 u86 86),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6334 u46 46),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2691 u56 56),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3787⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5265,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1952,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1952,Z1952⟩,(R u120 Z2898 120),(R Z4043 u78 78)⟩,⟨⟨(R u30 Z1090 30),Z5552,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2198,(R Z7142 u47 47),Z2198,Z2198⟩,(R u121 Z3039 121),(R Z4586 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1179,Z5585,Z1179,Z1179⟩,⟨Z2236,(R (R Z7201 u64 64) u128 128),Z2236,Z2236⟩,(R Z3104 u128 128)⟩,⟨⟨Z330,(R Z4840 u78 78),Z330,Z330⟩,⟨Z1487,(R Z5823 u109 109),Z1487,Z1487⟩,⟨Z2493,(R Z7574 u46 46),Z2493,Z2493⟩,Z3641⟩,⟨⟨(R u68 Z574 68),(R Z5139 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1765,(R (R Z6650 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2741 117),Z3863⟩,⟨⟨Z888,Z5329,Z888,Z888⟩,⟨(R Z2003 u47 47),(R (R Z6931 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2934 121),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4757 u78 78) u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1288,Z5692,Z1288,Z1288⟩,⟨Z2264,(R Z7290 u47 47),Z2264,Z2264⟩,Z3211⟩,⟨⟨(R u68 Z371 68),(R (R Z4865 u78 78) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6000,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2581,(R (R Z7681 u64 64) u128 128),Z2581,Z2581⟩,Z3713⟩,⟨⟨(R u15 Z615 15),(R Z5172 u86 86),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1837 4),Z6716,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2762 53),(R Z3894 u78 78)⟩,⟨⟨(R u4 Z976 4),Z5405,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2053 u56 56),(R Z7012 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2950 57),Z4310⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4776 u78 78) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u91 Z1368 91),Z5741,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7376 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R Z4888 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1569 15),Z6170,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2635,(R Z7805 u47 47),Z2635,Z2635⟩,Z3758⟩,⟨⟨(R u15 Z706 15),(R Z5227 u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 Z1888 53),(R Z6789 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u120 (R u117 Z2835 117) 120),(R (R Z4017 u78 78) u109 109)⟩,⟨⟨(R u68 Z1015 68),Z5535,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2086 57),(R Z7065 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3001 57),Z4520⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4796 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1392 91),(R Z5777 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z7458 u47 47),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3495⟩,⟨⟨Z493,(R Z5082 u86 86),Z493,Z493⟩,⟨(R u65 Z1692 65),Z6372,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2699 120),Z3801⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5274 u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1961,Z6886,Z1961,Z1961⟩,(R (R u120 Z2907 120) u128 128),(R Z4048 u78 78)⟩,⟨⟨Z1135,(R Z5559 u109 109),Z1135,Z1135⟩,⟨(R Z2215 u47 47),(R Z7155 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3060,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4705,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1187 32),Z5661,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2240,(R Z7234 u46 46),Z2240,Z2240⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z335 4),(R Z4846 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1498 u94 94),(R Z5831 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2502,(R Z7615 u47 47),Z2502,Z2502⟩,Z3675⟩,⟨⟨(R u68 Z583 68),(R (R Z5150 u86 86) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1808,(R (R Z6672 u64 64) u128 128),Z1808,Z1808⟩,(R u117 Z2745 117),Z3874⟩,⟨⟨(R Z913 u86 86),(R Z5353 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2014,Z6941,Z2014,Z2014⟩,(R u121 Z2938 121),Z4197⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4761 u78 78) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1300 30),Z5707,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2274,Z7301,Z2274,Z2274⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z4869 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1517 30),Z6034,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2598,(R (R Z7711 u64 64) u128 128),Z2598,Z2598⟩,Z3722⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5180 u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1853 68),Z6743,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R u117 Z2782 117) 120),(R Z3981 u78 78)⟩,⟨⟨(R u4 Z986 4),Z5521,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u120 Z2059 120),(R Z7027 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2954 57),Z4414⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4781 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1373 91),(R Z5754 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7389 u47 47),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3357⟩,⟨⟨(R u65 Z431 65),(R Z4895 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1594,Z6226,Z1594,Z1594⟩,⟨Z2658,(R Z7820 u47 47),Z2658,Z2658⟩,Z3763⟩,⟨⟨(R u15 Z711 15),Z5232,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u117 Z1909 117),(R Z6814 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2845 117),(R Z4028 u78 78)⟩,⟨⟨(R u53 Z1032 53),Z5541,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2125 121),Z7077,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57),(R (R Z4560 u106 106) u109 109)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R Z4815 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u32 Z1412 32),(R Z5786 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2472,(R (R Z7473 u64 64) u128 128),Z2472,Z2472⟩,Z3538⟩,⟨⟨(R u91 Z529 91),(R Z5087 u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u65 Z1703 65),(R (R Z6446 u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2710 120),Z3809⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5283,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1970,Z6902,Z1970,Z1970⟩,(R (R u120 Z2911 120) u128 128),(R Z4142 u86 86)⟩,⟨⟨Z1153,(R Z5564 u109 109),Z1153,Z1153⟩,⟨Z2220,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2220,Z2220⟩,(R Z3075 u64 64),(R Z4637 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20395 ok20395)
