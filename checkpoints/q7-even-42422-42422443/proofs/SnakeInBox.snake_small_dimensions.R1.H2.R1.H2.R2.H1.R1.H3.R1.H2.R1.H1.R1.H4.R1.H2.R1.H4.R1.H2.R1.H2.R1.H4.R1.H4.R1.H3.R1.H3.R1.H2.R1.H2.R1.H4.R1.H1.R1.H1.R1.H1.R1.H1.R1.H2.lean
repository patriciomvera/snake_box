import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22186 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106032) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 1022413883576811558) (lf 11342766245) (lf 11342766245)) (node (lf 52232104501263) (lf 1044936278686892088) (lf 52232104501263) (lf 52232104501263)) (lf 136905775456473)) (node (node (lf 1812045835) (lf 11677564974) (lf 1812045835) (lf 1812045835)) (node (lf 91882494582086001678942224) (lf 140754334384208) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900403601495359512) (lf 8560136014899087638560) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162383)) (node (node (lf 1243022085866012676) (lf 13825441870) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12416622761) (lf 792716007319142414) (lf 12416622761) (lf 12416622761)) (node (lf 62129454243941) (lf 8191327243009885143088) (lf 62129454243941) (lf 62129454243941)) (lf 3342663)) (node (node (lf 122608365609119) (lf 1022431474152505358) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228259873) (lf 828759092217905172) (lf 4228259873) (lf 4228259873)) (lf 17114718439) (lf 1089543))) (node (node (node (lf 1597573) (lf 136348368339064) (lf 1597573) (lf 1597573)) (node (lf 3959775243) (lf 936845486160740400) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092016033906830) (lf 140753058840680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056379)) (node (node (lf 43433863667727) (lf 98963563315252) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466531) (lf 1044912086343385100) (lf 1466531) (lf 1466531)) (node (lf 69825364451407) (lf 1153049058693939232) (lf 69825364451407) (lf 69825364451407)) (lf 3178785)) (node (node (lf 12416393367) (lf 139646433460314) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 7674584203072756809742) (lf 105016045559987) (lf 105016045559987)) (node (lf 136355080077480) (lf 7674701321951836094524) (lf 136355080077480) (lf 136355080077480)) (lf 3359067)) (node (node (lf 1297054836638023696) (lf 124809468690452) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55530505150531) (lf 140750105313300) (lf 55530505150531) (lf 55530505150531)) (lf 958515) (lf 126452763508780))) (node (node (node (lf 1351813) (lf 136350046027806) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 1044959920468590648) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761491) (lf 1153024869035114522) (lf 1761491) (lf 1761491)) (lf 141304358887647)) (node (node (lf 1140973581) (lf 12482871354) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 1153011673955860492) (lf 103916265447589) (lf 103916265447589)) (node (lf 843875) (lf 6789194543922755797030) (lf 843875) (lf 843875)) (lf 3440941)) (node (node (lf 837756402512576650) (lf 1144039658134306916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074925) (lf 1153025967741452302) (lf 4094074925) (lf 4094074925)) (node (lf 2056431) (lf 1153035866970128452) (lf 2056431) (lf 2056431)) (lf 3457387)) (node (node (lf 88255274414891845003001860) (lf 1022424877887946778) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 1044919786012475418) (lf 963883583311200390) (lf 963883583311200390)) (lf 1728691) (lf 12080701492))) (node (node (node (lf 335897) (lf 8322121772) (lf 335897) (lf 335897)) (node (lf 8781442908838841073806) (lf 140754334220348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 6936768493214165762080) (lf 135804653084887) (lf 135804653084887)) (lf 3326211)) (node (node (lf 14026940557) (lf 126450683035724) (lf 14026940557) (lf 14026940557)) (node (lf 12013854871) (lf 1153049057351761932) (lf 12013854871) (lf 12013854871)) (node (lf 1062975421309026468) (lf 7010609521500759752752) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3350935)) (node (node (lf 52229017165839) (lf 1022421578413490188) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 720660604922314772) (lf 12819325103) (lf 12819325103)) (lf 7315693613) (lf 3187075)) (node (node (lf 15503532199) (lf 1022439171941974048) (lf 15503532199) (lf 15503532199)) (node (lf 5167996995) (lf 882795696984981540) (lf 5167996995) (lf 5167996995)) (lf 16712130775) (lf 113258758094926)))) (node (node (node (node (lf 286727) (lf 1106044) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 936839988602601510) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644899552838074382) (lf 1044938477710147644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141303956054201)) (node (node (lf 11476770955) (lf 963865985285799982) (lf 11476770955) (lf 11476770955)) (node (lf 11879694480) (lf 639588114242846732) (lf 11879694480) (lf 11879694480)) (node (lf 16711884953) (lf 1153025968949411872) (lf 16711884953) (lf 16711884953)) (lf 3293455)) (node (node (lf 118208171532435) (lf 125358687682646) (lf 118208171532435) (lf 118208171532435)) (node (lf 136901614280873) (lf 882787999866716174) (lf 136901614280873) (lf 136901614280873)) (node (lf 66527500754985) (lf 7010609525898806263864) (lf 66527500754985) (lf 66527500754985)) (lf 3457359)) (node (node (lf 105014032031887) (lf 124804904730644) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825606689) (lf 936845484885409812) (lf 3825606689) (lf 3825606689)) (lf 17114718383) (lf 10603446277))) (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 140749300326448) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418185) (lf 1153009475872096282) (lf 62127843418185) (lf 62127843418185)) (lf 1711436586065690684)) (node (node (lf 81605370723245044590043142) (lf 963869284625989684) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1482805) (lf 792716007184924684) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 1153018272636338212) (lf 69825364418591) (lf 69825364418591)) (lf 3178789)) (node (node (lf 14564139161) (lf 139653278580836) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 1153012773601722382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 892971) (lf 8560172059089269456956) (lf 892971) (lf 892971)) (lf 3539291)) (node (node (lf 1335331) (lf 124805308399648) (lf 1335331) (lf 1335331)) (node (lf 11953940561512800755716) (lf 140751447654420) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 811091) (lf 139646903238700))) (node (node (node (lf 581639) (lf 9150611968144450551838) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 1022421581634715708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1153040262198132762) (lf 14430134419) (lf 14430134419)) (lf 9445881521099734106302)) (node (node (lf 2214731789) (lf 102262903619642) (lf 2214731789) (lf 2214731789)) (node (lf 103366241173668) (lf 1153018271025725452) (lf 103366241173668) (lf 103366241173668)) (node (lf 1892579) (lf 1153018272770555942) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 1269901) (lf 138001326563388) (lf 1269901) (lf 1269901)) (node (lf 12685107381) (lf 1153040261392826382) (lf 12685107381) (lf 12685107381)) (node (lf 1859755) (lf 1153049061244076102) (lf 1859755) (lf 1859755)) (lf 3408241)) (node (node (lf 810740302977712260) (lf 1044959918455324698) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4899528773) (lf 828750302433181728) (lf 4899528773) (lf 4899528773)) (lf 8121131061) (lf 98964972896308))) (node (node (node (lf 1187975) (lf 737324) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1022425980218163268) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 7969786161343779700768) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 16643981388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855785096216887446) (lf 792711602964168718) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 108203214782563847118798886) (lf 7969840213335401267248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522881)) (node (node (lf 52231030431771) (lf 1022439170599796748) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551866543) (lf 1044919782924828692) (lf 140200551866543) (lf 140200551866543)) (lf 1941732) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 140754333990944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 891803995751366694) (lf 13893198019) (lf 13893198019)) (lf 2089207) (lf 14362386518)))) (node (node (node (node (lf 548875) (lf 17046757502) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 140754334040102) (lf 15637815465) (lf 15637815465)) (node (lf 122609439695047) (lf 140750240268350) (lf 122609439695047) (lf 122609439695047)) (lf 1153058410315055288)) (node (node (lf 11476885643) (lf 11677958190) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 1152999579327774732) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002650) (lf 1153029267484344352) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227925)) (node (node (lf 1253401) (lf 14362312790) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 140747555848206) (lf 34638710399027) (lf 34638710399027)) (node (lf 66528037642281) (lf 7674701319752812838968) (lf 66528037642281) (lf 66528037642281)) (lf 3244369)) (node (node (lf 122608365592727) (lf 124806381305876) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441184869865881632) (lf 140749299908628) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 13577312605488510992464) (lf 86870344990750))) (node (node (node (lf 1597603) (lf 86867459014686) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 1022420481854636088) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712334) (lf 7674638252865355120666) (lf 1712334) (lf 1712334)) (lf 69826975096895)) (node (node (lf 113811198697611) (lf 126455917625396) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661720085) (lf 6051252709085342334988) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202699579551) (lf 8560136017098110894116) (lf 140202699579551) (lf 140202699579551)) (lf 3309861)) (node (node (lf 10404224882845061103626) (lf 139653412798566) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227823600260169882) (lf 8191147080333092323342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614443) (lf 1153040264479834172) (lf 614443) (lf 614443)) (lf 3424613)) (node (node (lf 12013838499) (lf 124807858536518) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 720660612841209882) (lf 56630687948871) (lf 56630687948871)) (lf 2023651) (lf 95666438111278))) (node (node (node (lf 1630343) (lf 963865983540641836) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 936852083230507068) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777861) (lf 7231862355198526914592) (lf 1777861) (lf 1777861)) (lf 17249059064)) (node (node (lf 5436088337) (lf 136351925076026) (lf 5436088337) (lf 5436088337)) (node (lf 12819308711) (lf 7674692288364302270476) (lf 12819308711) (lf 12819308711)) (node (lf 57731139018789) (lf 7305766428382346068006) (lf 57731139018789) (lf 57731139018789)) (lf 3178809)) (node (node (lf 1548449) (lf 1022401787203895308) (lf 1548449) (lf 1548449)) (node (lf 4228341791) (lf 90170020102164) (lf 4228341791) (lf 4228341791)) (node (lf 9224444023323630321834) (lf 1153049062854688862) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627)) (node (node (lf 1026919682362613892) (lf 1022408385615937568) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436416069) (lf 891800697216483360) (lf 5436416069) (lf 5436416069)) (lf 8523817079) (lf 12483354682))) (node (node (node (lf 1253509) (lf 1015852) (lf 1253509) (lf 1253509)) (node (lf 3288719377) (lf 1044959921273897028) (lf 3288719377) (lf 3288719377)) (node (lf 135804116066455) (lf 6936804522011184791584) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 12013723795) (lf 126451354222668) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287171734) (lf 891790796242714638) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 128108608413863) (lf 7969849220534656024624) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)) (node (node (lf 88521357615247) (lf 124804637245454) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 855771894291628052) (lf 17114325151) (lf 17114325151)) (lf 7584211023) (lf 3539325)) (node (node (lf 3825541159) (lf 846766896543399972) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 882802294054748208) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2039929) (lf 117656670666838)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144039658604183652) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1130506872374657072) (lf 3154485291) (lf 3154485291)) (node (lf 8191291231262545068174) (lf 140751448227920) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1040507)) (node (node (lf 9887797105876965343236) (lf 102266661453876) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 738667307118788620) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 8560226086891635212320) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 3825475609) (lf 917594) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 7231844330904412749838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136355080093924) (lf 1153030368606601272) (lf 136355080093924) (lf 136355080093924)) (lf 3211609)) (node (node (lf 8191210140627843104910) (lf 124807723646996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624729795) (lf 140749836845076) (lf 13624729795) (lf 13624729795)) (lf 13577312604388730732592) (lf 117656670355500))) (node (node (node (lf 172037) (lf 10603937822) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 936849884207251512) (lf 1433647) (lf 1433647)) (node (lf 1712272) (lf 8560117997202043240474) (lf 1712272) (lf 1712272)) (lf 14093884496544365527102)) (node (node (lf 7600842263877932630150) (lf 139650057355316) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 7674566187574735667212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 139652943757470) (lf 1153029267752779812) (lf 139652943757470) (lf 139652943757470)) (lf 3227943)) (node (node (lf 12550627475) (lf 16644014200) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 1153022669206519822) (lf 8389107771) (lf 8389107771)) (node (lf 2056429) (lf 8560226103384309628990) (lf 2056429) (lf 2056429)) (lf 3211625)) (node (node (lf 55528357437477) (lf 1022408385213284378) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 846761402407813146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056403) (lf 98961147199495))) (node (node (node (lf 598023) (lf 98961147199532) (lf 598023) (lf 598023)) (node (lf 131403384938639) (lf 1044938474623098940) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 6789149504627947126816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105592)) (node (node (lf 11879456911) (lf 13825065036) (lf 11879456911) (lf 11879456911)) (node (lf 16577405095) (lf 1153029266142167052) (lf 16577405095) (lf 16577405095)) (node (lf 130307766132901) (lf 7969822198936891752496) (lf 130307766132901) (lf 130307766132901)) (lf 3440955)) (node (node (lf 18144022454287) (lf 1022413881831981068) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 104463671476244) (lf 8523341855) (lf 8523341855)) (lf 7584194637) (lf 3424633)) (node (node (lf 10847144904496058220550) (lf 1022420480244023328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 1044923084547358752) (lf 7047094345) (lf 7047094345)) (lf 8523800663) (lf 102263507877946))) (node (node (node (lf 1384601) (lf 139646433460268) (lf 1384601) (lf 1384601)) (node (lf 7583703085) (lf 1044959921408114758) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 8560118000500578123808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 945853788618670227) (lf 125358150811726) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825639449) (lf 140747017977870) (lf 3825639449) (lf 3825639449)) (node (lf 9076870068535266394278) (lf 1153029268558086192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439)) (node (node (lf 105014166282391) (lf 846754801915494414) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358193) (lf 882795691481792532) (lf 4228358193) (lf 4228358193)) (lf 7449927727) (lf 3441023)) (node (node (lf 7046766629) (lf 1022431475628900388) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139599) (lf 1044931880640380976) (lf 44535523139599) (lf 44535523139599)) (lf 13872496543863466033208) (lf 15301927012))))) (node (node (node (node (node (lf 548869) (lf 16644087928) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 846767996055027750) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 140749837615160) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905775325369)) (node (node (lf 1812062219) (lf 95665028431918) (lf 1812062219) (lf 1812062219)) (node (lf 97318457376912) (lf 140754334498910) (lf 97318457376912) (lf 97318457376912)) (node (lf 1549304248486395928) (lf 1153024869437767712) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3211535)) (node (node (lf 1243022086067363844) (lf 139651802185806) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16711622837) (lf 828744804338171918) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755045) (lf 1153040263674527792) (lf 66527500755045) (lf 66527500755045)) (lf 3457357)) (node (node (lf 87421577519247) (lf 1044959917650018318) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107697) (lf 846773490995822612) (lf 4094107697) (lf 4094107697)) (lf 16040911055) (lf 927828393717252126))) (node (node (node (lf 1138823) (lf 1144050653250650119) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 1022431476434206768) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 7674566195271317061658) (lf 1712209) (lf 1712209)) (lf 1711436586065756268)) (node (node (lf 81604190059559036492267526) (lf 113261777895476) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466515) (lf 140746883760140) (lf 1466515) (lf 1466515)) (node (lf 52232909873183) (lf 6936768495413189017636) (lf 52232909873183) (lf 52232909873183)) (lf 3211553)) (node (node (lf 14563877015) (lf 126459138850916) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 1153011674090078222) (lf 105016045559963) (lf 105016045559963)) (node (lf 909421) (lf 8560145037491505184828) (lf 909421) (lf 909421)) (lf 3391835)) (node (node (lf 10805829785) (lf 127558583386132) (lf 10805829785) (lf 10805829785)) (node (lf 55530505183301) (lf 140750239547412) (lf 55530505183301) (lf 55530505183301)) (lf 974947) (lf 8926396460))) (node (node (node (lf 1613957) (lf 10604216350) (lf 1613957) (lf 1613957)) (node (lf 34637770743823) (lf 140752723574840) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728707) (lf 1153025968546758682) (lf 1728707) (lf 1728707)) (lf 141304358887615)) (node (node (lf 2214731791) (lf 113262180548666) (lf 2214731791) (lf 2214731791)) (node (lf 846777897163571364) (lf 7674593209172499939340) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 811075) (lf 6936768496512700645414) (lf 811075) (lf 811075)) (lf 3457325)) (node (node (lf 12684894363) (lf 9372063007504822370404) (lf 12684894363) (lf 12684894363)) (node (lf 8389107765) (lf 1153029266276384782) (lf 8389107765) (lf 8389107765)) (node (lf 1958091) (lf 1153049061109858372) (lf 1958091) (lf 1958091)) (lf 3506539)) (node (node (lf 88255274414894044227608580) (lf 1022425977399590938) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035941177349128326) (lf 140747824349210) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1126035161941164210) (lf 1026919680013271092))) (node (node (node (lf 598041) (lf 13825065004) (lf 598041) (lf 598041)) (node (lf 8781505959783715651726) (lf 1022424880303865918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881943) (lf 7010555469509138186272) (lf 122610110881943) (lf 122610110881943)) (lf 3416479)) (node (node (lf 11879587985) (lf 15301640268) (lf 11879587985) (lf 11879587985)) (node (lf 12819161239) (lf 82472901705742) (lf 12819161239) (lf 12819161239)) (node (lf 1892455) (lf 7231970450385677025328) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 52231030448159) (lf 1022424876948422668) (lf 52231030448159) (lf 52231030448159)) (node (lf 12819325087) (lf 792718200033984532) (lf 12819325087) (lf 12819325087)) (lf 8389501005) (lf 3219847)) (node (node (lf 11745419427) (lf 1044959918857977888) (lf 11745419427) (lf 11745419427)) (node (lf 6107537483) (lf 936838892513525796) (lf 6107537483) (lf 6107537483)) (lf 2040055) (lf 13825515598)))) (node (node (node (node (lf 548871) (lf 17046683653) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 1022431475763118118) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 140750106050620) (lf 122609573945543) (lf 122609573945543)) (lf 136904835801273)) (node (node (lf 13624254603) (lf 11677679662) (lf 13624254603) (lf 13624254603)) (node (lf 97318457376912) (lf 5903597691702104670220) (lf 97318457376912) (lf 97318457376912)) (node (lf 136354006220952) (lf 7305793446681575456800) (lf 136354006220952) (lf 136354006220952)) (lf 3326223)) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (node (lf 136901614280857) (lf 936831195395260430) (lf 136901614280857) (lf 136901614280857)) (node (lf 66528037642341) (lf 7674692312553558081592) (lf 66528037642341) (lf 66528037642341)) (lf 3490127)) (node (node (lf 122606218076303) (lf 124805307432980) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969646010416) (lf 972874282441244692) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 16040714415) (lf 10604290078))) (node (node (node (lf 1597579) (lf 98966650126366) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 140752723509296) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 1153012774407028762) (lf 62127843418129) (lf 62127843418129)) (lf 14020088513050675347516)) (node (node (lf 113811198713999) (lf 12080332852) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538930286629) (lf 828744804203954188) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825364353055) (lf 7674674287159932289060) (lf 69825364353055) (lf 69825364353055)) (lf 3195173)) (node (node (lf 1269787) (lf 15435956326) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 6936768483318561112078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909387) (lf 1153029269363392572) (lf 909387) (lf 909387)) (lf 3318163)) (node (node (lf 2617548835) (lf 124806382141488) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 140751984590868) (lf 15369543875) (lf 15369543875)) (lf 811059) (lf 11678031918))) (node (node (node (lf 1171591) (lf 9150620975343705309214) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 882808887701962812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777875) (lf 1153049058291286042) (lf 1777875) (lf 1777875)) (lf 9445881521099733975230)) (node (node (lf 3288473613) (lf 125356808634426) (lf 3288473613) (lf 3288473613)) (node (lf 103366442524836) (lf 7674674273965792755724) (lf 103366442524836) (lf 103366442524836)) (node (lf 1859779) (lf 8560118003799113007142) (lf 1859779) (lf 1859779)) (lf 3375413)) (node (node (lf 1548443) (lf 1022395190134030348) (lf 1548443) (lf 1548443)) (node (lf 12685099188) (lf 1153043559927758862) (lf 12685099188) (lf 12685099188)) (node (lf 2056395) (lf 1153040265822011472) (lf 2056395) (lf 2056395)) (lf 3457393)) (node (node (lf 1026913085091496068) (lf 140752723329050) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416071) (lf 846764700942696480) (lf 5436416071) (lf 5436416071)) (lf 8389566565) (lf 1116991671687872519))) (node (node (node (lf 1253511) (lf 15301640236) (lf 1253511) (lf 1253511)) (node (lf 3288719405) (lf 1022431477776384068) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631447) (lf 8191147090228696973344) (lf 122609976631447) (lf 122609976631447)) (lf 3178761)) (node (node (lf 1204243) (lf 1015884) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270054) (lf 828740400520003598) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 108203214782563297027211302) (lf 8191201142220318539824) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567)) (node (node (lf 52231030431759) (lf 1044959917515800588) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551866527) (lf 140747823333396) (lf 140200551866527) (lf 140200551866527)) (lf 1957999) (lf 3441021)) (node (node (lf 1384489) (lf 1022408385884373028) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 828759098526203952) (lf 13893197963) (lf 13893197963)) (lf 16577781975) (lf 14362402902)))) (node (node (node (node (lf 286739) (lf 1035953267547095140) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1022418282294476848) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 140750642921540) (lf 122609439694991) (lf 122609439694991)) (lf 1121531562716496056)) (node (node (lf 13624369291) (lf 139649654702126) (lf 13624369291) (lf 13624369291)) (node (lf 3959840803) (lf 82472767488012) (lf 3959840803) (lf 3959840803)) (node (lf 12765696389844702937114) (lf 8560181050895361425440) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277077)) (node (node (lf 2214797333) (lf 139652339056726) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 5903651735997144842254) (lf 34638710399003) (lf 34638710399003)) (node (lf 108807456308923179341512744) (lf 8560145035292481929272) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260753)) (node (node (lf 7010483411371519295630) (lf 124806918242324) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1597507) (lf 936849882931986452) (lf 1597507) (lf 1597507)) (lf 13577312605488510992432) (lf 86870345089054))) (node (node (node (lf 7158066364012550996100) (lf 10603823134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1022421581366280248) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027440272) (lf 7969786158045244817434) (lf 14027440272) (lf 14027440272)) (lf 14093884496544902529118)) (node (node (lf 113811198828687) (lf 12080513076) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987297813) (lf 6493974566855176880140) (lf 64324987297813) (lf 64324987297813)) (node (lf 140202699514015) (lf 1153024869706203172) (lf 140202699514015) (lf 140202699514015)) (lf 3326245)) (node (node (lf 10404368998033136959498) (lf 16643981424) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548349) (lf 1153018271159943182) (lf 1548349) (lf 1548349)) (node (lf 109412288176133264657432618) (lf 1153043563014766652) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381)) (node (node (lf 12013854883) (lf 17181728918) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 738675011350724634) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023635) (lf 1144009971790233646))) (node (node (node (lf 139271) (lf 11677319212) (lf 139271) (lf 139271)) (node (lf 105015240155279) (lf 1022431477239513148) (lf 105015240155279) (lf 105015240155279)) (node (lf 14497235140) (lf 7674584212968361459744) (lf 14497235140) (lf 14497235140)) (lf 17249059064)) (node (node (lf 5436219409) (lf 12483264570) (lf 5436219409) (lf 5436219409)) (node (lf 12819308695) (lf 8560136003903971360780) (lf 12819308695) (lf 12819308695)) (node (lf 107598678076773038304280644) (lf 7674701309857208188966) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309881)) (node (node (lf 1548429) (lf 1022405085738827788) (lf 1548429) (lf 1548429)) (node (lf 8523341883) (lf 96767089967124) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 3252619)) (node (node (lf 1368103) (lf 1022413883174158368) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 936836693490270240) (lf 5973286981) (lf 5973286981)) (lf 8121147495) (lf 1026922978548154426))) (node (node (node (lf 1384581) (lf 17046683692) (lf 1384581) (lf 1384581)) (node (lf 7583703087) (lf 140752723673156) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571270) (lf 7010591498306157215776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 14161207443) (lf 117661569302606) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 936826793187508238) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 131407143297191) (lf 8191210149419573297200) (lf 131407143297191) (lf 131407143297191)) (lf 3260741)) (node (node (lf 105014166282395) (lf 1022407284896333838) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551768223) (lf 882793492458504212) (lf 140200551768223) (lf 140200551768223)) (lf 7584210991) (lf 3359103)) (node (node (lf 7046766631) (lf 1022420480512458788) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 936845489583292464) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 66527500640313) (lf 1089626)))) (node (node (node (node (lf 1138821) (lf 8926494832) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 855780692867924016) (lf 3959791659) (lf 3959791659)) (node (lf 8781587041621250719886) (lf 140751985098840) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1007707)) (node (node (lf 9887797121270329483268) (lf 8412553066105004310580) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170915) (lf 792710503452540940) (lf 12148170915) (lf 12148170915)) (node (lf 52232909938767) (lf 1153035864554209312) (lf 52232909938767) (lf 52232909938767)) (lf 3244315)) (node (node (lf 5972959257) (lf 16643981402) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 7674566188674247294990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 128108541542568) (lf 1153035866164822072) (lf 128108541542568) (lf 128108541542568)) (lf 3227993)) (node (node (lf 8191210140627843072142) (lf 124807857881108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161600707) (lf 882808885621522452) (lf 14161600707) (lf 14161600707)) (lf 974965) (lf 1089580))) (node (node (node (lf 303109) (lf 125354929586206) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 1022431476971077688) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 1153022670011826202) (lf 1728595) (lf 1728595)) (lf 115457101795695841518534718)) (node (node (lf 7600842271574581174406) (lf 1026919679409291316) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447603) (lf 8560009903114404757516) (lf 103916265447603) (lf 103916265447603)) (node (lf 139652943691934) (lf 1153035864822644772) (lf 139652943691934) (lf 139652943691934)) (lf 3309863)) (node (node (lf 12550627467) (lf 139654620758136) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 8560136005003482988558) (lf 33539064504365) (lf 33539064504365)) (node (lf 1941707) (lf 1153035866567475262) (lf 1941707) (lf 1941707)) (lf 3342697)) (node (node (lf 55528894341157) (lf 1022413882771505178) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 855768601662570522) (lf 118211393151171) (lf 118211393151171)) (lf 2056371) (lf 963869285229969460))) (node (node (node (lf 204805) (lf 12080021548) (lf 204805) (lf 204805)) (node (lf 131404458745999) (lf 1044959920737026108) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110882003) (lf 7674593220167616217120) (lf 122610110882003) (lf 122610110882003)) (lf 3195139)) (node (node (lf 14026940559) (lf 14362001484) (lf 14026940559) (lf 14026940559)) (node (lf 16577405079) (lf 1153035863212032012) (lf 16577405079) (lf 16577405079)) (node (lf 128108474179749) (lf 8191183127821809025072) (lf 128108474179749) (lf 128108474179749)) (lf 3473723)) (node (node (lf 34636831121435) (lf 1022418279878557708) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576082975) (lf 107762206408724) (lf 34638576082975) (lf 34638576082975)) (lf 7584194605) (lf 3449251)) (node (node (lf 10847144907794660253702) (lf 1022421579755667488) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047159881) (lf 140748227002400) (lf 7047159881) (lf 7047159881)) (lf 7986798679) (lf 1089612))) (node (node (node (lf 756688309946728580) (lf 810743595539005486) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 62125695672337) (lf 1022439175163199568) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 1153022670414479392) (lf 1777753) (lf 1777753)) (lf 3260685)) (node (node (lf 10182836929063844724740) (lf 126457662455886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639541) (lf 693636815516811278) (lf 8120639541) (lf 8120639541)) (node (lf 9076843046387410583718) (lf 1153030368069730352) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211591)) (node (node (lf 122606352326807) (lf 1022424877082640398) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228358177) (lf 936838887815544852) (lf 4228358177) (lf 4228358177)) (lf 8523735119) (lf 3473791)) (node (node (lf 3825606697) (lf 1044959919126413348) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 140749300744240) (lf 52232238784583) (lf 52232238784583)) (lf 141303956300009) (lf 15436128358))))) (node (node (node (node (node (lf 90119) (lf 16644104312) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 1022424878693253158) (lf 12416524455) (lf 12416524455)) (node (lf 100949364581849158054887438) (lf 855787293360242748) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 141303956185305)) (node (node (lf 9597722763) (lf 113261375242286) (lf 9597722763) (lf 9597722763)) (node (lf 11879694504) (lf 140753059471464) (lf 11879694504) (lf 11879694504)) (node (lf 16711885015) (lf 7674701306558673305632) (lf 16711885015) (lf 16711885015)) (lf 3244303)) (node (node (lf 14429659287) (lf 1035941171509903438) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 846759202847686670) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642343) (lf 1153043562209460272) (lf 66528037642343) (lf 66528037642343)) (lf 3408207)) (node (node (lf 105014032031895) (lf 140752723230734) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094107681) (lf 855780690384781332) (lf 4094107681) (lf 4094107681)) (lf 16040911023) (lf 963857190736281630))) (node (node (node (lf 1204359) (lf 139646903238780) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 936845487771353136) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434573) (lf 7969714100451206758426) (lf 62127843434573) (lf 62127843434573)) (lf 14020088513050675347516)) (node (node (lf 81605370651179753903570950) (lf 927840487606960180) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824099) (lf 720658413146865676) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451359) (lf 7674638258362913259556) (lf 69825364451359) (lf 69825364451359)) (lf 3244321)) (node (node (lf 12416458905) (lf 15301738596) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 7305658328797149446158) (lf 103916399648923) (lf 103916399648923)) (node (lf 893027) (lf 1153025970828460092) (lf 893027) (lf 893027)) (lf 3473755)) (node (node (lf 10805829777) (lf 17181728788) (lf 10805829777) (lf 10805829777)) (node (lf 11953832472922519257092) (lf 140750642249748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 974931) (lf 136348368306220))) (node (node (node (lf 122887) (lf 139648580960286) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 140754334187576) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 1153029267081691162) (lf 1728659) (lf 1728659)) (lf 141304358756543)) (node (node (lf 3288473615) (lf 117660227125306) (lf 3288473615) (lf 3288473615)) (node (lf 103366442524850) (lf 6936768482219049484300) (lf 103366442524850) (lf 103366442524850)) (node (lf 811043) (lf 7969786164642314584102) (lf 811043) (lf 811043)) (lf 3408175)) (node (node (lf 1319067) (lf 1144040757645934694) (lf 1319067) (lf 1319067)) (node (lf 8389107757) (lf 1153030365788028942) (lf 8389107757) (lf 8389107757)) (node (lf 1958059) (lf 1153035867104346182) (lf 1958059) (lf 1958059)) (lf 3285391)) (node (node (lf 125906229436579) (lf 1022431474957811738) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 747685509140365344) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389599349) (lf 1026919677798285319))) (node (node (node (lf 598057) (lf 14362001452) (lf 598057) (lf 598057)) (node (lf 8781505959783715618958) (lf 936853182742134846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415303) (lf 7231916398394055458848) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 14027071633) (lf 15435874380) (lf 14027071633) (lf 14027071633)) (node (lf 16577454231) (lf 693632409685622798) (lf 16577454231) (lf 16577454231)) (node (lf 57731273252903) (lf 7305757426680649449520) (lf 57731273252903) (lf 57731273252903)) (lf 3408193)) (node (node (lf 34636696870927) (lf 1022425976460066828) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 855768595756695572) (lf 17114325179) (lf 17114325179)) (lf 8389500973) (lf 3375485)) (node (node (lf 15503515811) (lf 1130531060557086752) (lf 15503515811) (lf 15503515811)) (node (lf 6107553867) (lf 1044925283570614308) (lf 6107553867) (lf 6107553867)) (lf 17114783975) (lf 13825531982)))) (node (node (node (node (lf 155659) (lf 17046741118) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 1044959919260631078) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 936853186164686910) (lf 114912858267791) (lf 114912858267791)) (lf 1153058410315186392)) (node (node (lf 10403045515) (lf 11677859886) (lf 10403045515) (lf 10403045515)) (node (lf 11879645328) (lf 6493893502061884063756) (lf 11879645328) (lf 11879645328)) (node (lf 52232909840411) (lf 7674728328156437577760) (lf 52232909840411) (lf 52232909840411)) (lf 3178773)) (node (node (lf 14429708439) (lf 14362214486) (lf 14429708439) (lf 14429708439)) (node (lf 1116994424494424216) (lf 999881590178562062) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62129454227529) (lf 8560136028093227171896) (lf 62129454227529) (lf 62129454227529)) (lf 3178833)) (node (node (lf 105014031999119) (lf 124805575901204) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010400) (lf 999895880608120852) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 62129722499121) (lf 10603446279))) (node (node (node (lf 1335443) (lf 8412526032412612132894) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 140754334122032) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396576851988690042896) (lf 6789194537325686030362) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089087)) (node (node (lf 96217938911371) (lf 98964368736308) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538930286613) (lf 1044917586318131212) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202699579599) (lf 8560118002699601379364) (lf 140202699579599) (lf 140202699579599)) (lf 3227941)) (node (node (lf 50031738740763) (lf 136354877866086) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 7010555459613533536270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 909355) (lf 1153030368875036732) (lf 909355) (lf 909355)) (lf 3514795)) (node (node (lf 11208532131) (lf 103364160151612) (lf 11208532131) (lf 11208532131)) (node (lf 125357547602052) (lf 140752387293204) (lf 125357547602052) (lf 125357547602052)) (lf 679987) (lf 95666438012974))) (node (node (node (lf 1237127) (lf 1144001175227334686) (lf 1237127) (lf 1237127)) (node (lf 97318524510351) (lf 1022424880169648188) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352197) (lf 6789140497428692369440) (lf 14564352197) (lf 14564352197)) (lf 9408965512754617893054)) (node (node (lf 5435957261) (lf 126456320278586) (lf 5435957261) (lf 5435957261)) (node (lf 12819308723) (lf 8560117989505461846028) (lf 12819308723) (lf 12819308723)) (node (lf 1859747) (lf 1153022670817132582) (lf 1859747) (lf 1859747)) (lf 3424565)) (node (node (lf 12684894349) (lf 124803965157388) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 1153049057485979662) (lf 1564735) (lf 1564735)) (node (lf 2056363) (lf 1153043564356943952) (lf 2056363) (lf 2056363)) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 140754333941786) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 855771900197453856) (lf 5973286983) (lf 5973286983)) (lf 8389566517) (lf 98964972994612))) (node (node (node (lf 1384583) (lf 917548) (lf 1384583) (lf 1384583)) (node (lf 62125695688749) (lf 1022435875822960708) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 8560081971703559094304) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 1812111379) (lf 17046683724) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287270038) (lf 855761998686879758) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135805324288199) (lf 8560136023695180660784) (lf 135805324288199) (lf 135805324288199)) (lf 3178821)) (node (node (lf 86441664369572614550798350) (lf 140752723214348) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 792721498568917012) (lf 12819226783) (lf 12819226783)) (lf 7584211047) (lf 3473789)) (node (node (lf 2751782949) (lf 1022413883442593828) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 846773497035718704) (lf 42336231399437) (lf 42336231399437)) (lf 2023655) (lf 1026938371710943318)))) (node (node (node (node (lf 548883) (lf 125353251962980) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 846773493613166640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439662223) (lf 999907978994499654) (lf 122609439662223) (lf 122609439662223)) (lf 1153058409375531192)) (node (node (lf 7453250302387237781643) (lf 95665834033198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 693631310173995020) (lf 3959840787) (lf 3959840787)) (node (lf 12765696388194831515674) (lf 1153030366995988512) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293461)) (node (node (lf 3825410069) (lf 15301640282) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487963) (lf 1153006176531857422) (lf 33539064487963) (lf 33539064487963)) (node (lf 108807751456828358694338600) (lf 1153025970560024632) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424599)) (node (node (lf 8191075032088930599054) (lf 103360737280020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4765294659) (lf 972878680487821332) (lf 4765294659) (lf 4765294659)) (lf 13577312605488510795824) (lf 95666437472300))) (node (node (node (lf 1089541) (lf 113260301500446) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1022424879901212728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027440272) (lf 1153018271965249562) (lf 14027440272) (lf 14027440272)) (lf 14093884496544902529086)) (node (node (lf 6420178585566483398790) (lf 136351522422836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 6789122472035066576908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139652943757518) (lf 7674701308757696561188) (lf 139652943757518) (lf 139652943757518)) (lf 3162407)) (node (node (lf 10671579275) (lf 1015920) (lf 10671579275) (lf 10671579275)) (node (lf 4094124085) (lf 7674674275065304383502) (lf 4094124085) (lf 4094124085)) (node (lf 1958125) (lf 1153049060572987452) (lf 1958125) (lf 1958125)) (lf 3408231)) (node (node (lf 8338730055520019054755) (lf 17181925526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 792718206879268890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023603) (lf 837768495663366196))) (node (node (node (lf 204807) (lf 95665833492524) (lf 204807) (lf 204807)) (node (lf 131404458762415) (lf 972880880249536572) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 8560027928508030550048) (lf 1761367) (lf 1761367)) (lf 2105598)) (node (node (lf 9731956877) (lf 139650460008506) (lf 9731956877) (lf 9731956877)) (node (lf 16577454265) (lf 1153024868095590412) (lf 16577454265) (lf 16577454265)) (node (lf 107598678076773038304280612) (lf 6936804530807277813808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 103364831690892) (lf 1022407284762116108) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228243487) (lf 101165136543764) (lf 4228243487) (lf 4228243487)) (lf 7584194661) (lf 3375481)) (node (node (lf 10846892702916925472774) (lf 1022418281220735008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 972865490509299744) (lf 7047028805) (lf 7047028805)) (lf 8121147479) (lf 102263507779642))) (node (node (node (lf 1253521) (lf 8322416684) (lf 1253521) (lf 1253521)) (node (lf 62125695672361) (lf 140754334285892) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 7674674284960909033504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 12013756563) (lf 13825163342) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 972855590743343118) (lf 1515577) (lf 1515577)) (node (lf 135805189808295) (lf 1153025970023153712) (lf 135805189808295) (lf 135805189808295)) (lf 3293509)) (node (node (lf 122606352326811) (lf 1022408384407977998) (lf 122606352326811) (lf 122606352326811)) (node (lf 1144019321196232862) (lf 936836688792256532) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8523735143) (lf 3383707)) (node (node (lf 3288670245) (lf 1022424878559035428) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 972874286602321968) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13872496543863466164312) (lf 1106010)))) (node (node (node (node (lf 1204357) (lf 139646903238768) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 1022424879364341808) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297806) (lf 1044957169407819870) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1007675)) (node (node (lf 79174300680324) (lf 12080218164) (lf 79174300680324) (lf 79174300680324)) (node (lf 12148170899) (lf 882782497342128140) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 1153040262600785952) (lf 69825364451415) (lf 69825364451415)) (lf 3277083)) (node (node (lf 5973155865) (lf 1015898) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 8560009904213916385294) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117020816129425576) (lf 1153043562746331192) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277145)) (node (node (lf 8191210140077751713934) (lf 114355853721620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8338874188302428700867) (lf 936852081955274772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 958563) (lf 1105964))) (node (node (node (lf 565253) (lf 126454441230366) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 1130517868027969592) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 7674692296060883664922) (lf 6107619411) (lf 6107619411)) (lf 141304358953183)) (node (node (lf 7600842271574514024582) (lf 1035926878664048692) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973740197) (lf 1153009474932572172) (lf 101716973740197) (lf 101716973740197)) (node (lf 1144036915261587614) (lf 1153040262869221412) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326247)) (node (node (lf 102815008776339) (lf 17046683772) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 1153024868229808142) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941675) (lf 1153043563148984382) (lf 1941675) (lf 1941675)) (lf 3359083)) (node (node (lf 88253503491431971867082756) (lf 1022418280818081818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 936833394955386906) (lf 127007486173379) (lf 127007486173379)) (lf 1859795) (lf 12080685108))) (node (node (node (lf 204817) (lf 12482723884) (lf 204817) (lf 204817)) (node (lf 7010555477762724118670) (lf 140750105632828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 1153012774809681952) (lf 119311441748119) (lf 119311441748119)) (lf 3227907)) (node (node (lf 10805715085) (lf 737356) (lf 10805715085) (lf 10805715085)) (node (lf 12819259559) (lf 1153040261258608652) (lf 12819259559) (lf 12819259559)) (node (lf 1062977070778040516) (lf 8560118009296671146032) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506491)) (node (node (lf 52229017165851) (lf 846753702403866636) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216705583) (lf 118757322850324) (lf 69823216705583) (lf 69823216705583)) (lf 8389501029) (lf 3473785)) (node (node (lf 10847144907794593103878) (lf 1022424878290599968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 828752501456437284) (lf 1663051) (lf 1663051)) (lf 17114800375) (lf 8926494796))) (node (node (node (lf 1138699) (lf 98967723868206) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 1044959922079203408) (lf 7583703081) (lf 7583703081)) (node (lf 1549287205854838808) (lf 7010609512704666730528) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3293453)) (node (node (lf 1243006692703223812) (lf 13825343566) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8120639529) (lf 720658413281083406) (lf 8120639529) (lf 8120639529)) (node (lf 9076870067985174806694) (lf 8191291214212866113584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260743)) (node (node (lf 105014166282383) (lf 1022425976594284558) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 1044925280483049492) (lf 4228325425) (lf 4228325425)) (lf 8523735087) (lf 3506559)) (node (node (lf 7046832169) (lf 140752723410980) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 882806692101259320) (lf 44535523106831) (lf 44535523106831)) (lf 141303956299993) (lf 15436144742))))) (node (node (node (node (node (lf 155655) (lf 1089660) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 1022425978204897318) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 936852086653059132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303956185273)) (node (node (lf 10403029131) (lf 117659421818926) (lf 10403029131) (lf 10403029131)) (node (lf 97318457376912) (lf 140754334580840) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564384921) (lf 8560145022098342395936) (lf 14564384921) (lf 14564384921)) (lf 3260687)) (node (node (lf 10671546515) (lf 14362034262) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 855766402102444046) (lf 16711622809) (lf 16711622809)) (node (lf 62129454243881) (lf 1153049059767681072) (lf 62129454243881) (lf 62129454243881)) (lf 3440975)) (node (node (lf 122606218076311) (lf 140754333843470) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094042145) (lf 882802288551657492) (lf 4094042145) (lf 4094042145)) (lf 17114718415) (lf 86870479028254))) (node (node (node (lf 1204363) (lf 10603560990) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1044959919931719728) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 8560009910810986151962) (lf 62127843434513) (lf 62127843434513)) (lf 1711436586065756220)) (node (node (lf 81605370723237347941498886) (lf 117659824472116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 738672811656380428) (lf 12550824083) (lf 12550824083)) (node (lf 69825364418639) (lf 8560081973902582349860) (lf 69825364418639) (lf 69825364418639)) (lf 3277089)) (node (node (lf 14563942553) (lf 136354743648356) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 7674593210272011567118) (lf 105015911276699) (lf 105015911276699)) (node (lf 893003) (lf 7674728343549600366652) (lf 893003) (lf 893003)) (lf 3490139)) (node (node (lf 88521290481808) (lf 17181925396) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 972891874627551252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 974899) (lf 8926494764))) (node (node (node (lf 319495) (lf 8486529181489698734110) (lf 319495) (lf 319495)) (node (lf 91276186993368266130636814) (lf 855787289937690684) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134467) (lf 1153035864151556122) (lf 14430134467) (lf 14430134467)) (lf 9445881521099734106334)) (node (node (lf 5435957263) (lf 12482986042) (lf 5435957263) (lf 5435957263)) (node (lf 101167217918116) (lf 7674638245168773726220) (lf 101167217918116) (lf 101167217918116)) (node (lf 1876195) (lf 8560081975002093977638) (lf 1876195) (lf 1876195)) (lf 3457327)) (node (node (lf 12684845197) (lf 9372063008604333998182) (lf 12684845197) (lf 12684845197)) (node (lf 68723570810925) (lf 1153035863346249742) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859787) (lf 1153043563685855302) (lf 1859787) (lf 1859787)) (lf 3375473)) (node (node (lf 125906229469349) (lf 1022439171539320858) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575865442438) (lf 792721505414152224) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121131109) (lf 1035926879268028468))) (node (node (node (lf 79791760605869320014184452) (lf 117655261069356) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959233624260750) (lf 140750239850558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 7674638256163890004000) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 14027202705) (lf 917580) (lf 14027202705) (lf 14027202705)) (node (lf 16577257623) (lf 720654007852498958) (lf 16577257623) (lf 16577257623)) (node (lf 108203214782563847118798918) (lf 7674692308155511570480) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473729)) (node (node (lf 52228882915343) (lf 1022431474018287628) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911243935) (lf 936833390257324052) (lf 105015911243935) (lf 105015911243935)) (lf 7315497005) (lf 3391869)) (node (node (lf 15503581351) (lf 140752723378208) (lf 15503581351) (lf 15503581351)) (node (lf 6107521035) (lf 828753600968065062) (lf 6107521035) (lf 6107521035)) (lf 17114783959) (lf 117656804606038)))) (node (node (node (node (lf 286731) (lf 17046683655) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 140752723427366) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945487) (lf 1044939577221775422) (lf 122609573945487) (lf 122609573945487)) (lf 1153058410315186360)) (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7674485122781442850828) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 8560172043696106668064) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195157)) (node (node (lf 7895918115861830975622) (lf 136353804124246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 1044917586452348942) (lf 1531963) (lf 1531963)) (node (lf 66527500738633) (lf 1153024871048380472) (lf 66527500738633) (lf 66527500738633)) (lf 3211601)) (node (node (lf 122606218043535) (lf 124805710135316) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441185969645944864) (lf 1044931877552914452) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 62129454063665) (lf 10604306462))) (node (node (node (lf 1597587) (lf 102265185058846) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 846777891659677752) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540187664) (lf 6936768489915630878746) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 69826975227999)) (node (node (lf 113810124955787) (lf 125356405981236) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638464533) (lf 1153006176397639692) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976598687) (lf 7674692301558441803812) (lf 122609976598687) (lf 122609976598687)) (lf 3260709)) (node (node (lf 50031738707987) (lf 15436054630) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 7674638246268285353998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811051) (lf 1153035866433257532) (lf 811051) (lf 811051)) (lf 3391845)) (node (node (lf 11476967587) (lf 124807724318788) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 140753058463764) (lf 1630279) (lf 1630279)) (lf 111830139851395718072385586) (lf 1116988373152940039))) (node (node (node (lf 1368199) (lf 95662612267052) (lf 1368199) (lf 1368199)) (node (lf 105015240155303) (lf 891816086956720188) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728709) (lf 6936714450018637217824) (lf 1728709) (lf 1728709)) (lf 17249059064)) (node (node (lf 3288604689) (lf 12483166266) (lf 3288604689) (lf 3288604689)) (node (lf 12416606359) (lf 1153022669072302092) (lf 12416606359) (lf 12416606359)) (node (lf 1876069) (lf 1153024869840420902) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 1319053) (lf 124804637229068) (lf 1319053) (lf 1319053)) (node (lf 4228341807) (lf 87970996813844) (lf 4228341807) (lf 4228341807)) (node (lf 1663147) (lf 1153043564893814872) (lf 1663147) (lf 1663147)) (lf 3359091)) (node (node (lf 1026919682161262724) (lf 1022407286104293408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028807) (lf 882793497961725984) (lf 7047028807) (lf 7047028807)) (lf 7852564533) (lf 12483338298))) (node (node (node (lf 1187973) (lf 16643981356) (lf 1187973) (lf 1187973)) (node (lf 3288719401) (lf 1022439174357893188) (lf 3288719401) (lf 3288719401)) (node (lf 122609976533143) (lf 1153018272367902752) (lf 122609976533143) (lf 122609976533143)) (lf 3227913)) (node (node (lf 10403111059) (lf 125352647884876) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675349635222) (lf 882783596853755918) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135805324288167) (lf 1153024870511509552) (lf 135805324288167) (lf 135805324288167)) (lf 3195205)) (node (node (lf 88521357615255) (lf 140754333827084) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 828750296124751892) (lf 17114325167) (lf 17114325167)) (lf 8523751535) (lf 3506557)) (node (node (lf 3288670247) (lf 1022418281489170468) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 855780696290476080) (lf 44535388872717) (lf 44535388872717)) (lf 2023639) (lf 117656670568534)))) (node (node (node (node (lf 548899) (lf 125353252061284) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1022420481317765168) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 999913476552638544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1024123)) (node (node (lf 9887652990688889487364) (lf 1144009971320356910) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482931) (lf 720652908340871180) (lf 1482931) (lf 1482931)) (node (lf 104576584825607806998102042) (lf 7969930276531855818784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326229)) (node (node (lf 5972893717) (lf 15435874394) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 6493974567954688507918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904835916005) (lf 1153029269094957112) (lf 136904835916005) (lf 136904835916005)) (lf 3178841)) (node (node (lf 8191210140627843104918) (lf 124807186710548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 1044936275599491092) (lf 13356277955) (lf 13356277955)) (lf 13577312605488242360368) (lf 102263507337260))) (node (node (node (lf 106501) (lf 117658348077086) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 1022425979412856888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027440272) (lf 7674674281662374150170) (lf 14027440272) (lf 14027440272)) (lf 14093884496544902398014)) (node (node (lf 7600770206283894702214) (lf 12080611380) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337364) (lf 7231844329804901122060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609909481630) (lf 8191210142822503530532) (lf 122609909481630) (lf 122609909481630)) (lf 3211559)) (node (node (lf 12550660251) (lf 17046683760) (lf 12550660251) (lf 12550660251)) (node (lf 4094124077) (lf 8560117990604973473806) (lf 4094124077) (lf 4094124077)) (node (lf 1941731) (lf 7674737351848366751806) (lf 1941731) (lf 1941731)) (lf 3457383)) (node (node (lf 1351717) (lf 1022407285701640218) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 828747003898298394) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056419) (lf 98961147199493))) (node (node (node (lf 335879) (lf 837768490630152236) (lf 335879) (lf 335879)) (node (lf 105015105872015) (lf 1022439173821022268) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 1153011675298037792) (lf 52232775721031) (lf 52232775721031)) (lf 17249059064)) (node (node (lf 10805715087) (lf 1144016568390123578) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 7674701295563557027852) (lf 12416508055) (lf 12416508055)) (node (lf 130307766132933) (lf 7010591507102250238000) (lf 130307766132933) (lf 130307766132933)) (lf 3391803)) (node (node (lf 1302559) (lf 1022408384273760268) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 103364159832084) (lf 8523341871) (lf 8523341871)) (lf 8389533805) (lf 3408249)) (node (node (lf 88859811084653856798556166) (lf 846764697520144416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 999887088273571872) (lf 5973352521) (lf 5973352521)) (lf 8523800679) (lf 1116994971095728186))) (node (node (node (lf 1384593) (lf 139646433361964) (lf 1384593) (lf 1384593)) (node (lf 3288702993) (lf 1022431477910601798) (lf 3288702993) (lf 3288702993)) (node (lf 9076770979996205891734) (lf 7969822190140798730272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 14161240211) (lf 113258019897422) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 1044913185855012878) (lf 3825639465) (lf 3825639465)) (node (lf 9076870068535266394310) (lf 8560172052492199690288) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661)) (node (node (lf 88521357582479) (lf 1022413881966198798) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358201) (lf 140748226035732) (lf 4228358201) (lf 4228358201)) (lf 7449927759) (lf 3408255)) (node (node (lf 3825541157) (lf 936838889090973732) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 999895884366594096) (lf 1695823) (lf 1695823)) (lf 13872496543863466164280) (lf 15301910628)))) (node (node (node (node (lf 1335429) (lf 139647037456496) (lf 1335429) (lf 1335429)) (node (lf 3959775267) (lf 1022425978875985968) (lf 3959775267) (lf 3959775267)) (node (lf 8781650092566125265038) (lf 140752387752030) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2089211)) (node (node (lf 1171471) (lf 1026919677798481972) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 936825693675880460) (lf 1532083) (lf 1532083)) (node (lf 52232909938719) (lf 1153043561135718432) (lf 52232909938719) (lf 52232909938719)) (lf 3408159)) (node (node (lf 10805780631) (lf 17046683738) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 1153009475066789902) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136355080093864) (lf 1153049060304551992) (lf 136355080093864) (lf 136355080093864)) (lf 3342681)) (node (node (lf 1318945) (lf 124808529051668) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1044938474622779412) (lf 1613893) (lf 1613893)) (lf 958547) (lf 125353251864620))) (node (node (node (lf 1155205) (lf 10604118046) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 1022439173552586808) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 8560136011600552755226) (lf 6107586579) (lf 6107586579)) (lf 141304358953151)) (node (node (lf 1187857) (lf 1144013269855240244) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 7674584201973245181964) (lf 103915996995749) (lf 103915996995749)) (node (lf 827491) (lf 1153049058962374692) (lf 827491) (lf 827491)) (lf 3375405)) (node (node (lf 102815008776331) (lf 9371981942711529554020) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860077) (lf 7674701296663068655630) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958115) (lf 1153030369411907652) (lf 1958115) (lf 1958115)) (lf 3391851)) (node (node (lf 88255274378863047984037892) (lf 846761398985261082) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 999883789738688538) (lf 127008023109831) (lf 127008023109831)) (lf 1859763) (lf 12080021511))) (node (node (node (lf 598033) (lf 622636) (lf 598033) (lf 598033)) (node (lf 8781505959783715651750) (lf 140752723607612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 6789194540624220913696) (lf 122610110881991) (lf 122610110881991)) (lf 3260675)) (node (node (lf 11879456909) (lf 125351037190220) (lf 11879456909) (lf 11879456909)) (node (lf 12819259543) (lf 1153043559793541132) (lf 12819259543) (lf 12819259543)) (node (lf 1044961022799544484) (lf 1153022671488221232) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3522875)) (node (node (lf 34636831121423) (lf 1022420478901846028) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705567) (lf 17181098004) (lf 69823216705567) (lf 69823216705567)) (lf 7315693645) (lf 3539321)) (node (node (lf 11745435815) (lf 1022431475360464928) (lf 11745435815) (lf 11745435815)) (node (lf 5302231115) (lf 846766899965952036) (lf 5302231115) (lf 5302231115)) (lf 16712130791) (lf 963883579015348302))) (node (node (node (lf 1006739467) (lf 102266258800686) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 140752723771472) (lf 7583703057) (lf 7583703057)) (node (lf 1549304248486510616) (lf 7674692299359418548256) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3326221)) (node (node (lf 10182836929063844724740) (lf 136353267253326) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 747680011045355534) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1908841) (lf 1153035865627951152) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 122606352326799) (lf 936826794463068174) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228325409) (lf 140748494503956) (lf 4228325409) (lf 4228325409)) (lf 7449731119) (lf 8925839367)) (node (node (lf 7046897705) (lf 140754334023716) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 936849887629803576) (lf 52232238784527) (lf 52232238784527)) (lf 141303956299961) (lf 1089648))))))
set_option maxRecDepth 524288 in
private def p22186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1040e841cd808207320e7c041039d0eb602183ac86531884194432b8c420caa196c62106590cbe310832e868f185c1a344e1898e1382464c6171191248630b89208e7b013c39e4c2b8086323a560c231045a2b02388c0d307961c42047c08f0aa103ee03380fb0d1e19b244acc2b18ba05645944875969a0564625485590ea09cc13c885490eb225413588749cb70f14265839b0b8539662e180f91ca9395e2a4822b0452170c224c447089200ca72ac5491ca9389608b803d1c4939562a380951b75382670482ea9ca7320c687838919dd13a62ba84e89193186c30e88c89bc315840dd82349b9b0a7c1b18dcc9243186c30c89209a3b34741c48c9e860f0c1c6f04e518bc212143084e1580560fac70a40af87d602bc04a4e4f889e170a6f0c30500f51b5630b8de08c6b185c31a46698cd21b52726c5cb0aba189630b86248d9f1b3c361c74d0d8536766598ba1055e343a313c6170c4d35a610e8d688c6b18946ce86348e131d343844e4b893a18ca724c03f003a006c0a081549bc3378436a4e478ee2199c1c54dc78c2e371c31246c183761b02722c04105320d241644733856a1ccc3a686ce8d83173c25f856104d608641a084d5046a1cc43ad86c09c871b1c36d4e41808238fe14b8303058d38f60f68a0c9c3f387c0334e3b849a094c1984e399af61b8a71bc29f05d538d624284729c671d343994e31950229d41f7896e89cf15d4273466f8ea619bc0334711885e1c440334e2f8b96157425f82c7058a06dc19984d50c4a38b6398875b0ed51a0634087610d420682715c12100f538a612781e89c4f117c233819a9c0b049470246718ce2019a712ce2101fa388e38c868f8ec61a3a710c3d30905387e33b866c9c3b29145168e1b871227a270cce191206126c4894e19893a12844794e17923e23d425389069c2b0f142104e13809a013c17947518eb61d442d7471b8ea61c6a708c6a11c1f1d843404e0d8342382e38d87530d491c3e38786778ec619da704c19105dd381e0938e0581c601ea701c0e500f5226e1a1833911351fe63fb87f900f519c633880fd0e8a1a4a700c4831b37019c6cd871c8e2319bc3a987108d5b1d4c3564dff81b601ea6fec12900f51b7e18d86df092d1bae17982eb01de048408746df8dbe1bac3944dfb8c3e17942c086488e5b038c0d347158eb61c52369c571084a14cc36984028e171cb43854df981ce01ea6fbc6eb0dbd1cde3a687368ee709ac12546358ee61b5430c86350b4e0c5a6facd7b0ec918ae30e8351025a37c418c85310c5537ce07384389be30d446ae44eb898213aa6f7c5d70aea18ca6f6c0d9016d37ae107830c9bd30d14135838e8d331d8434c473f9b36019a382c20d0a3d1b4e39f87690e091afe39586d28cd319a435f4de78ade18ca3a0c7410a6537962f386468ecf185c2ec86368cc7198c3b34de3884a16526d4c29f1b5136be30d83e30ac636ba6f0c6690eca18926efc2250aa13776310822506d2162432685b50661376e059841c8e431dd439046398c3218e26ecc3bf1aad375e2bd86388dcb1d9c3b486e49bab110423a4dd3845604fc6de4dd1826e36f61b186211b79373e310829f06c60caa144c443088a00ca142c28900ee0a126e6c5ef021a0bca6e5c3eb07d200ca6e4c6190c46371e6d38dc58c32175c2ba86349b8713242c183bf0bd613f26bcc36f0c911cf626484cd03d11c9e334873d0a65199633287268dd3158c25086191af2188c3b286690e421dcc3744d7989420f942bd86190b36167c3198d79091d37063b487229af335e43914dbf84f2164a6dec29f066136ee26584cd006536e62ec84a70c651c0e3a687029b6f108c20e4db58b2636ce3b387690e9136c622084769b5f1ddc33187230ee619a43b286230b3e123a6d6c6190c6936ae13c85949b430a7c3108363044a36826d4c5ef021a0bb26d3cd9d0ee535866b0853289d70ec42754da581be0a2a6d1c5330e4a1d343a046338c3218ca6d0c1370661367e3908d9d8eea1d92363c74d0d8d366e3a286709b330a8c2e180f305d9365e0208201035a07326cac68f0ec61a8a6c9c299065136462f7810e9b1f0a5c1764d578bda355a6c6c5b50b8211ca6c5c45b08c2170a636cd8b18be07fc6364d8b83f607f463c4c93835a072a647c4c709960eb2645cd8b191e0f4464c44118822324c1e48c8e88230f3c1ea8c8a873310441cc83c09b170f641ea8c8c8003004400083a49b13013c102807a9b0f014403d4d859942360e2c78c9a9b03132430f85e50b8535fe303851e8d571d8c35546f9824a069a36cc7610df105b61ad80a102d918ae2d684948a4b149431587650cd21b543a783170a5e16ba292c5250a5216bc18b87510eb61b626bec58b084135ee3ba86d49af3198c3bb4d77821a06726bac3bb0065065e0cb82530329137626384dc9ae717bc2e146e98c3215ec1f286330b4a123a333c6670dd135c63148529062d0d1e2e68565068e18926b7c621053e0ca26b6c6190c6e18e42cd85230c49359e18c85a11acd35ae3bb86d78ed21b5a6b4c291062d359e18d85290c49359630c87210e4619a433187650eee188c29186328e1b1a043b0870c9ac714cc3bb8d618ed21cfa6afc5c905f617e26aec61b025a0c6a6adc7750ee535662b283450c51355e264858503ce13f26aac5e90c99354e03a80790519) (ReplayFast.packedGroup 6 0x16140f384f885d30bc42da82e89e97084c30585209e930bfc28181c09e8f122c2ef85c29e8b11342e14f4381c210e27a0c26d104d3cfe06a8f089e7b038421b4f3b8d221a1207ac0f50b853ce62c185ed09f13cde0d881cc9e6b136c290467d80c6017c03281bd0d621a5433e8f2b81fe003404b400f80c6017c00780131e553cce03b851a9e630b6c16785c29e5f0b842e14f2d8cf2025a795c0971dba03f20d7c1af03953ca62068f2781b610d2792c0ed01f93c8e205846f07813c8634780fc9e3f076433986a89e3b1ac434a4f1b8d1a19cc0ec4f1780fe3c5a78cc6770d05029e03f80a69e2f0294341867701313c5604280d5016d3bd62df85b105dd35d66b583168893112477a8473021235d2789c209039936d66da86229e23082c0e54f0f8bc60baa786c0e30df13c2e021807a9e13021404e4f07893a3a42782c28908a53c0e24e89149e03169c18b4eff818a030c6334efd8106029277dc0d1018e2c5a5bcc039007a00ec5bc4ef98bda13f277bc20f05053bd622484749de703e40194ef1843a092a3bcc71f0ef13bbe0d581bc9ddb094c06c828290af0d1419c834310ad3bae310829f1ae53b5e14f8ed69dd3359c1314ee78b06079427e4ee58d9a0ada771c29f05d935561128d549dc30a7c1b28ebd1d7d0cae195832d0b6a15143244edf853e0d941954edd8cf61a4a76dc291066a0c6276cc07505153b5e1b08ed5844a0cc2769c8b3124a06ec4364ed18ba218da757c5e31d5d3b3e14f83611d553b360f382f29d97158c3144ec981de043a755c2251d56399a763c3491d8b0c0c75a4ec38efa1dbc31c86370a46166c3114ec193ce170a75fc5e906ca192275ec54506611d4e19c87528e530a7c2e1431f8e5219946fb877d063d3aee2c185eb077e13da75cc1bb0b9e135218fc35f0c7218dc29685a7063d3ade19e874a9d6b0a5c162474f8bd216243a74eb38ba61d42758c2a103d13abe18186109aab0d246aa4ea386923a8a756c58109f93aae0a583309d1b160c7464ea98ac6239a753c5dd0c953a962ef84fc9cc7158c7314ea385320caa750c0a10afe092a2d7c5af0ec93a7e33786849d3b14c424b4e9b80ea10e274cc29905893a5e19b821b06353a56093848a9d270d4473c4e918ba217146b24e8f8aba172c311422b845208ac1444e8d877e105a745c5e50b02191a744c565068a18926b2cd65091e149c29586231b4e18ca055c0ab04c53a1e6ad848f0a5618ca742c4ff075e13da741cda70c493a060d881c89cff036c1314e7d85220cf473c4e7b872e0f0273cc6251bea0c6273bc2070a4139d66e0848e9ce70e9437080669ce3023405a4e6f8252122a736c2130a3539ae1a4832e9cd319b435a81d49ccf08941944e658926398e6cf86249cc302346c94e5f811a02da72ec5891c7717743234d918b123642717c5630c4538a62e28e158ac6375c6cf86229c0b036c05d4ded8e121c926f2c5871b21375e21e8d7987c6123a6b8c2110a3535a61f2848e9acf035c03d4d59843a0c7a3bac2110a3d1c562ee87078b0e191a22cc7070e2a11623b4c0d9017510662a184188ec70e5c1e2471180921c423b0c6171c5d1b7e30e86de8da70f7c36945258c2e14923adc6171ae11d660118e148dd7384c37547538c2e359a274c4c109d11d3e30f8d788e9b188471d474b8c3a35a2273c4c109cd1d160278e288e87083c70247418c2e356239dc0df05190c6e30e831a89a712fc26941bf807606fa0e0c03b038106f601d81bc874b00f41d243a7807a0e9a04bc037012d026601b8098813700dc04d40ff807203fa051c0450145029e02280a6814b011405240a9808a02a20ebc04703ad076602381d883ab011c0ea41dd808e0772081c03902050ea601e83a8838700ec0e141db808e076a080c039020103f601c80fc876b01241da43b780920eda1d9c04907650ee602483b88c6f186431b472f8ed21cba2d7c7750b5d197e3a2865e8de71d1437946af8e8a1aba33dc7450cf51a1e3a286868e271d1438946fd8e8a1bf232ec7530cb91bc63a986f08d731d4c35c46918ea61a42398c74d0e811cae3a6874a8e3f1d6c3ac46cd8eb61b3237bc75b0e611b8637086f68e031b8439d46ef8dc21c7a364c6e10e011aee39586c88d6b1cac35d46b18e561ac232dc7630cb519d63b186ee8ce71d8435a45af8e9e16ba299c7430a65019e33a80668cdb19cc033466b8cda019a330c66b00cd006633080188cbf197c00c465d8cba006232dc65b00311c8e252835f025a0c642d68619063614c42d3852d0c761ddc3b48723092d36e630c8dd6862f187418b431f8c3a0c7a18cc61d06310c7630e831c8c47185c31146298c2e18a231dc6190c75124e30d8492892f186c24b448f8c36123a248c61b0921125630d849489ab12fc26a4d93809637b26c8c61f1bc935fe0268d908af715ec6dc4d558c42364a1ccc0510731324e1008c92991f084c6bf41e9809e07a21e2c05107890f0e02883c2878301441e043c780a20f1a325c61f0c95192630f86488c8f187c323464d8c3e193262ec61f1aa9072e02081ca8663188419841b5899a06d21cec4cb073902e602580b8817b012c05e44fd899213f2087c04d021d02ee02580ba816b012c05a40b7809602da04ec03f0139137e26384de89f7132427d44f9899213e227bc4c909ed072602081c883a3)) (q (ReplayFast.packedGroup 6 0x285c50c84510896338c817815702f605dc6758b2b01823c5c673901507ee3bf43428691203203f42e18115059e335278bc0c107de0ffc78b502f824e285c50c810f20323dda816d027024e2fb4764c16f1d9140ae03f80c1014940a67bb810ea04f112c812902719de1824245502799aa31841bf8ce1142e28648118beca04b048c5f6502385be0b942e142d58c16181472942cd85aa0b342e15021841a361a80fc213061940763488102a037006c011807aa01f061c80750198bc617bc74a50179eee3faa80ac0e50865177e2f085df0789404e109851ca023160c27c408b82263c92044c08901161542807c4631ffd403626d83aca0170ffc0b080a4a0130914051500784023efa802c3fd014919c601c8670a00700e408b83d70ce140061ca84e5076906260c48e709fff048c7644ffd888211e27fdc03f01ba01ea7fcc0e705193fde33a86fa9feb161c3264ff3866a0d3c3a54ff18b8a18926f2c4ad1bc93fbe0c38ec89fdb03b415780fe9c170684705847c9fd7048c231810e9fd3011c1e784e50cda1ad40ec4fe781da3f9608b8fe381fa388c23e4fe188d603cc0874fdf882a0f027eec1ed0356070237ec441090a114a001c6fd0e7e000c1d94e7b8342365407e4a49882a39ea520c083014528fe519837f1491284e5098a17071228c2509c385070e284a519c38506f628ca51bc08d1b7527be18181cc932701340278ef4931b26344f78a310562264a388c53f0a8e105c4c8819f1426290451d8a37147e163c3884fdb818626027ecc58f13bd3f5e156811501fd38f62d885bf02fa05dc1794a0d941a29c41e88a7c93d727ac71e89fa9fab004c0de4fd385623bba7e8c0d51f9f021405a4fcd81923f2e04080969e27131c2668f129f93034c06289809f8f05fc133498d9f8e265c155898c9f8f0ab415789f293d707e40f989ea9e5700f401d89f4941b0f641ea8a6a93a327443354967819203444b34a018cde19ac33c868f1e5527463478102933700e401e8998931f14fc2a38417131e26824c8c991144e07bc506499183fa07cc500471187f600e4264890513a228040898710931f13244d1899f1322263c2c7899b120b0fec27289049f8b03b47124f7980ee01d41864f2f9c1e028a0e6c4c7099a0732736ce6d1246142c4954e6d8a06141449249bd937a26dc1578988936313444ee4477809226c223ac5b10b7a1324265847708ea102c1e14d9b8b6216fc26484cd03d20dbc1764d97881e3c52594c4c7099239b46b883e096471324265845f0789261617a838a90471404542455f94820e2451341cd841607321fac9d5139e0abc4c543e193ce290c1c48a2a8743157c1d083e107e91f2e26384c90f5f01e428d44f58b0e12cc62e44f38ade17446d64481893a231202cc059162111c66cd847c80b301240238b4516521f2c27884f309ea01643068f790c1d01664c28987008e2ca40248b450f9613d4278805908e212045a482e103c23d147df84de8903011c59482d716721f2c1718b411bf61eba238c059008e2ca416b8b3900922d143e584f1169a365c591847109022d22238c047165201646cb8b23130a261c0248b450f9613d42788b4d05c23d142388b428f97011c5948049168a01344c3898505ce0b8423687ca88e3134423887c48f9701245a289871cb512062f987cb08e30abc57c4059808e2ca40248b45130e261402c82e108d901660238b2900922d144c3898508e2016409081231e5e2ce45a484f10be62d3202cc47100b2011c5948049168a01344c382e705c20b5c72d8b3909e22d342f9848b169111c602c8047165201245a2804d130e0b8c17382e11682396c0f38dfb08e101661548047165201245a2800700aa261c2f88af901fe1a5c377882300922d1402a805908aa119c2408b489047013417382e105ae183c2788e5a8f5f011c5948049168a13c40f38b4d0be611c641183570f5d11b623684710b853f0e599838916713cbe1e2839b05ce3cba7e0cd7f1e5d3efe0d681c886530a9411483289f7b138410684dc9f7717fc2e14fb986ca31727dbc4c90bd63ed622085c29cc7398c6eb4fb39d0618ca7d8c11f021d367e6cf84949f5f188c6cf8d689f5b3a246d98dbe990b319c642837d18e93eae3b6872b0b21392e2ec8e4a9f53178c3944fa78a1617d2394c6210e513e960f482ea9f4714042b68dbe9f4336b429683169b7f156c6df4f9f841a074276dc12d1db53e7671c838a9f37187c2f48f99852e170a7cbc21b062d3e562f685c29f1b3e343bd472f8e5e1d223abc50b09aa17dc39787569f27049c7c8c0e5034d3e3e6ad8dac9f1b1cac2c94f8b8b66184a7c4c5e30606363a7c3c5cd067a18927c2c371021d3e0e218843901b610827c0c0f101e63dfe30085c29efb09140ea4f7b855e06f27bcc60b0c060b5c27c4f7781e603c42e1468b8d921a2a7bac12308ce043a752c51b1d4a14827b9c4e503ae0ee436486bc9ee308e405a4f6f806e0334330441f89da11941e244198832107a35dc5810c990a0633686bb05013db61d28f6b8dc219fa7b4c51f1ecf01e42454f658bd20dc43254f6380ea122a76cc0791db13d863a782849ebf17a43834f5d8dc21a5a7adc5e90c953d662c78d509eaf01dc21b4f558c16147a7a9c2d319bd36d62ab8db49ea3039c21b4f4f8aae17341a186249e9b0a5c78742f18bda) (q (ReplayFast.packedGroup 6 0x391c7a74e6786ca35ba14ec29d1ccd3e761a78f9d1fe5068e0d281a300f537f61078dfca08708241464f6b87ae034c330409b819a0fbc1d48f6b013540ee0c1903b0b1639c281dc1831cbd38160c78e04a06f13740e55027835606fa12cc22704b2023a378c58b08350e9601e86f10cde002c1d2500381b239c2386c0c100fe0ffc805870d08593f8e2a2854f084119f6007867c9eff0abc0814f7382b229027a4c6911e4937e61088df88aa3024c04885509e37039421c4f1781c20272733c29b0065380e044809c9b6700c40e543f18ac60f8c1f84d7f823e380a6b3c58906e61922674c29b053a372a672c13b027236ea671c3df07e1330e13c8e89165736cc2ca4ac584e6164a132c5b30c210976132854504b9092e2b9824a94330d8c75146fb8a2e0bc22efc835096223ca236c29f1ccd0b566bf8fe10b850806237810e8213285c50c82d500f22fb40848455040233a4801848a840311b41e6820119c911b6084846d17da2e0c16a807900ee40ec07585df19ca012422b8ceb0ce2412c82445df821200bc2ef82d508aa0f140f0802f021211541e285ed01ed177e01782d5021211541e284e308da2e0c81d80eb040e08341098cc3194633540d582af1e3603fa084c5df19d20424672820108da2e0c0758fe28bbf04246728bed05aa01e40178a171432410a100cbed01e20b5403c802f142e28641008ced07b60f546748ce308ce122c2ef8f44840300bc5f6805f08da2e0c0778c2f05aa01dc0758027040e08341098cc31946335415780ff0d2619ec3578fdd209a40c4562410997da03c407982d500f2285c50c8109079a0f3c6748ced1efe122c2348f7682132fb45c182d50df6330c1028cd50402328c157820719da11b40778c2f20763fb434686930d2a1b6435786bf1e2e33ac6b382d500ee009c1fb84011656042405b4f1797da2e0c01c903b009211b416a86fb19860804651820519aa03bc6178fed0d261cfc8258c6102f6409a6b3c3b90766005c7a446fb9e2e33542368bed170603bc61782d50df608346518fed05aa1bec1068ca30356359c5958077004e042405a823920761a34790c67303a91bee6b38b2b05aa01dc0138109016e0fdc67684e50df60ee278bcd671656009c16a8077021202d411c80b707ee40ec1058213194633b40d58f7282132fb4084817718c211b45f68b8301de30bc78b8ce908fa388c0454d6797da359c81b80c318c205ec67584011e4140de0ab8bed01de30bc041804908da2e0c01c903b0cde1a1477e9009080233840c88cea9acf3c841fb8bed01de30bc024846d170600e416a903b204e318481b80c30cde1a146b3502785aa409603c8077034d3c86024846d17da2e0c01c80ef185e0b5481d86fb07721394676820d0426328c66a8f210e7e1a4c7f64f2185aa01dc01380c1158b027456246fb88da2e0c0758f210df503de1e09011078903d607b80f4a00b01fc8025015848a409a802c0c1013138960d581d49acf01dc6b3843319cd359e041900485ab2fb4712811f208e0b54676902519d20f6c2368b83207603ac012801d0ce201146b38b2a9c4b411c5f682d519da409467483db08da2e0c81d80eb18c2413c6718e250ce217cc0239014a09f03bc61783db207603ac3388e7b009201140ae8ce5165633ac2378a48a097034406180c919ce2cac6cb8ac4a09331840bd81a69b2f063c6cb504788da2e0c07580fd017e2fb416a8ced204a33a41ed846d004a007434b86ef00f6048466a85f30905411620683c0a07f10540bf8f148d4f1cfc35381a0a04b40fc6728025003a4114812807aa08b286450b8bed00ea00bc821c0f301e2411281fc46d05aa33b45c1903b01d601241e78bed0246412a813c4e503b5400e6778ffb8bfa3dda7b6c08120653886093845f208511fe04080cd1c3e40ca236cb830222045c08a8bed19d2335450b8a191eee180c234848a883f0fbc7b6903285ab2e0c012841f05aa044c08b8c611ff633a216ac41f208e2e0c01c903b004a007416a846d19d23fec630902500f6122c05f80d501c22cac673903717da03bc2338c2f19ca020c1e58e9f200911b620f8b83208e11b4013809c88db40ec07580bf01c2400c67342d5883e00942368ce91ff60b52236c0eb170603f434b86ef0be200bc2368ce3090611fc1e6845519ca0f1428b83ac88db2e0c07580fd0d2e1bbc2f88e20883f2e0c50b8a19083e045c08a904917d9107e5628025003a107c05f80c918c201ec08f8bec883f03ac5c190472076009c012801d005a00bc50b8a190ce2107c1e68ce5051240fc50b8a190b6a13b41e2846d17d9107e5c1904701d640ec3388ce9204e00bc50b8a190792339420f8f7717d9413626783a3075a338a823d04717d9412e012801d0ce202fc03d504999d233547c08f7708d239ba823c02f0092011c6728cc3021613c41e2504588ce410e7a383c49e0b009c012801d005a3c12820c0670dc20e9a7fdc1271ff53e5601681e905463e5281fc2a30b8540f6094901ea0772fb450b8a192076335416d8f76a077285c50c81f119860b9c7bb503985b60b1281bc15917da03bc61750358d2203f2819c0cd07de0262818c081013140be2f384ad1fe93c5e78b8beca05b049c06b81a6a04f11446715019824e069a78bd0271e2e053c562501599aa0b5c6614f17a05a30bc5c180ed204e) (ReplayFast.packedGroup 6 0x10f4096849682db04b41f2816d0d3e370436b84970b5a3562372ce890dca37a286bc33308d93b9e30e90d69d0f43ac3b24d6b8e423a1a3bcc5d121aa1de46b54da79b4e18e2746d081077e3a34773810b1b953c0631c86370a5a3c02884c21d20fd441e24f890ea20b0344353484b8a02212a881c56f0c71440624f8dd6a1ff0ce483a8df51fe143f63b6872b158943ee1e28416a1f3078c111825ea1ef038c14650f581de43ce0468140a1e312cc38a50ef84f2336a6f3c5d91bcd43161b890c4a1db049c03d50eb9ab642ba874c5dd0c99439e03f80a29a2b0e0468a40fb822e03b407d432d844a04dc19650e5893e385274cc3491d31438e21e849b1ad10fc61ea83f0a1c30f4c1eb83f0a1a7387c7e647238e561b6a1afc35f0e453ae626390d289e70d5c279413d8a9204f22aac5570aa915862b08eb889ef179427b4d7d816635f286ec21d062d336e2ac8cdaa10317ac86e4e2d9c5a188a1d6c39707593f1e0c08fc6a0ab158c8404fa78c3a086c2ad87309ad7171c7d347238e4635ac82a50df8a56125a86ec3bf08f120f6282883c8dab1b5418b50db8aae188a2d7c4bf0b5e3a3a86cc3bb07393b96772876a9d0b0f7c2c88e850805435e10e90ce9a130f7c68450d58ba2379a869c4c90a322a12844c5ed2111434604f8266a19f15fc1ef8726a0ff0f9483f464b8bd21926324864b219b161c25b50cb83c60baa640c4c11901432624e8836865311b419481e89247142c49141c7838e0b1a863c2910b5e3e1a862c5e9217115462a88154a1870d6c7cb50c191d624042128934a17b42f444e50bf8362170a151c2a1054542f64598425114542ee15f85c2a1731964325470f8d8e1c3a85bc041059142be1ab90ae838f071c0e281e89aef0db46bb431f825a129418f8490a16b12a448350b3a13621b4135888ca16342ac44c834311a536ae2ad8daaa15f15f46d650ad895220e2828c56f0aae4142852d0a511aa0d5c43f50a7a14e42b425584a511e942b648f84a3120542ae19c8335116d42a659e816119050d0685488b7068221c2854c343068a216a70dce1b1489429e4228839094220d250cc137143142961a9834f1125377e30f85891bbd391e17d8e46a14717a432450a18c8a0cc276dc3511db5177e2ef8835095a20da2efc1570966177a84fc3e5025a0d4425186dea13b0dc462e509b84f209cc4295099832619140ca475f89663fd21c8c75f0721135617d84d489ef160427b4fa384e63e8a759c5e70b123aca84bc273212d411e17d90469d6712c475950978ae6165284ac0430082138226ac34109a942361b5908ca127126483750918b123ace1b9864c827f1304759413d8b620a7c1b18dbd027e384c09e8dba9caf17bc72b508f824237aa846c1371d45422e6bd852ea113160c27b452f8a5e16ac18b442d87b210b2843c5e30606184a216c0cd085a0262735c2991cd542161ec866e865b0d9c19650838b6a184a840c3df0e6141fe2bf87309d3f3bf408c8e9ea0fb013c02884fca0f709cc2b990751de205641c743f387c60fca387c3551d4110b6387842ca0f303b407f50779b2a06822e9c5050ba617da75ec29f06ca3af47dc506986ca41a274fc3d91d3d1d46260875099c710946714cd986da336283ac34f043a0c6a839c4c10aee1cc2640c5770e4d0a8e15180328eaf0e0c1c48c808e67162c20b44d58ab606ec285875709aa169c3995071869e33823a8c5db0ea113e62c085e509f141be2c4836f18b93b5635281a0965b10741ee873091df058459645558ab215544774de381be0272684c5670e61336e2b88de2985b30b462f4c2f870a33ac0ae8c2e985b30b40ae8cda99af0da476a47578aaa1d5a639cd0919ae0e1c639475f8cce1d7a7d1c5730b2511b61b0846c8e5f15542808fa30e5e3ae2836c123021d3b36108828c99b317b47664c7798ee0df41bf8c68927f141449f4c7799b20e0463b4d9384be364c1334fbd9f7a147c26e506b826e0cb2834cd6f0a8a317211bc55b046d419e06c828ca0cb13847de81c88ecf0d6425487669bb7162c6ed5063844a0d9c1984e759c9610f424e8e750eed4186719872b09aa08b42c9505f8242043a82ec1e70bda0bc417584ff05ea17da82dc4ff0b2513ce13984f2a0b3142c562c57315893e36109852089e715bc2aa84f30a163e3282bc34104d608646f04e679d7e15147335055894a04b431c86370a5a14ac2d286dea0a70f046ab4e6587c63992828ce831b593e5e7c38df51d6d0cee148833b1f2d3d1e2648f46889312bc2244d638c32358a049c54b0125382e08d8e0a9c432c8c7104fe983e63fa2001c049000539ee0898e7a9caf188472b4e5b80a2396a369c5590da53e7619a8f9c81370f4404d4cc38aae330a562c557158940560f990149f2b1cf47ca4f5584263d527bfc1151efd35fe0268d7e9fdb04547f6500b818e402a800c3d52001413e2638f989fa707b47e94a3f85ea28fa826c11301f93dee0fb8f7aa087037c8214e05881e381279ac20d1e693bbe0f68eee9e9b0c0c7a64ee78bda3b9a053c0c1014d412e10481ca9dff031c77f4efb81a63bea754c5571d5113a62eb84e889cf175c273474584061d1202cc04500b113d61b884f48d77179435d4c938082324a824c58b0166099a6b1c4c11ac63712049c0f501260502823c33504e63e72723c34304e6)))) (q (q (ReplayFast.packedGroup 6 0x21de08f85ce8d9f1b3c17541df83be0852426c4c90996119c1e248238b7a114a197cce5065d207e2d885bf0992133417687451de91cbe4d889ce8d9f173c1774501841a223c75244d39c5a134a15ac291067a0ad2056c5010d9e195c18180ad098e132439746cf8a02132426386cf0a320c0c056872f925224c445c872f10e51b3e05684c7099224a441189308a0316c42df85010f961b0432a8d4505d60bbc2e78b288d9727f4515822f12d905ce2d885bd0b7e16dc0bc81731cb11b0626384c91e6515b62b68fac8787132426583c28abf157c4f14501815a19542d884c90c1e2a14360850b0a02251a360c4c7099224fc4a146698b1e28aa18ec5b10b7e094c12882ea8587284c4ec89d50706274a12fc4c7099a412a0e6c9e31fb2274a056c25f015a195426384c9063a083428d40ad84be073445f80ad11ae16fc1a482c284bf073445f84c7128213244a2830304bd07361548669039a1954263894110ee06ec4fe46698caa02b446b84c7128216c42df831d09fe35141758361112e1b0443b40ad898e13242d885bf015a195418e87cb1a8a0bac177851b165201dc2e7c179034d0c762638941099225142d88d62854b131c26682a4815b02b413482f51ae6131c4a0831d060622fc43b82910b9e086c0dd8de10d9e0ad2328c9dd12c62704064811321a50c7626389410992251412fc2470a061942056c4c7128213244a280ad0a32091c28189fa815b0bd46b984c71282207c40e853f0b7a15242df84cd09960c0c45f85cf052221dc334821b0376225c15a86cb1af60cec18e834d06a204ac12f8263109a0b5c0568ef293f7131c4a08d75039a22fc4fd81bb10ed35d618186518ca23ae26b9c33710ed28de0778a369ac7183c12385031509351e29f85491dd21cf26a2c4c70992081c28d4c43898e24ea5d1cba31722090457c4b6581c63bda561cc57157a08bc6374a678aca3fc249cc939027a24ea50dccff197608bc56d493b88823baa49cc071008637341b18da9040a286437e830c926709ac13c87ac925b3b943124927867218a248dc2a31ae5243e21e8f0691ff2d1c2008d4491d335346a383fd1695234622085ef08f117962c085e520f922d61e28d7c911f0104810486f805e0f02420cac315ae0b44565480581fe004c0e04773870e0e04692474183a64342391c1211fdd1c3e3bb86d706a60cea334cff30cd2415a0b6c351094605b41f2821d025a427c24b83870e1e1c92373c57d06291b962ba821b0ace358a371cff7076d1b161f290e31bda1022329c5cd1c29168e2d0862489d7176c27542479236091c49c4495843a3a847218d5c89270d3c67a42478c6a091c474448d8c3a18943b6876521164422188c5a90b3a168c2d58524848f091c46883390ac60f8c1888665048e23442468841025a124c24a8db90b3e16b41a68e78891b194c2b1824711a20c4433285a10b9a172c45a892710de086c362890f21c623fc24683171bee1dc431446c58c3e179c220904e8ca7158c12388d1067218943b28d7b0ca616b421e890f0962179c75990b9111e0d3486e465387c60c44332848f0932194c48785e706e242e2329c3110cca438c36246399fe61c8c7d1451d8992131c28e43f38ac60fca31ac9331276091c46885570ade21bc10d833f06a60c5631a83150b4235d218acdad0b3618d2188c93906221b7412388d10cb20ce4437821b062e0d3c1a98639111d0c4636e824711a2194c18883151d2e21ba362c4f511fd194e3b789330b4224e431dc5570c4918e63a7893a89230a447d0448d848e23441a884f510810a9610681ca84530a941148330848f124476b824706c624e44478639127615f430c86e310de086424890eb0aca194c6218a67069218ec45a83470eda246c24687308c73091c84682471236186c1b5888f0c7221bc135821921d622d436282f51ef213d477b88ff14360e2c373907f0ab624ca362c24706d6223c437826b043243ac14f84f50bd223fc175857f03a609243628663068e24e2371c2470922373a31cc92d10dd091e24890eb10de3b5c4478247033e18e41b28ea30dc918e6437888f21d624ec3718938848f1d0443784911dae223c10c829f108243ac402880312720d1412388b5069239ac72b8edf121e24ec329857d0ece31043bd81590d8e1dca123c86f068a15942488ed7111e09ac10c884121d617341a3876d0ee21b0c3638667046a0e2c17a82af048e24ec2be863902c21dca123c29f06ca17a417581d3048e05645b246e5927222d42e686e48dc715f46f486e50dc6166c7c7474190de124476b888f04d643ac1428c6306ca195c6374491923643ac437849112761d04499865904f23d8467a4db9a21e179c883492d868a24e23a0c49106ca24ea248c491094a04dc4204491825643ac437893909221d0231dc86f127215948758333069222d42e686399d0636e431c86371bde23fc2be85d9125a223c6ec890e89231c846ad8493092214ac2d2863aa1bf356c390843d093a437c72547418eca1d02875d111111e3b5c09b884106b224ec32c90ea89d715dc2755111900a0d54420880306ae24ec2f4813d053e0d3409b833104561ca26b2c49d0bb23592875c35521d5443e24c84a31fea23fa886c0870065442e10d8337062d43ae3a7888e9e3f0104163465d8d22197402a80fe9ab306ac78f8eee8d3f) (q (ReplayFast.packedGroup 6 0x27d40208a37138203b407f82a9039d0c760a68693063a28740438a6b04a202b40268015146a045401c82af1fda03fc4e08007002628dc335803f0d56258c11781bc863b005451a825f13ea3fb44e08183063a400a128c015146a02fc06980c7019a034450e897b12c62774367808502ee281412880b4829b021c4db814c84ef080c128873c829b00e40438a6b015a005451a81150e7e012453480070992132c1e2884d08aa3f9453640ad87ae0f2c2878a6c810f005451a8115007216fc0338087138203b405682a9058e03fc12f8693143a05344bd8045018a1cfc1c4837d13ba298c07282770b9e26ba13bc127023e11d20a6c0150b7e02b4163825f143a28d426384cd01b60e241be89dd14c605f40d38079039502b600a8a35029a2774594814d13ba021c4e08015146a09dc4bd8083015909de1bf8d4714c502b60a689dd010e27040768015146a045405680ff0d1a383c0618159014a0fdc7a8414d810e27040768015146a045405680ff0d1a1a6429f85470992133426580e5029a1b3c5028203103e07a408f831d034e25ec0ab817b021a4274041813314de22d470c414d850627d404389c101da005451a8115015a03fc349867b143a05344b1822f0249053650e8015146a053413b4283898e13340e7427787062932092c0810196025a056c015146a131c26682af039e27d2043c087028a2772043c015146a1324266837f0712298c50e8745140a09dc11c828480cf131c26481eb03fe146c538401594e616f4229812513ba044c01c8357143a033c2648087191e29c40fe8d45135e1aa403386c9024202b433b82830d1e1824426848b14d2115407e8433002a0fdc1d9428381c2036c4b1897b050601fc04b4125828a04920c4c253031104960568677138204944b1865106ae2872328c0cb05063f2a1abc947010d04961ab8651143a049404380e1007e02b435589af1b1235fc502820b13ea0534526822d1fa51946043803f041e35fc4d7435793ba270405682818d1e022a043c0390b7a16fc26684cb1376281402389b7010e28740f786d113ba044c1c08a63050208e411f897b00960d5c328803f01aa021401989fb016919461ab86d1137628140438a1d03de011c4cd803912c60a0c3284357810e28744dd8a050072011c05689b703de1b444ee81130702298c140823f12f6012c11c868f099a132c0c4808d00de00cc075904c850329ac1ab899b0cde1a141408387050629344b181471e7e27047b9897a86af0d5c53946d1810e287405689b70cee1b440a789628da30a0c7e5814513810a0e26384cd045e36a2043c0ad0d5626ec502808712c60a0c4ee825f147e27d2141c6d112f626ec50289b7008e266c01c811304be27d40f6866f0d4a06840af8a6305a626ba043c6d112f6083c4dd8a05136e011c4cd8039098e133482580df13ea07b404381470506270411c8083029a277408981590cde1a140514087899a131c82589f50da226ec056868f0a7e152452682b11bc6021c4e080ed01fe044c4ee89af16ca0b4c1334ce581da3392368c9bb140a26dc6dc899b1ae6277408989f503da0364107828304721b426dcc20f098e13340e54d73815a1aac4dd8a0513ea3cfc4b18a3f82a229341198fd2936f29ac06380cd12f63cfc4b140ad937602b223ac5b10b7e16dc2648a6d079a11d451f499b898e132453583d7141a35cc5364357898e13242c7899b14e102ee0bb81a6815b281435b84c7099a26bc16980bb136e29c40f980ad1b720752056ca630b6214fc3268357015935d60c18e7093df03440d040bb85a6298c35b85bd0b7e16dc26384c9099602ec0308113022e27745368e2102f63fac534802713de29c46b9c60b202527be80a84e512f6076c06b8f7081770b4c53186b70072131c26689ef1ae635d453880bb1b7306ac6d4cf1113e902ee7be81d903aa25ec2728239031e02ec20a8a689aeb27bc1698a630242013435b82131aea27d40d58f7d03aa25ec11c818f203602d26bac213008201ea6b9c1f3136e29c24f7c9ef03da07bc4fa825f143927be05f82d314c6011c35b84c7099219ac3548a71202627bc30589f514da06ac1eb8f7d14d6036c4bd4d63808e07cc3354d45808e28144ddc2d7135d26de26384c914e6266e30385188d9f074c4cd80e305ea16c42df86ce93370bd408f8ef48da3011c4fa8f2b035639a2354c9bb079e143e4268a6884ef097c4cc8115133607c40e9804713ea06ac15781d50d6e19cc35586d1136e0bfc13b86a90cc2143c53846a98be2131c264851884ef07c46a289f503563c8435482770da235144fa805d03e20bfc15789989a8f094c14242779a8a27d405f81d305f63bbc4d78277143a351c4ee837f01860324531897b12c606341298fce9a8f02fc17a85b10b7e047c2e782ea9a8b097c50e80cf01960e0c4ee8963029a2932672c11301fd2ca61c48a1c947f396c5344a338186033c4bb4a13946628fc5184a0b84361b524fdc18d01f1278e3608ecc939f29dc53e84e5141526ee1ea83db14d926de4fa8fdd140926c67118482928f083c7fc4945950a29cc26889fc8e5f1cbc4f1432f8a9216fc197494382fa1be24a0c9f912aa0fbc4fa493f92be29341f78a529253254c4e9822f139d235e06b86f8917f081c0f44897936e26ec11789508def158437b876b068d223e03b806f1a8d) (ReplayFast.packedGroup 6 0x1bf43f885d909ce1dec3958041102e206c26f84e10ade13fc2a9859304f21e9a273c07300e201bc0cd818b0c6615bc40d4021808609d437e84e70f46155c0108e4109d218942e687bc89d30ccc2368856804301cc038806f0336062c3b28d5b1bde1e840108de70f310086010905300e601c4037819b03161fbc2ec8637069a0d4c14c87d489cf09d402186fd00e601c4037819b031613a42738def0ff5139e02182750dfa13a4720818b00821dec3bb872b0cc60d1c3e3857509ce1f0c26f84ff1b7e1f22273c56504ea39042e58e4d21ae139a274c56504ea3904039807100de066c0c586fb05e213fc274877b0eee198c1a387c90f8615bc2e590611c9913a627486f70f92379c3dd44e9902a379c3f644e7868e189419f87b4865b0f8c73a42758fb61fcc13a824703160cb423d84e70f0a1de43ff44e780e209d4123832d091611ec2e3818b0ba2140c2fa875d0eaa1cdc6ad84e71bb21fea273c18b1bde371427384e9093212941a683af03a61e1c3c5450389fe140c75d87fa865b171c0c5804307c61744229843b0b8211043f4849d1cea35ac24785750eaa19943fd877d0c6e0d3482e4299844a3b5c14f8dd903ce17b482486ea84eb091c14c818b0c5a01bc01f80350082010c2e887810fee1f6c270864f100e14ec3ff84390b8a1e6c2b78db51d1209a413a827b0ed61d9450d871f1ab6109421485f50bee43543f1811d08e212642548ddb0f150a6627f80430082137c3fb418b901a062c40182990b661e0c196849921221e2a196c807053211043f487f31c521f6a14cc18b0f0601c4021845309163acc3c5418b8b12177440983732122201c3f9849900861bf446887cf065a062c49387bc8317089403780730532418c146818b04c5249e2e687e91cc61f6a196c333065923463ed8563124e1d943908dd70fd1204e3c1878a8fc3155c314478382ae01c403781a70fc21f9c038806f00e6204c3c183330336091c3f987cf100e1f6c09685c50ac63992416c16717ad207e1f7900490271f9c0ab834b1c911fe662682b118e11f9e1b4829f1d551f8676787cf1c820d443f988070ffe1ef4855812d0aae17341488e788fbf04645ca479f8a9e099a3c3c0b31fc64122344c34b02a9197e2ae85650f3d11e62b28a0a810f01fc060808721cd066e23c807b0cbe1a240cd80b3004212643c381e7078a10e420c478781660db424c904904ba153c6f98dda8337197c34480b306da12640868d77028a066a344c47900f61e1423c868900f51e163f984a10fc5197e23c807b0cbe1fca3c1c297216d197e23c807b0cbe1a2624c906f1019197e252878a88f312648378479102112ae027804d0b8216cc17944a7809e012c2a7854304cd11e632f8479094e1f7c24e87e0894f129c3f5447980a2013c02684990bde11e42e082f306da1a2425284ab0fc11a263c184a10f0d197e028804f0096013424c858b1fc6099c1b688d10cbe12a425287e68cbf1e1424e87868a1f3dec78e8fec89a7059452043c3855e2e7a029c01900a6053c4d441339f9225dc0638a2280a7208c029894f019a032c51180c1130209dc00c89df017e16c42df813312860bca099c94f019a032c40f8a2280a7014c4a780cb1355014e4a780c1017e014c09983c313c6260c028881f024e02fc00984c7041e37f4020897309a21fe2099c4d3026609dc4b8413393c604cc4c1897d09ca25d2269c9e309a6143c40f44d38026131c26482771382260c02084d28a1f049c0d3820f0a7e151c2a4843705163f1c6be44d3902613444b94133824e134a029c9a90033143c064894f0192143c344896713c625ac061894b04ee255c1e1896509ca014c0258a370031014e00984c70992010440984d112a90066064850f12a21a24061894b04ee255c4b389e312d60f0c4b284e5009602fc00984c70992097c4aa84d10032204c4dd8dbb12c2056c08388468033143c06486890186252c13b895712aa06ac009896713c625ac268894d01da0f0c4b284e5072a014c02f803d098e132403e882d12c2056c00c865f108e1b2434e818f20020edc099849b12d120b600989e312d62554268894d0b7e131c129818d1c0a0b4c4b4895b058e0574157882c8a1f02fc7a18f090a1d208e009839f104527060278dfd103d0f0e20683c29377063412980b4936f0e541d9468994663cfc34449af8192022c4cdcedd2061266607681591cf525ee1e5873e92c70f3c39f473d94760e14529418981b2062237cc157034111de33482d708ed1b4607686708d9f131c264851a8d53084c78542058a7e152426484cd040a07a46c482d101ce39fa344c0cf01922562334c049008e281a328c1eb0e7a27aa2e7c1590d023dca287c0d11fb5134e71e81a682e316f42df817702e203e223ac67b012d10ce35a868886af039437c40139856004a18ec64509750a0e2ae85cb1b8d0946542866914fd05362e5855d09a502b608f8ec8810f3c6404b401380262662033c247098e132473640158992132c1e24013802600540338a34802726bc0438a6b002a28d408a8039009a02b40a6869304a20c744bd80450cd61aac14189f5055e3fb407f89c101d6004c0de835712c608cc0a58a4c86af1334265803f22190a0e00a8a35022a053434985bf05060aa416280ff01da052c4e0431d829a1a4c0268015146a045426384cd063a))) (q (ReplayFast.packedGroup 6 0x105a188cebb1b86081c0f283bf0bda160c83e878b08e6420408581230ef61e4c21042498622087430b85570ae609cc314876d0eca1dc4363872b0e6235ec333824b0492425c7d190750c660e3c1c580c707f207cc74f475b8aea392a22cc33906a636b43bb86d70cc6189c2d0875a88070a9c3bd42058bb60ec42bb849b07ca10f422c84028037006c1024793803637fa0b9c01b02e50cbe00d832e8347006c0d147918036246a3c5c01b1d191e1e00d90ec8547006c151413d803604f23c2c01b1afd1e0e00d8ce8853b006c14e4781803637e2115c01b0455112600d84488eff006c72c477d80363952183c01b060d1d0e00d87428ef7006c6e5428980360a223bcc01b1b751d7600d8d888eb3006c6c34033803600ca03dc01b00f51bf611786fc845b08c41168abe8eab2b541178cb28d8b369c31d465d80721972311c0490c45125624d86c486b70d6c24a45af8b9616ba15ac5cd05691c3e06b89428dfb07b46ac46f781da3f5a145c0db05150fae1e489b680df0fac03746eb868a299a373c0d913750a661b082988cc307b4712465f81863dca223c44721b118d606090e68c670d6c83d45af8c2e16ba315c389185d172630d907e89ab172426a40938a8e024a1d2c55919c5026600d82111c0d007e8058e11052900461f783a50cf202640028011003d13c62788e5a8c4703444bd423b87de08ea30cc6191912327c0b58b1e8c33186469e815f169518660b18161168117e6641837f1a1d17d633186d705223e1c29483168b9f17a40868485096237522e3c01b027a374c09b8fa904520a222d3c549066103ce17982eb01e6417a2cac051009a17842428db08b27164c028804d182a0ff460b459380960134586459185be170a287c1ab0a1d15fe0c8810e8acf030c34786a30529156e0908fe11e61140e14b85028aa708c409245038bde3ed2279c0c313310f0e06185ce862b0e541e483a685670f4401e80d1023219aa14ac16103410a4e01b80c10cc10a2e20680b6850f0bec08142718882178471a426f80ee147a121c2e91d620bb211ec5ff01e908ee064903083d300e401b8a96837b15c43958709084a3a1207fc08d0eb102860fd81150da101ce0398c8906fa31ea039c3891a2901be11380b10129010e21288c280831c846bd862a807f006c03d8dfd0422183a01ac01b01ce37e46fe860e8043006c0268e2a803f00f41f783d11ce5006e1e1801b003e00843cb401b8042006c01a8e410f4900d601f80210efe00d201fc8070082010c2a984e10cbd00d640385c5069e0ce410e802100360aa401f803500823fc487f876b0eca1dc4039871f1af6199c138826f062e0a3c2d38293052a3c7c17a838d0bee17e41ed811b0e7e19b433586930d6219dc07f81bd1f9a2a62010c807068a007c00d806f00420d3c3e98e4d1c821db43eb872b20b21f52039c01b0eca1dc46bd8667062e0e2c14782f51e3d01be037834f004101be1358807068a159400f87d50ae6140c3a486630c51008600d826b100e0d142b280210c4a1dc414b8667130a3c7a010c01b100e17147208246803f391400dc01b0fb5007687e8f4e803700743f1801b00421eb42b887bd0f6217342128cc30f29006e00f823b00de00840398287003a10d400d80b90f7a00fc11e826d014208bc0f48a8e847b159c10c806f004201cc143857f07be007421a87bd008228945c48ca514420acc1588d611a121d243b685950c4a206a00fc7a3003e1e9a11dc4250ffd07a601f8041153e2afc56382af048208fc42040a19036158c3de85cd0c2e15fc037801d086a0a2c00d8021017201044fb8b2101421e44717876d0eca415477382430faa0dac65a401f8ab21ef430b85cd0c4610942ac857f07be01bc00e84350516006c01080b90f7a007c039876d0eca1c2439585950b2213fc11e840512fe0ebc86784f7047607a4593423d884a15640208241047a08fc8678a0914ca26744fb82d1055e28e200ec01d05170c5440e882500421ecc3de8f4f0eda1cac56284ff0082010c14584df10310a2e18a80210f6620947a7876d0d86415c3d4401d851613cc00e428b803a008449987a280e3057c5e3401d900e161c3de8021003e01cc1a180710bba1ffc2ab8f4f0eda1dc4395866705160e2c17a84f50f563e5c56287cf09fe156c00e84f703d10a2e03885dd069a1d7c01087ab06aa1e2a038c7bd004201bc039828b00e20c3412382fb0cb2337a00ec071003a0d947dc829f04020bb22adc5e906ca38da274ccef159208cc65443ed85f6347a1aec35d1a1a0ac45cb431587da0084037804100e60c5414584e919510c5618a881b09e709cc1e143ed862a206c1e18273062a13cc72087cd0f4e13a418a881b078615f430c802100de00fc02180730432156c0dd8287102e33e45648a290a061d243ee83ed1ac113ce18a88210ba20c5440d83c30afa13cc85788170ef61cac281c0410086425426f855320b513a6316865489cf407433c43c380421eaa1aec2ab078509d61ae8274862b1f6c3ff856f0c5a010c18a86350dfa1fa419687f2862b00843d587ff0ba2171474390da84eb0874373419b867e0c520c5c35d1d6d008613a818b00861bf401087f10bb2139c27487a704ea39043e6807300e201bc0cd818b0c5a010438781bb0fb23b5c1b081370f2612e41ac8cb689d300840c5804304ea) (q (ReplayFast.packedGroup 6 0x33c0658ab48fe7003c2c782a90fee045408186930cf61fcc0a2814f02a23c6c13c838315a2049461e48038b1e09a456d8d2f0aa6123a3f9c7f7022a0aa408186950d7e0e2400781fd10061fcc6c148038fee045415481030d2619ec1c4800f1e863ad40a58803157a30a406582791f95200e08a82a902061a5435f81fd0fe51ffe7cd86548ff7036c21c47f78712003c2c787fb02a23c6c3fb47fb96ee262c32c86550bba184c2258f9a8fef0e0c5ce47f1934205744c4455f9ff6043a007c7ed0fe2157c63c827904e609f41c08d1318022e5c08982a902061a4c33d868d1c1e033c0078c39024a197c5668f3f166d003e5cb81130552040c3468673028e2b3400487ab001e0b8c0ea8cca8fe719642f882fe8abf1fb4134855f06fa0e246438bd913ca328432c86550bba184c24484851ff63e123f8c7ed0fe231e41c38d0c8fe31fb43ab42b38d1e0aca3f7cc09070a2f623f6c29702a20b12374c1790a060b9437447e98cf21a4408045af8b5e22e23f1c4670fbb048c245447f87a211fa20fc3d1072b0e5420f47db8462021a3ecc7d90fb607f40f78cca8fb71f6466081f319b91f660f881ff03f6331a3ebcccd03de337a3eacf5d06291f4e0ff90848f9f1f3c0b2815b15f91f3e5e68159160d164622e85908ca71f34329815d16191f365d8865315f91f2608a86708f8f2e4c5ce838317110ff659983fd19f51d5647483ff07f62d122d1c3d1002113a62748ac10ea90c5e19f821b0aca168c18b47c3825a1c846bd8e9d1ab91ef626485ed1f31066e10d819a8f770df46f0479380961e4a3dac117023604745b747b38a8e14fc20d47b1804e041c05a4091811a024413147ad822a0abc40247ab807228023d4c4db1b66403233fc6c90cfd1d6e26d8c928e4f03bc82f46e99eee3ec2372c617218d11ce1a7833508e5194e0ac882c8c6308bc043462f822a04645a7426584ca114a241c3d7090517de06c807a8b5716ac4228913093e247a2ebc4db1f3d1756026804f05d1171e027820700f512060d881ce845b08b424045af9156127445345ab8b5642d441c45ab894a43222bdc88d084a22122aec42510c508ce119852589a221aa248c8cf0087010c460448f986a311c2c78c4a890332bc1178ad0865b386470b431f9e9a324c71f42f18536072a14cc585044a0d840f38ed70532364c04682668447054c0a88abd19220fbc64d418b841a084c163413f827e24f421d8445088611042258921027e088c196848f0922204447688d50ac60f8c19c84810ed61d943908d7b0082375c42284991c3215ec45c887304360bc412385c50a4a16ac393818b12620c7c2bc889283172044405880f031624dc12488928a4b0ce440885250ea20d3c2ae457b902217341488ff30ea21576449818b1261124609f891e891f0cb409f893d102223b448f85630456374442291010cca1dbc240834510e51206314893c88b30d8c2e3436d87a60e9a111c223065b110409f8912863f22d41b6854f0ef6078c82442238baa091c09f893d0bb6088c2cd813f089611042d988ed123e24c432a88110c1a13fc49b8e15003a127c70c889303162112111c13f0896110445c89130baa0cb209fc481044604fc22584410b6610ec1238921091e124432a860d09fe145c22c855d115622c418f889c8abb17341a186271aca1dac48c89170ea20074148888b1d9e231a22cc8a7121a242c2b7801d0bae11642fb448f897e15742e58e8f0eda1d943908d7b0af61fac46d8907114e0f8c374878b091e23cc09584a5106e16bc2eb86310c5e242c398818b042e221c6de8eb7118916be74787651ab616bc85782910bef221c76788c48af73a3c3b28d5b0b9617642d790af1aca222c4558ecf0522231a248c8af121224544718f030ca5120609f844b065b0bc4123431f8aea0cb2178c6551d5d088e2208911123a23ac1f18e750ade24d209fc13f08761704220891105e2088c3bb8dc104e90bc624e891c84eb24746bc88ea844717442bd89011012247424e8e4b0eb618dc2be892f069a224475588d3063e062c421413f888204fc48385d10b8209d4857888b04463aac1a68367215a18da13ac5c50eee198c71788dc844715ec2e285d111ea231c3fa88dd0ac60d4c31b8dc90952245c41c818b83ce088a09fc5c50ba2248422085c108763a444878275094a20dc46d88a71c5e1e2c3b587650256356c6bd813f118a418c8578886827f1c7c2e285d103160a4419e8491110e04fc1a685f684eb171448784410ba210ec46d8e2f0ed61c7c1f185631d22129441b85c105e23a641628481066609d4432888706a61b941b685f7a0ba242a178c5c5121e11042e8843b11b638bc3b28d5b0ed61c7c2b18e9105ea17dc27f84a5106e17142e88a19215e120444383530672371c178890a8ec71214123465d8bde17b43b1400b845e3f32004c00b0012001c002865d1e591e9e0608fca8f4b00dc065873e8f47033481846d389820ec436947a182ca021a2fac33d0be91d7e817875f021d005e004801720810c6e10d8fa70db60c6a3cdc27904d6220a3ccc4c70b851a0606086810c69088e2c18ef9077a02cc1b68267044e088c1518033020e33623cbc5ad063109261a78248891b0d3c2464249867209223cac0c91cf51e2e1f18d9f1c5d1d2e2208310891b0ce42464473871e38e43a543f99f06) (ReplayFast.packedGroup 6 0x3c062800502a2053c78d82c91e6a114c7a58f551d2a133c7db8a7512de298454082310135022684d8005001e03140448451052e04a42458f4b1eaa3edc29c89e909c20b041c38a6081130014007821308a630ac28f8f8d0b0a135c04785bb05760a740448550811f114c002800f0426147c2718f35018a0aa416481530f7a079c4b789ff0dfa2842007c00f0896023a0d7c589044e098412c81ae875709e43ce408f9d6a0544047909a86031e6c139884e811f3ad4002800f018a11440a5808f0912394470d82970c02062c7a387990a35023e14b8269058e062c28e85210a3e13640e28d810b0a386c7db85c3091613bc276806b0246023c07c8033073a0fa433e42bf9e6a0b1c14ec29d0a320c0428f429d8b0a0afa044c5b50b76148428f83ab0b0a1abc044829c8ec3300c1c18c0a8af709a42bd46af8b0a41f233ec32d096a34722bdce5304cb0e1c1c18c7a801f0314002800f0c2209942da82c703161ea2007c0c5001e154e09f874f2135003e002800f08a5143668d83891935003e79a800e860301b41d5829c857f16d483e829d072e0eac73b84fc818b001406286070cb10316002800921363ad400782bf0caa187c00286590bf6031422284430b7a13fc1348589044e09e43ce830104b313640e2808f0065089e2c4861f009e06b4649803309b2089c12c836f04c50c06435876110e107560898814811f089c0478260815315ec440400f852e0b1a004c6050cb1001613482a9001e02a40048301091e00140ea858f17522b6c07680cb02021a4c33d88031f960b0450d41d585522b845d780cb01da0404349867b1f96154c1178cbf058234d2002c14f000906a60d481d4838715a470140c588a630ac2e14009828a00160548793000a361400780090b1e30641c082d31a750026134848f1b0a033c1548baf150a102c0ab815d150e30842ad8d50800b02a43c98d85019e0014007826905521f6c286858f03fa2ea456d811302061a4c357867d058232ec50d81c30012031233ecba902262b6c0fe80cf055234bc22882311a8200241ea87aa8a1b3614154850d058219f23edc0a90f26051c286467d819e2b845d7811304f209f400487ab0cfa32fa286c50d1b091e963e78bbc8f27001423a800e8c63187c7c2863f1eed002e2818f62800b18c4054800f04d20aa40f48d85019e1e4c0aa848f0582002c2c781fd17522b6c6a58a1b02260012005cae1175e3394349867b001632fa3c9c0a9001e18c40f48d85019e0aa40a587930b1e07f45d48adb1a5e352c089823100091e4e007814b03d2202a356cf0518563dda318c0a9060236140a9850d9016163c1c38d2e8603003c0f4c3030cb102a60f48151015103ee08181171835031628687aa81531e4c00781e901f611d40548b77058209a41548301194207f458f8c57157a2b0c062807f012e19e434886ad1faa0402054c7fb0c620aa408981030d2619ec01c8793019e003c0f4843101f611d4160814b08a202a40fe80590e7e0f546228ad9001632e2318c631001e03ec23a8b5e8f27054c0f44631819e003c0f4843101f611d41fb82c10552054c18086310072044c081868d0d26383c0a58451015207f402c873f07aa2d0c56c8c4502b240aa054c11302061a3470780cf07ee02a2180c12906021e4a318c0cf07ee18c43d2845109be2e945bf8525154518c613482d3201e2dfc57c8aa30c322e8c31840fb8872036c05f81e902a6003c16082a90fb600e43f9814b101e1fa40fe8059185232741ed80fa8fd3309c62a8abb163a03b411787e90f4d1fce3ed80390872036c05f81e902a610c41fb800f05820aa408981030d2619ec0a5880f0fe607f402c873f07b62b7465e800b18911fce154811302061a3470780a990ea09cc0548b4c8fb71f6c4078b768fb710e406d80bf03d2054c21883f7001e0b040a587a5101e07f45b58aa317562dfc02c80370016046c1ed8e1e8f4b2da45508b7d15ee002c0ac8f191df9149611785248817044c83b81028173424405c41e99e3610c474d800f05523d0c0aa81e908a210e405f80db081611d43d287f717b600e4089880b020607f434980590e7e0f5460947a585a61dcc30c8c89163e320c55e82410fb511d6304865888170aa4205900f0f4a2f6c3f980390226040c349880b03fa016439f847507aa34fa3d2c6550c1212b424541e99e860aa440787a50872036c0f480cf0fe600e408981030d26202c0fe80590e7e0f6c60d47a5901e3d0c00782a905a610e405f80db0ee62ddc65081fd00b2320c64e8abd022e0f6c11887aa83d307a45bb8bd915fa07f402287a507b62f523d2c81502061a4c39f87a5018a2a2a40ac11717a9204e08d8b5c9023057c5ac480fa10e1962406d01b1e2d202e65083871a691fde5bb87f3870e2e82007c2a9001e163c3f987f7028a053c0a88f1b172630dc5658d0b01da1fa42a947f78fe6003c2c782a90fee346c51d8a3d172631d408981030d2619ec405814b02a6195432c8c3715961774309800b089642ec655480b98ea0e1c68547f78fe6003c0fe82a91e8610c43fb83f71d6a052c4058c7b17322b3c61d81130072339434686931c1e19ec23a8fcd1a3209b479480a71671202e32a86590bba184c228844b087201dc403cf9b100b133429b85bf206e0b1a23ac04912c500161ed81030f561a4c00284748fef))))) (q (q (q (ReplayFast.packedGroup 6 0x16d43d482c6838b13bc44a81f11805028e1eb84291692401456e407d8002196432a85dd0c2601f416282cb0b82114c26d875b1ae20eb4756407d8002196432a85dd0c2608440a5828520ce08e4051807d174e2d9c5ba8af30f6a0f0a03ec0010cb219542ee86130146084414680bf00d20a142c4823913c6354c833814b0c3e17c415481e30d5a0dbc8748297063e38fc7cd8e4f05aa07140ab828900fa079c089810309ae3cbc34641e7992e308c7e28c8c83c72f4c0f187a50815078e5e986450816194c5de40a38002196432a85dd0c26084414680bf00d20a142c4823913c6354c833814b0c3e0a6c05181e30d5a0dbc8748297063e3d3471f8f9b0a06393c16a81c509e20a240f3815700fa0fe40808af515122bbc57883d707290fe63da87de82030f0c08041e795ce2d8454b808316e2134c341867720662dca0f1c239169e204c1b781e702020f0c575837f15d9040657286811529028e00086590caa17743098211051a02fc03482850b1208e44f18d5320ce052c30f829b05520fe48748f890d5a0a5c7a68f9b1c9e0b540f18157051201f420580a3020604043da80ed1849028e34686931c1e19ec0518a8b16263db458c43f98caa0dbc142429b82a6410c16542318462091a005c11502262f22000c44b000a00046f9800b08ea2fec14b82db145a28ac2e1400b800210e406d80bf00d201dc6f984311e363a6c22880050552002c14d86c10b762fec28f848b0fc6118c51685eb0b063ed43c183f88b7700040028f1b001616ec357c14b1d8916ee21c80db1be6003a2a9c56719c90a6e6838c6f19be33e45c8805903fe044c01e83d513a1002e21c80770896114432a8009100d000622580050b7611d42a9829b0aa616ec23a800b028a053c228800505522e44564848f01da0404349867b0de6000467f45538016054407185530519188e1e883a68bef33bc67f8cdf19f22e445648c350dee03341f7899a8b771fb400545998f563322291cb4d0cbe312a1d4c3851705088e1c28b9a8397012c2fb400b8896001400581cb08ea088c14dcf55145a1ef2111c1cb08ea002c22880050552088c67f8b9118de044c08186930de619ec56480019a0e33e41ec83ef000240ca111c1491e7e003a0e5c00b000a088c0048b910016001422882230012148c15485990226040c349867b0b760b14165829b041a072c67f84cf0226040c34986f300122b2467c83d107de0ea22ddc009029633fc11dcc35159208ec67c4599801231ba291c00502a6165a04ed01b0139088e0058451000a088c28e82bd0b76044c29185991592341c67f8cdf0dfa33e2291c00508a2002c111851d057a16ec225814b0a4516ee5c48b8f15362e043c98b868a470af4154811302061a4c33d85231592123c0408cff206633e2291c2bd0cb21954403852314463e6a291c1eb090a0aa408981030d2600e43118f9b099613241e28a1e857b14746338c651916317c5b68c6d0a462aca111c1531d69002e22882851aa6071c39d90670d5e11d400589e30c163d5424585031aae2a044c38a751c6227a44b7845f07a21c34541400b8d5e11d40e3873b04460a343cc85bb1546269c0058475134e1144225879d057a137c5d08baf174a08cc5bf45bb88ea02fc22882a90072044c081868f0b76002c22587a28b7714e42dd84dd0592324c5438a8114221eae1ec8d628f470a5c3cec2c904be170a3ccc6af08ea071c39d8223051a2af44f48799001716c4301800a8f3311d44f4845108963b0415e84df1942320c648823318ad1abe1118eb48cfb31ec55e8c9b163e045427381028a47045400844e78d1a1a4c707867b0a46029a111c1c720ce1cec142814b0cfa11d40a5823908a21e7423a814b08a20aa427380ed02021a343498e0f0cf61e6c11144e798521e6408984e68cfb419c39d82850472114433e80090d5e1e765b58b7717522a8c57c8ba50cbe3c6411d46af801208e415486af0226040c34686931c1e19ec3cdc7990cbe2d1c5a1823b15211e666238aaf162a207c62246af80120aa455e8c7b1922326c6148081022a139c819467d851a02fc39d84510896201433e86af16ee2e645d78ba517522a8c3c9c1190dfb07fc1ea80108d5f112c3ff467d900a0a3405f90670e760a1411c8d53055219f414b82c70d5e055c37e8895049e324c30c84dd0a7242ec6c5848b0bba12e237ec05900721bf40898875020607cc349873f07b20f546a046fd99162af463d8c91193604540f8801084472af411187a319351abe2058c2901da04043468e0f14822c7a33ec8050ffd18063e78bbb02be2bea2cccec50cb1165e6378cef070a337a2c2c103022e2fd22a9c209041e0b2a2a8c68d0d26383c33d902b0a47109480244278856109c46c451d8a3a03240688ac68a3b2acc0668c6689e713cc28e80cd018e2a2a28ecab901822c6a279c0c901a2030c54741c7852e071a277c40b01a2030c58544ed800a2fea26bcb3506fe2cfa15dcbeb06fe2fba14ec11916a903866378b331a0a058407042618c3e043c31885e91b31096677f8efb165d08c6282892283cf204457141c78412083c16340e18226040c6ca81a10192030c54640c585de324c28b81c6813716642918596811f337c637837f19e9003e5998c6f172213cc61a4005801e0c0c002408981c22032002c005018a154a002c2970112) (ReplayFast.packedGroup 6 0x112c5f9843900d2036c3bf82bb03d30c841a541e7817e10e428e41e38846053428e82bd1552046400840fb835603ea008c01117e107561c18d26838f12040e781b3899a170a0d5c1eb1f7e1f620a6c3d107b233da07dc1f703fe329a05dc0170c1202ec07d814d1e862ffa0a6c1531e86053207dc0bb1e862f4a05dc0170c1218140d580bb02a603ea0d5cbeb0b1e30020a6c3850712339a07dc0fb0eae0e1467640fb8b1e0e145f640bb978e163c5ec40178bfa001400b80c5017618246f98bfe818b187c22581ac817702ec00b84890bfa182424286050c3e001422584511be6137c5bc81ab17c603141018d9b0396170c0a681b3009e052c84c834b054e03ea062c005029a052c06241ab82a605361c28c0681f70a141a585691bba377c3bd84b6818b0a141a585691bba335c1b485bf1bbe0e641bf8d390232334c56b8d37035603247f440bb802e17f430486050c3e001422584511be606b426f8b7518ea32646298c8d055e134445740418526383c0534017891217f430486050c3e00142258451035a03ec00b80c501a201045fe83d116aa2aac00580108083034426f8005023201041e8801115262a9c55682af09a21f14051404189be010421483d911d605344714041823203440028b5b17c20abc3df80a2802f001430f844b08a206b40a981490082037c0c580d1002e2ff41e88b5517ce2edc00580470da1005e06f818b16f202ec79f801681c301240238be8802f0f4408c80d1038e1fbc00b8b510da22eca00bc4d1002e03820e3c047008a2bfa070c73f0cda1a4c3588f7f01c2070205dc1e91e7e0464068822301762c2402280a281f7137c2118c8b01f607540e38c7903f231320eac4231916079c02e81d503c5079e2118c8b169e002c0f38aa481f7054c06f818b169e002c07d41e987b20e1469441e780222f3a0f1cab118a2033400841d5819a10ac55d8ab709a2238a0e3c1f703fe31520d6cf13041242fc0e4418b809e080c03d40fb81f61fe415682af189d03ee01c81030d1e03ec5ec8d63178903ee002842b113903861558b56818b031460081f917b903160fb81ff17c902ee15682af17bd01f6191834a808307ac39d4005800a000403e80c501c201043fd80fb027e114c1cf801301360aa40c58d03145a2e4467f8c6f07ae045c068824701763cc466f418b855217c46818b9103aa33fa07dc0e1018a026c00080c501c20104757861f0ff601f400282a91a062e445158cff18de0f5c08b80d10816091c0ab80bb19be156c1698f5a81770bf41bf80a319ea011c1718cc880830384062809b0082195204dc0d7023e02ea020c659018a1fec2ee807d00020014154818b1712319c07d851d03d22b1c74c86130d5e13fc0aa8c3101360ccc4d787490e8e156433186290816247402088d2831717c403e8001000a0aa407d851d03d21abc0d68b8b16da2d8c1fc81c702b605740c541ad835a07561eb81171362040a0d6cc691866102c63b815d19e2191468040fb82a63b12070c0fb018a1fec32c80e10cb217c403e8001000a0aa45f98b530b0a1a5c37781d509062fd2062c0c51e36078c0d680c5028a053c03e8001000a0aa46818a2d19fe2e445158b33186a2b2408b81030aa205943748cf4835f06bc5da41e3835a03ea0d7c16517dd06b6062865901c3054476240c5835a0314070843107ee3a6c03e8001000a0aa40d78f431a0631bc5c88b331592045c081868d1c1e40ac053815702be08e467a837505a63a620d7c2a91bca31bc5c88b3303c605840ac81af1a09078e061840a835f3fbc61a41ad818a03ee03e84ec818b03842188e9b000203ec2298f050b66110409f80c51f0a1d7a062c1e90189062e5c686451709031632c800101f6114c09f84430b7a16cc2e085b91e0a038403e8f8b058e10e40c58069035e0312070c001041e114c2de800500fa0aa407081e90cb200041078453027e110c2de85b30b823c1403e8005058a184c16381530296078c0d682271926145c45f41e388a617042d986590be2110478282a905de0bac3228f850222078c5c48c6718622cbc2a98cfc83c7078c61681e702061a5434b86bf0dde0bfc24181f11989078e12c81e3038e102c5c541e383c62aca107c00500fa0aa41cf801301f603866378a2d1722003c0a4814b17f603846778187070a156c66f41e796da2d8c0ac8ae883c72db458b8c670aa2040a07dc39f0026113c3ff407d80fa083c87b807d041e419c03e894703c6000407d84531ec204fa07dc285073e004c227807d057e08e41cf8013089e079c03e829703c6000415480fb0b863e6c16685030cba0b6416a86f10b161e7a16ac32d096a353c5a58adf0c322eb464f81170d010afe1698f3105ae15042a6826681f7269c4b789871502139c07d41e7852e079a14dc04515f9079e0a990430591078e0f4807c838f383424141c581460114585407d8fda01f2051c03913a101f66f98eb5000201f414d814b0146071c83341019a360dfc69d40a3850a08e415480a3188e326c5a38ba919ca3cec32f40a3850a08e40518bab16ee2be45b587b502b20402051c05909e60a1411c82a9007219f408981030d1a1a4c707867b0f360e7c227801301461cfc0f5874f03c6102c0ab81c50c3212ec03782bf0a46144412341c58552102c12781c5112a07c414b82e5148a170a0f1c6110c2a)) (q (ReplayFast.packedGroup 6 0x348c5698241045e1e8204ac011024e05d404a81a701ba035c072806900ee1cb42fe81b10356002430f8005089605143bf8e810266053432281ad17e60aac116885a835b3a041a0824304722fb42c78b3b173e32c46868ad309ce3dfa099c1ad053e42f402183350266328c66a82af170506b65f98bff0706301a0d5c1510021068e1b28ee2833304b418d41758022049c0cc84b1036205d42f284f903c2068a0bac011024e066425881b1096619140ba8009035a070c0d581a5086e11ec00282e90baa373c80381a303be071c155820510ae301a0e3c00503f106ae00880090332191409381a50355070e002834b0baa11620d6c011033212c474a419989ea083c0088659035a17f424286050012070c0d284372122067c002819906d60314603885710aa2fca0ccc64d0a8a41ac32685352122069421b861f08f60014225845109ba071c0fc81988387004400281431d7a0d2a0d6c6590bfa424414240959d2a0042004c011024e187c02680950012191431e84631fd603c417581ad0abe069c396888e835b004400484631d2904ce2c7829a801302540268011024e187c00281a70e5a01dc05f80e501ae0374225845102a2196400484850abe3ec426684c7109a0cbc3d98a0d20de03ac7ca81c90ca20bfc4c7826d0f92089c51d4095802205ec0bc86bb02ee05bc026861f026612142fe90e91fea15142a1853f078e112c228814f0b860e7404a82a283330aac10288571a1634841be8ce6826700440868e94818b42f424880a9213611ca008c475002102ae01982890739004600880050266191431e80ab200e03147f580f105d5031600280110266118c05581230362403c31e84510c8a401c0d681c9018a063c259825d1eae070c26e853d1b7a0d2c10181991909080e1a581f9a17a124405481cd84e60cd483841c3800a073a055c011024604cc23180ab03631814245419985fa34441bd8d0a81570044099863d0c82118c22886450246013430f81b103323fac80b8fe1004e03c42a4884d1e1e12dc0e181cd00f602ac7ca41cd80ee077c21c80b50f65070e2a382771be6106a0ccc4b308c6048c026861f08b206641e3844b09f20b847a34199820e12cc0c7815716f2137c231900f0246013430f847b000a13dc0e181cd00f6112c21880e902a60e642e182e104ba0664156835d10ae08120ccd09b033107360268005042a3d5c170844b0b861df40a983988387403c091804d000a070c03d80df0d11070e26f800500ee080c70485bf03861a220d8c0110266118c3ee41ad836217a41754133801204cc09ac4850cb104ce002813500220c7c0fc900709f218fc32181230c3e3e1401680eb088a03c40e6906f0cb2157c0e481ad1cb6151c334899100ee1ec47c18132839b0dc418f4133941a0734099898f0f921c4218fc1350d760c7c3028704863f04d40028451200e19642fe90e90a6a137424082ea826b04d432c42ab85560c7c5ce82af195d0ab61ae82ab863e0ab41558b7a86bb342c17e8c7e85370d7465842618aae3eac1ca41f9873e004c091861f0c7e164431841358022048c24285fd08a207e4874853f026a09820ccd0bd008602a4239829b069e01240238cd0826b013422c84850d763fd41e390e90a7e150c30f80050332112c2e1839d054604d434441fd83fa2dd2102c8a5117a22b410288a883333fd405c814903310a6e02180a9084e15541b4863883f3181422884850022048c00286430c623e142a3884d01de3e0c5068417053627e44ef89c5133e29f453b81f9003201241d4429b9f0a03bc1a68427217a0fd44de82e320de3ee484e866913d60a6c3f883a982261b421ccc98d217a1cf44ef43958b9a18ea1b4c04301523e7408c87d31da90c7e6558b930562342a17fc049008e011459242d9807200f401b8a9c8367072479b81b2819f033c16c42fd86fe0e14690400b80162d3a067c0cf0a390b6628e80d301962ae201dc039007600dc54c42d58b1e2f4a15fc4f905ba360215ecbc102ba3072111c58f04450aee397892910d509b60098959142e289c11989ec844f09b4113429d853a212428288468177180405d429d8a16212a136c58d008602a4136855d10c2430c42c429b906620ac4178829108615647cb42438bd2090a149c1fb03de316212cc429106503e607c8778844f3d0405440118022196206acd53091502e606a808501723c52111cbbd02ba305a107c581213907f662d8c751846143c62941e782c22bea0d5c18b05d105362c3841d08320fa41e240bb8f9e2ec2051cbb502ba2fda04bcb0b0b1e2c3a020cb0102c22fda00bc0ed1cf5004600286050c12005c228801101f602ec0518041012d03ee0fe81f503f606ac65640418c12181402080fb07aa0e2460040fb87122ff2020c0fb087210c406d83f7029a0e2458180450082078e089829c829b0e2455540fb871230042c78bfe812f11443028bcf012e0f545ec40978c0a182405d80110146005c6368aa517922f642c78bd3087210c406d83f705362bf4317804180fe00dc33780410cf209b404b40a3819e032c5524011802e18245f580170176079c22885fd0c12181400280fb03c62f1c08c801117e610e406d814d178e0ea408c8bf917e22c045f683d5008a0ab4051414d86960c9419182ec802305340088aa883c7181430480fb0bfa187c0aa81e3178e) (q (ReplayFast.packedGroup 6 0x1bc2288487017201cc13787050b8e003c00582d9183208ec22f80e1039a00ea039c0b90012077c0378451088217ac03983bf1b86033c0078bfb014208544da82dd0b85003e00580cf05b22f6c60c82590f1a003a039c5eb090e071411d8bfb0406117c84d807304b603a427e40b9801212140ef806f08a2110423487e302d202e429c85c3000a0a7c1a5416988c61104188846908c607e4174859106ce05a2037c009000a0c6c004848503be078c218843904de11042f5845105fa379403487fb03263874037832a8327078c5ed87fb03262fea0f1c48500121104231843908620c4413741df88a2121c220810d090a00240f181c78426407c1608240801f068435386a304fa003a0c9c27904e60a8a06ac77b0e6500ee01d800b03260352037c2cd00dd065618f87cd03ce2efa06ac1c717e500260a8800908623aec1fb843901b602fc06a815708a204d42428f4308aa052c002819503be1f8c118839881ab00242188ebb026a0fdc21c80db017e11442428f4308aa052c00281df01aa1f8c0c0829d0731035611180d517b5077e21c80770882137426f85350a7214ec7408d8b0b8611947c1418188c611a41ae400982a600240a5815103be06021cccae11a92350c5a683eb00fe1a2c05240d59786056406a83691621065621c843101b612bc0ca43759c4e1062033c0671d7107860f08bda86d7429c60f41e183c2307a1b4c40f1e4d0d76174835c86cf355c84d435d8b22186219ac2471806095e17d90bc84470a7461041df83be123c111815d08c6095a195c0bb081e10347fe429581860a52193c0cd0b45007e068801e82fb15bc36240f38b8203ca0b9c17d02e50c7e09586528537060c87a40fb81f60a6a0d1c5e903450c6e305903c85ff08343d441ed83da409a17ec3e9088d0bc62e6892c85d7240c21288ec82d333d461a81691a090ba64f489cd02ba2a0a038cbef00e22c020fcc1ad03f10b363bf8321017501be1ba806f0f210b2e67988ef18c50afe09b834a857b09e442f42ad821a0652155c36706950a8e7e18389010e2b3a047c073011d0a6e2a3853f083906ae2578418801312140048656814306ac64a8b7718f6326c61483cb01410a4e066899a84af35347ac8d048487132c26485470a7e43ea120c5210a3e138429c87bc83a309cc13c8850836308240d881d0847703545ed41e981b639c206acbc302ba307a05ccfbd0a31003e33b823a8003003c3ee8000801f00040918009001e187c2ee8ea71c763e1429f8f768003000406a80b883c3058458840018012003c00085dd1cba02e476c82408173095c0f080b91ec610d20f0c009001e07a405cc0b90012003c38a8f3d000102e600780090e2a00042ee80b90526090c1018223028e182c0f042438012003c38a80010bba02e474583c704861c5404ac09510690a4e12180010423037480c40958eaa23fc4744001812a00041084265857a2f6204ac09504af00240078f5e812b10c404a420f8296089a0f4ce8b1ed2088a04ac2430012003c0f485e90c8e14fc04a41e98012003c74580011ed2002411141c5835a30620c0c0cf03be083c00b848e808301045e340439c863bc2000c001001e002471d81811d4e071438a85dd0a7e187c03e844b0b860c9c2188c19008642f419a8c0a8303000430f800f001238ec29f85dd0896170c0c0815503d23a9a0c0c00f001238ec29f82430a6a3a2c75385dd0c3e112c2e18451203201dc0c08e8109c2146a051c0a3178d090e00780091ec908b626e829c840b08c4650400f80121d3c004800f201e0a1484d8bfa83c3394c1328bfa815302a468341cd839a09f41c48acf1a2e11fc61d41cd840a33220c9cc91157a31bc614829308fd03162df85bd0efd02a666484e519f502765de8b0b02ca3032008c83d048d003e0078009002202740078f63203239bc0f08009044d027600781e1013a05541b88192813b3a54007c0a9001207840628155001e1d3c7e8400f83c203140aa8f4309121774004800f007f037c01f806d0139003e116800f0b1e15ec305880a8153078406281551e8612242ee8001001243c46b38241001208b485e83710012359c11680a90656073402140c588a2053c2258f1b091217740f080090c3e031425b8649205a1cb407d80950302182c3b085f683030b3430740c59e3617740f0800921e205ec0c08d67065630640cf80010189064e79f87dd0325090606f8da500da00fa116cc9b1a5e0e1c67f42278af6165a111cc1917f6163c61042159786056c6084211801200463a78010841f2e445d7858f1751080e5ed82031785081602382d9159233e466f8c3503e211fa101c159162107f606c803e838f071c55c41f98a1a33fa0f1cbfb17b60e2460141e180120004770834a83bf361463741d582be2c12049c0930839071e0fe822f18a507160c28ffe81d3171c12b80e883870df463041b1858a0bc416540f98b7e16f407c41ad9066109441a41ab80922f420bac2bd0446028a04ac1230129053620889d50f92262a099c211039503ee59187b2812b187c08785e91eed002e0f1800a80233b64245400988ea04d40d581750012004409380050362069c39680bf01ca035c06e809509f2401c2258451028a137c09987c717e60aac5ff80fb045a075408a886b10b20e8c0e2413389f2401c1a082bf17da163c59d8cb1187e) (ReplayFast.packedGroup 6 0x4a029c609009f182c10a8052802716fc1628013073e285c4cb89f312be24fc0598a30808b16c42db8044802b16c42a38549099a02bc3bc80f9089205c40bd8014808b05fc0bd80c48037054400cc01b1be6011400d825f003226342df82c710460a1403b825301f642f439e804e80ef284c4ed89d506ee276201ec32f00790116181804480a7004c2638a5f150a25b411989fc808b006c411860b0c120064789828508da004c1cf84c714be26944fe894511360ac445d403da162297a00dc8230036006430482c28037006406589e68033006c6f984c90996208c00d8485078a14fc2a38f8302a6052c01e88230036121400c85b10a7e15242db84c9008a19141b48263091210c421c8209096601dc07880c4808b12e42d885bf098e04042df82c7027a0d2a01ec01907c1006e41185b10a7e132426684cb007a12141e2801b04be0114000815300a619343a2822c80a700f42d880190c1e006c12f85bf058e052c115404f8b7e0b1c114401b8992132c41185b1003200f43078485078a004c1cf8a0d098e034c0a58153008a000400d8c93132219a40278243131e025402989c51372270c48289c880a7004c1cf80ed07520532027c5bf0c8a3c3a00dc019008a208c242800102a616fc163801a808b00f42d880190caa183a01ec2a5029600644118605007a13242658485078a011400989e714fe27f44d289cb148607dc1598fec807b0064411860507c1006e009839f098e239c76989408033052c411860b036604a430485b10992132c01e801b090a27ac1e284770142054c00c8035009a014c02789e6803327ac009839f098e006415d804f934a0ea44e5403d9046182c0d986090992132c24283c508ee054c0dc804f13d600f2116c013073e131c26488e7125624944a089cf09a20fbc4b5403d802600f44f38a7f134a272c4b6811308fd06e623b88230c161824009839f098e034c12882bb00260e7c50684c710da239c4928897128213440dc83a91345011602282770cd108ae2a485bf0696428432a422993be0fd485e41b38b6216f42db84c704160b040d942238026131c4af89f30a4a296a065ca2b070e297a00cc01913a6032c4a9421580260e7c29b84cd041640da069c01913be034c4e94045809201144be404f8b6216dc027827705ae0312104c069087108162f78f9908d6363a101c84506a620ba0d7c1af0fad07f66028bcb02b62ee20fccf951f810026004800081e3043c01680f11f4902ae30480aa838712d40e141e784d6219a03ec5ed211240441de807c83a70ec4384873708121d0427541cd8936186c2bb83b1098210f46b4849503a61c9404f82170e6e073413341e58db601ba0f1c1bd0e49077e332876f1d95074e1f28da321c506b61b1829f027a06b42f18e12837b15640de41cd83a613aa0e5c5cd0dc9071e24d88fc838b17e469241c3865a34ca0dac1ad0b7e169a00ac53f002a10820d7c1f103f633220d6cfa903570a7c1158330833b082c0e441978b62184a0c9c4ab060d06063ae80f682d30a2c015904481ab035463e81c318e104d63b98cef06f633d2099c5fb0b8504066498e0881d3173473c40e18dae198c18b403b861600ea06ac0d506f20ddc62f40d598e60e0c63140cf800a21b205cc665092d02ce157822f10b102ae0948dea8143004c1ea83c914f10256009896913c226844e38a7b07de26ba03ec1e5006501ce1b78f8880df0d3c86e403b861201ea004c009098e1324242865904623ae2008c04b03f90026004809500e60044230845f090e001401d804b01b2104c0e5818b04120a1412680b1069618840378139064a06d47a280aa80df012c3a68229054e1144055403b812a004422f8073001201bc0a58005050a1bc42a784a7069608a4201833080230254039902f0caa002401d80a100de121c0028011009603640e5818b041201f40469003049a0d2c09c8325036a03541dd803280fb0024050902f0caa004400280cf050a0022008c4850012106430c8467077e1dd40084073801200ec05080950166118c230845f095a1954142825300e61214002877500fa080c008c011184102ce004803b014202540378485000a1964142858b04a6093c20c841d1b86119c232853b0a961dd41a581e1064230847a2822c80770254004803b012a12bc03781ab08ce02cc1ba8143033902ce004800501710256037809508c612142438009000a37ac32c83351831025600284850cb2002405980e1012a364414240e19cc21da4067c34b053e1d3204ac009016602842428487000a37ac32c806f012a1d8c03e8619035a033c68d409580120284037836b08ce060404a40cf85f620aa059c485218a001403782bf090a0024002865904d20ccc23d80b3033e033c0bb8c1905d642f412382570ba20e446af40cf80120014086819d01730aac14240b3890a196415680090bde121c0e5820901b2062c0998485000a37ac22884df001202cc0cb82848167119c0c684fb040a040485e823107da091a050c1270e5901ce12a824f09f901be6f98008807702cc142400f8aae2cac3f04009826a00244d98009001e094429f854708c621347c1400f8296002426487cb0d82171c263853f0a023d540a98a43141e27f44e589a50d96143a004c1510011002e0d78b008013052c09a8153090a0024220848708a2071c004848503be)))) (q (q (ReplayFast.packedGroup 6 0x6fa046ce7b0f920e32043c25907e20982042c829108620fc7a7876d0e561c243818e15010a177c837408587c615c421290ef080e021c1f94079904e01e4050843b010a023441588390256210c2e6878b106501e6046882b048e20fc26a883b188620dc04288390256210c32c80790dd6192c3b290df10890236002883e810b0214413878f047209ac41f828500f200a40d580a10cb1021676b882880f3210c03a800510560d341a1807906ca211203cd0510bb2019c41b40758b9a0014415403390aa00a2018c4cf0faa03f2014c079006630d40cf820f0052340c5fd8033186a00c47ff845d145a039201dc6a11c1e02940068e7a8067023c06480c315923cfc5994029806600a409a4033806600a40cf8226805300ec01880750052030c5998085042900a6014814b011a30d203acac9029601d461a403b8062029c22a8bfb033e00ec5648075186a1c9c107403b9a0a07a401480a708aa115c67d80a903421a8c3478b91029200ea054c03101a2030c67f81691665029e0cf8bfb014e30d40a581e4814f2e44076808f00be3f92047c029011b005c5c84075972203b40148794806300c45fd403b811630d2018cb9100762ccc0c68cf5006231bc03a80c915920dec0a98cee80eb01d40188c6f02261be203ac03118de00ec5998183186a0a04351403b811a30d403a8b91011e1a84707808d186a2fec0188c6f02ae04d40a38ac9007618d2047c03118de044c0468c3517f6061c14a8d04811b023c041803118de055c5c8811301da2fec046868d0ace1a6468281310322124a01dc031007633d2046c031011a31ba047c03118de197c3428691011b022c5c84079806231ba03ac18517f500ce1698bfa80632fec0188145186900c608f809b00ea05e443b8f9119fe01e45c88a2d204a0b4c66f811516660374564807f017e00e4076803302ce34147f08031014e08e4046867920661e9c67c815119de13a47eb82ff0d1e341c0948598811b2e4403a82d319be04547a44031972200c403a4033823e026c03a817910ee3e4467f8079172202fc5998efd00631a143488033006101e659983f707fe0ff4682820108de21ba03ac09b166633d404f807502de05ec7ad815119de0ddc66f82d704ba373c852407599ea2e4408f81a7017e0374564807f028a30d4076803102ca0c4c1bb813119be1a7416b86872012332201dc24519920b5c04740338dee3d4a018c15119dd00a65fd80291a0a05740b18c3519ea0b4c0d4402982c2340c014845508de33ec5c8803900660f3402481e9006211c2019c0d10192030c67f8ac91b2e2cca018c157005211ac0fc8a2d006206bc08280c48063055c51680f4805300a467f836902c2340c0148cff0066055c0fc810f02422e4402c8b330186057c67a82e3035e00c2019c3d3079a33e467d83971e4500c666f803903d200ae39f869300763802014c15703f2043c0908161005200ac01881c901a204845c8803900ea07a40cf80b5016e105401982e3011d00ce67d80491aae08e468183d700f233240d7866d0d6a076c33080a919521ebc28f84db09b23abc832402982ae07e40878075009a00a467a815b02be30d4599808d207639c487c80328053058468183d701a2055c0fc810f0242337c5c8803900ea01e402681e905c633240d780470cda1cfc35a8693005207265998159186a06a60cf820e80532e440f481a90052023461a8fed20f232a415481c8835302d40198239035107e60778c3502b633d41728a2d019505860ab81f9040a058467a8cdf201e3fac2318c35004e03ac1718159172233240d78b33008e085411180bd0e9e12f2111c40f082a33fc67d83cb0f91085605f80d1016e103c67f416183f233d41028d0502ba30d40778d0502c22ccc0ae8c35011a055c0cf822706460502102c1f905a633d20fcc15b02c630d48078d0483d3044c5c841e5844e0b4c09a41e184261d620e7c3390c761db43b287710d8e35ec333863280870d3c021806e8373116c00041b39af604b41a887970f85066e19c821d091a16742d085c903c9065e002885a80fb4224028807c83171784220807682ff10f424f87c282eb37ec0c88e8a82e70f0469641718bc603e47c4414d82261a9a09ec4c10af214ca099c1e903c1036e06d8e5e8027004c1024129802607e2093c013026504060098f9881f7004c7dd40f9802640a207ac0130ab503ce009850281e3004c11e40e580263cc2069c01301e9032e0098f76818b004c7e040b380261ca2057c0131f3502860098fa8812b004c7c040778026170a033c0131275014e2e685cb113d013e13281951dda028c0ba82d4808b004c811403d8b6603ca01dc113050d006e2b2819a802b07dc3d64013802a004c32c401580ce004e4118013002a18244c94015802600544c94019867e11e200ac01b0032053c02788228027006400980e50a920054093814f0076062c7c98437050a05cc824403b8076006400d84cd0b7e0b14263814f039e0cbc00a803d0c0a09b48588222807b00ec00d85bf058a00f200ac03b0032004c07281970d9e3d0c21b8079028a00547c8403b8032004c072801b1046182401d803c8027006c19780191046049c2d8853f0b7e05140a7801300a60b1412f898d0e5a05cc022864d2162295c24285ae80a71d0c00c40138032053c02984cd098e16fc16281cf2162) (q (ReplayFast.packedGroup 6 0x1561498f2480970f5c7f3400d801a26b200ac03908fa3f9438c871d000e1a3c39f82f70205003602a804b1406016c09082d3148e0054525800d03d607bc50a806b01c6036406f89d712f225740af82450d0100364ca803900b604840258a03008e003452a8055098a130c26081d90d7a19cc35a86c900ba082c02f8a15004229441eb8f6f0cda257405f80d1018e1d644eb8979149e05dc78a83f707690086073802080bf016c02e820b098a13040258a0303b219cc4ca803905a6291c023800d14aa01547b58a510f0a0e044eb405d898a13040258a0303b21adc355805b0242003452a84bf13e207b402e83d707b6294452c806d04262854044822f12b9017626284c10096280c0ec86b70d5612fc4f881ed00b60b3c16486bd0e021ad44ca8039002a292c090804700aa19b405f808f14b2145428985f104f6423c50a4015932a003452a83d300b60b4c523804b1406015426284c1002a1bd437086b50d2e07640ee81ef0472091450a897901b235d405b405b8096280c0068a55098a130451781f103b21adc33a805d00b6292a02eca2f0096280c0f884c50982076435b86ab132a017c4f88eb5001a295435e870100ba175c52c405f898a12fc15781c080b7130c25f836c80970b8c52382d7145e0b9c170800d14aa016c39c805d14b2081c1be837f142a275c08f80e30095017626084bf0be607fc1ed851480b729544a484c3097e19d403b844f06da292a00ac4c3097e0e9a006c949002a275c006844d01ca011402d8a2e801b00544eb8995098a130425f8a4b00c2017416b800d1406018c0ec86b70d1e19d4826831501d63dd4527405d945e112c00a89d712920172006c06102ae00544eb8995098a130c26084bf05a60b5c5238a0300c6076435b86b90d1e19d4342808b209a0e9c4df800d00be060c804897880c707bc50a80ab14b901864ca8055098a130c26084bf05523ad416b8a0302061a3434986730de6076403283a6802b252400a8ec501e63a5200ac94900c629640468a15002a1b840308a4b089a03940228a2f06fa291a00ac06314b226544a484bf0d2e1acc0a489bf015a11740778a4b0bae03944f88015145d03be077816f1eea293c05684550986130403083c90dc5018e08589950222292c03086ed0dc21a5c0a486d9137e018c056414980aa3c92088c949098a130422680e5145e07fc0ec8a0305c20b9c03b410b932a01544a484bf0d6e1af434786ab0cea1b240308a4b089a0394517801513e2175c52c8063015a02de79289be80c7130c260845508ce293c1e783b680c3130c25f86231e36294202ec04500b70dfc523405580aa275c089899480ab015452a8117132901564d6805d00c21314260805502ae05bc0bc8177137e291c4bc80830216280c0ec84332011015602d805500c2131426184c1016e25e403180eb01de26fc4ca8083022a196c51786b705ae0764501406380c6018426284c309823ec47ba8455149e0edc37f86b503b2044205bc06300c2130c26080d7016e3ec47ba8455149e0edc37f86b502920446501810b85ae28bc08a8994816f018c0308111098a130c260802f004e042c3d880b7047226541fb8115145e0b5c16d8a0303ae1af436483b5149e07840c04149898a13040ec4147805e3f7a009c303002504d606883fb000504be23485e3091504ae24f869e824b33843228cea81f3234c83780f9118a187c24c84ad1186231c22081250ec6233c09585cd020904ae717876d0e060e941cf8452824b23142b185c51c5e3ebc3b585a50e3e04946af80f3113104962e28e2f0eda1c0c2b18faf087e16b446290e11fca03cc44c90b105f60bc207cc125048e231c07c8e29093613d44614125824a003c46788c700f204a600290b0824b233c2ee85630b120dcc27a9091118e230c24c81cd21c6078c4664105800a226207cc5c521ca003a062c5c5048d02ee2bb9073042e074a052c279014902e624c874b0b5502d625088d881670a5c81c80f8815317bc08040a7823e3e42052c2850051027e13980288047008c0d54099804606d2047c0230d5102360118098806b008c01a407b80461e1a036c0230f0101ae0118f0a80d3008c183405180461dea026c0230511012e03d80238412008c400806900da0a341d58028804b04dc0d640238caa02343208645013e02940358069034e0144025804d0b2a12dc20d800f0176153c0128023011d029604f808d1012191425885d50c7a1fd42f287fd0fd61304034804d0bb610f440085571f12064c05987c103961f4204fc08d0c7a191430f85d500d601b418684ab0201023e0a0814b1add0236025805108321f943fa865500a201342c9849b0fd6179c7fe4087a15234ca042c1e71111010e13983390aae18742b9821d069e0214312859d0b42010c037809f0db61cac398909707ba36da042c21d0ae618743b687650d8e1cac6bd824b212e14bc04f8423165901e60ef910080eb0f9419c812d03660d443b287530c761b742cf80b880331214000400f907e210c03c882f000a20ac7a787651af620e47f9882900ea20cc007820321260212007c8331e9e1dc433387651af61dac366876d0e0601e4417833d052201d42ab878d0f121b5400c83190a5a088410f812f010e02341c5838f001e0bdc17c9104811b09fc13e808d056e0ae417c866b0cee1aac32d81250742) (ReplayFast.packedGroup 6 0xf9c11b8dab085a36fa031ce470e9e21fa030c655002d017e1128dd1053101760dd834304360cec3dd82b480b724640e3890c80170274005858f00b6025c0b28bc080b7002c04e858f181d016644288c31202073c47e4057800a005a02ac0cb20d9007e32a801e800f0a140034037866e086c6f8403581aa00d401b837f0712338201dc03b1181012e3a780a4808b11740224049857a00a2023c285013d00fe10d81990b521b7a003c007005100ee07c887e807304b419c849f02fe1d947f885290a4e1b7a01bc2f506660e1406a403581aa31cc1bd838119a900ce165803302d6058c58b40339662057c635403182fe1d92017c5dd00021832016c6591bf500ae07d85e3024e184a013c2a12195008646d84a9093a20c200fc2850065005e1a590b10005005605c90a68023128c03a400783a20212001cc0b00222e840168c83000e34c408d8031002a34cc0018b3d010e00ec14a4003802a34cc0168c831742004400b8c410006007a00bc15d002d007e14d81831cce16aa008c02d0092320a003c0030fba001c001802d1906298400882d70c1601a46678d35017e009c02381f31a5a2e841e78039029900462f1802d1906343c08c838919de048c0168c83002a34cc01a8011007e34bc59e8ad500fe007a003c003005a320c00a8d3302ae05747ff8c40800700b4641802f1a62046c22a80031a5e0f5c23e87190e361a3c35283d7005a320c068811b002a34cc5d0904d13de001c0b1808b0055000e0018d2d1e5200540168087021a003a001c015075e000c1388246800700dc6978455005e34c41e68031005a320c08d847d0e2e1b641d9839307d634ac1dc871d00420124001402183d6142403080211a6a00a480681f5196500de22a8031005e34c41e6802d1906046c00a8d3308fa1c5c36c83b909c61c7438983af1b1a29840688135085e07ac2838d350316147a017c02d190600dc024802e806f00b40448c82805f119c6968455005e055c018802d1906068435084510db20fac695402f805a320c00a8d33001e00bc8544031806e0fdc00a810d0061012606480c315aa3cfc59e403787ee00b400a80371a5e0124043800e809300b464180151a66036c620815d001d00de0168c83002a34cc1ff8b3d001e00be0b1815d1a4a31041698189044d00b60168037005e01240a28c40809334c45d08455009634ba01bc0a7021a00be01780ad18820054699800f02ce026c59e402f815a3104016817702f22cf46928157029e2b540608ba101da020c01786850d36134c1a78130805f34c45d08117206900b6016810d042200b4086802f028a310456a8081005a119c6968455002a34cc1fd84511a560fac33f9032805f3e4c697402d823e0054056802d021e05dc5d08f651a6600bc06e807b1ece3b142f183050b5e183c1068d9c80633d940e1402f98822cf47b2815715aa03040d281c301da2cf41fb807b1dfa3d9c34283050d2203f408a8d0e805b02b4620811f002a34cc5308ba1006e041c059802d01ae1ec43a785aa805b2b540178b3d02ce00b481583f7080205ca016cad5167a030401686850d0600c433b8d0f1f963c340ce84e8806f041c10840318d2203ac08a80fc802b298400a817b023e01740188feb08c6122c09780950c1d00c600a817b006200dc56a80cd014e34ba01bc14f002900c6698803715aa018c6208ba101da0174687811d00aa34b402483cd0ce207ec0fb806119de32cc6958031036101560318c4101da005406e805d1a1e047408f903f00b6016433881eb0eb100de02e8d0f1a6204740318c41002a047c0bd80371a5a11bc02d8201005e03ac5d08f231a5e01541f78d2b00be0184338403780ba343c698811d079a00dc02480570e7e1a4c0318c411e4a2e8202bc0631882020402e8d0f002a047c0fd81ff00c233bc69a805700da34ba031c1450029017600a817b00d5015e20f8d2a804f182c30182d701ca0e6c07b4015802a320c0138d2d00ae1c8c1698c411a4a018c0558b3d00ba02260898ba080bb0f0c122805c80c7320c00a80570e46310404682d31a4a009c69680631a62046c0d086a11c1e022459e808320120172044c415031e3c540aa4057804e34b400a8c8300c6343c08c808f1a62016c05b8415031e29240b48f151a5634bc56a808900ae0c9a05bc0271a5a023c698805b1906018c02c8088811f320c6878119004e34b400a80630246403c620808f03421a8470780ab167a0f0c77e823907ee0f1c1e0802f1eea15fc6e78175214a3492055c18f1fbe00bc7f5408fa01e310400a8c8302ae05647f581471679009e64180ab201e31040478d0f016e055c0ac815b1fd62cf469280270dce0e2401440b78156403c6208ba101da320c0318e7a811f02ac8078c41174203b46418063011d02ae69883cd1906012400a8063174202243918c4101da023e73d808d82b6022e1698d2481132e840158d3080c3343c0fb80608057320c01c8d0f023600ac68781f1199e0b8c0e2406180c232ca00ac08908c611bc6968c8300c6343c5d08d31079a320c08d8455002902262318d3108de34b41e68c8308aa018c03581571c1501ae53080f480cb42cc014406381a203240618d2f15aa365c59e405b87ae016c7918d2e80c3343c0f881ff199e1d6c69a405f809201645248d2c80bb0b5c667405b879a0f4c69683971a55))) (q (ReplayFast.packedGroup 6 0x2c0098359001d004e005834d001204dc0118da101420c0414280288017002c0078009002300446d08284802318b432a80488017002c88187770cc600144758f4f1139002e0ab800918860082004c8c106a6002446088eb001600cc44e400b8022236c4608499001623943a580b511b9002e475857500150046008849d11b9004646088eb0bb218dc3bb80e110bd002e00d885e8003000400180670096001a001c0010cb2000c2c38ebf11a600043a78007048e22448238005116d000e00580030002187c12380110b8a004c07984b720de003c44581cf000d004e0088001048e002c007800306a2187c00980af01e610ec01c88f280270004123801100ca003c00184a303661d9437580668023002c001861f001e247448080af01e610ec25b816d20de2242005c00300020c3c32c801680070004003802511a6091c32c8025020a155c013876b0e3e171401282fb0ba623346fd834d00c50006004800300ca001c000800f00ce004c00883951bea002a008c8ab0022228a009c067004a003c01d8279004a0d2c00b806504720d5444c82850b9a0164092400b86a20cea004c005000d000e00380250002234c004906f00061264012800f06a224042b8891d21620f9401f88708013003c480891d10aa00944698891004a04a41ad4003896e187c057801303720c747574001800e0004001902f09fe001401290b10012226446985cd072a1db4719885d0ada1584466851711950026858800f0012003c00588a7115601e444e400b8aae003c1a882911f0e1d946bd910b00cd002685888b7123a244476d86db0dba199409583e300d221c2001c4ff000a00942c3800f069a0dbc001805b0c8a002c00480750ab223aa004c55700860022005c87f11320074469400386de001401282d30c0e0a141a58002801321f4445812d0b9a39f2001c003112209cc03b4001804a00141a58009095a00042ee80190016420c0398614801700640048005004a161c2ee861f060a00ac322800f2162002c87b906700bd002e017800b01a602440a0400b801e07f41ab88d7001500be007804719c20d4401a402b801212b401740198012187c07a8009095a00042ee86128013001401285dd0c3e3fd483780191e7200241428047216201ec1698cd500560114309402b8212161c0078fb118c218ac07f81408013009400480190bba1c1c7fa85870c3e010416982df00550106007807d00820c14027809302a20652027c00f00e21c3c035804e80fb420c177407b804a0a140238077a1622fb200cc5dd1fea0b7430f80770bba3fd416880191f1501d645b88910c72234a01fc12d007d01ce32282ec80573e2c015404180d601041ab406b80d6003c020c007008201d2035c0070082055c039806a80eb0d8c02b407386c2015a020c007008219541b7909a80bf30140ea8bca8083195427a8357001e009430f86590bfe3fd402f804100e2028a02fc0e706de3bda02dc5dd0032184202ac0171d9e0292028c65500ad012e32c804a809b00940038655014a214a023c00710aa09e4033403d8472011a01bc065050500c603287e0804f01947f8400780be24dc0038025119d001e02f80271166001c49b402781060a4449a85cd1232016c09680751d25001e2f4861f00b6055c080829701e6111404180071c7e0c0c0db803106de41bc0398027007a05c425b8055009a421c2788e9b00a202c4378403180b6055c03f821b123200dc02d815700fe01d436d86c3216608d2003c0750c3e03cc2f4805b02ae246449a8659018a19243a78081069a00c4003405f80b62464252893506b2017c6d786370b4a021a02fc05b00be246403a835f1181017e03d87770cc624d448c805b094a36bc0328089126a019402f88830afa016c48c84a502ae019c040807d1d8e031202fc93500ca016c48c84a502ae017c1b088f11aaa15d403e80668113166c040407b80b62464252862d06b201ec09f80a0810f3b0c3328d7880fb24d42b28fb30b9a228202dc05b001e01f4042c4b10b9e431203ec05b001e01f404289390c9e005a042c05b088201f4327800f021a26d4054407d80b601f418186551ca101f6007805b1272018202dc00f123224d44868083087a239c02d8937093a35e4332876f00f9016e48c88e7121a10f427a805b1af219943b7893500fa020e75489348103189c49a407f80ce24d203ec0650c5101562f4805480f73b44123407580ca24d2038c0f121e500a632c802880070194001405980b2128c463888b039e2472036c3490005019e036800f00e221cc032806710ba0d7c4344071801e01b4439806510ca1d9c3bb866300ea21b2036c00f00da01c44324075872a065a038c86900ca01e442f406d8c3e003c036818b051e019c434806510da21742ab800506a204b4074885a80db009432c861f01e6005a032c341068a033a01ac35510fd00ce2fa8777067a3c046fa8d6c804b1f9c0128659050a0192012c033004a0d94142809906ca187c09b8145029603d401a403386ca0a142f490691fea3af40a1813b026e02f48598033001d00961b282850bd200948348ff51d7a050c09d8137017a42cc038800e804b019c01281a300da181c1b285e9060a026425b829f05e604ec09c807d02960ca2036c3651dc2428c09b90cc80d704cc11d40078cb2001a034c72b0d8609e4298852b07ca) (q (ReplayFast.packedGroup 4 0x340078da100120182007c04d10fd003632a803c801700140048655061e005a004c0650c2e009427a80050012002c45188c30b9a0e54148876d0ed61d9436186cd1af601bc44283731d6623cc21e875111f600b437d88f900ba218a005c4f511e90026002800b0ae200940328617069621a400688ab118e0d1c10d876d1a120022005c03107ca15c4002802500ca155c30b876d0eca1c8400b834b0cb200342ee8731001608e4759909100761264004821b1bae2192005c00b0336086c429400b90fe086442e4003800217a4001800909ea0dc4860800f0932232400888d31222002c448821d0da624bc2c081bd0db600147f988b680172474488843d0012002c2f4858900261c9413a40138ab202ec0de892e802313d4480400f86e213d462e906f0ad6240435d83df0ab2234c4888891125e187410e84c1076204f46408d610e161d1c39a840519b608fc2754003810a000a005c3df07c623da004c8eb00160024476400b800e000427a88d90016004486d87651af600944608005001e3fcc4404011804a23042e68005001f21ec3dc87b70491002e00585cd000a2272005ceb311b6436c3b2872121c62372004c00700120044007800b11d618b403283590026237c2e5803702fa0054470401386b223ac032800b094a05f400280528017) (ReplayFast.packedGroup 2 0x38001000621c2000c003001200043168655003e435c03680548007000c00080670c5a001432a805480130004316805080030014001800100c2000c01280090caa01540334009804a195402a88788007002400186551b42015a004c0091122002c001c009004a000a005c239003e0026002800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22186 : (runProg 6 (evenMask 217) (s22186,get4 s22186 0) p22186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h78 h86 h91 h96 h100 h106 h110 h112 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22186 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),Z6402,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1995,(R Z7246 u11 11),Z1995,Z1995⟩,Z3086⟩,⟨⟨(R u1 Z180 1),(R (R (R Z5251 u48 48) u102 102) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1205,(R Z6672 u64 64),Z1205,Z1205⟩,⟨(R Z2266 u42 42),Z7451,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3382⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z5736 u48 48) u112 112) u126 126),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1422 91),(R Z6905 u11 11),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2667,Z7679,Z2667,Z2667⟩,Z3651⟩,⟨⟨Z741,Z6078,Z741,Z741⟩,⟨(R u32 Z1614 32),(R Z7107 u74 74),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2843 117),(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4722 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),Z6469,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2029,(R (R Z7292 u11 11) u64 64),Z2029,Z2029⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z301,(R (R Z5359 u102 102) u120 120),Z301,Z301⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6746 u74 74),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2415,(R Z7488 u64 64),Z2415,Z2415⟩,Z3469⟩,⟨⟨(R u68 Z580 68),(R (R Z5837 u109 109) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,Z6953,Z1474,Z1474⟩,⟨(R (R Z2718 u100 100) u120 120),Z7735,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,Z3733⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6158 u74 74),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1718,(R (R Z7136 u64 64) u74 74),Z1718,Z1718⟩,(R u57 Z2918 57),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5039 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,Z6526,Z1137,Z1137⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7361 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3245⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5525 u48 48) u102 102) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R Z6805 u64 64),Z1325,Z1325⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7567,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3530⟩,⟨⟨(R Z651 u109 109),(R Z5859 u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1511 32),(R Z7008 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u117 Z2743 117),(R Z7807 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3806⟩,⟨⟨Z888,Z6262,Z888,Z888⟩,⟨(R Z1813 u100 100),(R Z7186 u11 11),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2944 121),(R (R Z4288 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5136 u86 86) u102 102) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1178,(R Z6568 u64 64),Z1178,Z1178⟩,⟨Z2221,Z7424,Z2221,Z2221⟩,Z3327⟩,⟨⟨(R u68 Z373 68),(R (R Z5682 u102 102) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1381 91),(R Z6883 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2611 u122 122),Z7643,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3613⟩,⟨⟨Z714,Z5994,Z714,Z714⟩,⟨(R u91 Z1590 91),(R Z7053 u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2760 53),Z3866⟩,⟨⟨(R u91 Z952 91),Z6338,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1877 53),(R Z7207 u11 11),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u121 Z3028 121),(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4668 u48 48) u112 112) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),Z6425,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2003,(R Z7255 u11 11),Z2003,Z2003⟩,Z3097⟩,⟨⟨(R u65 Z207 65),(R Z5281 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z6713 u74 74),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2284 106),(R Z7460 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3388⟩,⟨⟨Z532,(R (R Z5796 u48 48) u112 112),Z532,Z532⟩,⟨Z1435,(R Z6909 u11 11),Z1435,Z1435⟩,⟨Z2675,Z7688,Z2675,Z2675⟩,Z3684⟩,⟨⟨Z745,(R Z6106 u74 74),Z745,Z745⟩,⟨(R u32 Z1623 32),(R Z7112 u74 74),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2847 117),(R (R Z4093 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4930 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z6489 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2042,(R Z7306 u64 64),Z2042,Z2042⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z306,(R Z5388 u126 126),Z306,Z306⟩,⟨Z1288,(R Z6752 u11 11),Z1288,Z1288⟩,⟨Z2420,(R Z7511 u64 64),Z2420,Z2420⟩,Z3488⟩,⟨⟨(R u68 Z592 68),(R (R Z5842 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,(R Z6970 u64 64),Z1495,Z1495⟩,⟨(R u53 Z2725 53),Z7746,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩,⟨⟨Z811,(R Z6174 u11 11),Z811,Z811⟩,⟨(R Z1738 u42 42),(R (R Z7162 u64 64) u74 74),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u57 Z2926 57),(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5044,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,Z6534,Z1151,Z1151⟩,⟨(R u121 Z2125 121),(R Z7391 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3259⟩,⟨⟨(R u4 Z345 4),(R (R Z5564 u109 109) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z6828 u64 64),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7577 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5914,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u78 Z1532 78),(R Z7030 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2748 117),(R Z7832 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩,⟨⟨(R Z911 u86 86),Z6286,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1822 4),(R Z7191 u11 11),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2950 57),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R (R Z5165 u48 48) u86 86) u109 109) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z6602,Z1182,Z1182⟩,⟨Z2225,Z7429,Z2225,Z2225⟩,Z3341⟩,⟨⟨Z384,(R (R (R Z5690 u48 48) u102 102) u112 112),Z384,Z384⟩,⟨(R u91 Z1388 91),(R Z6889 u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2635,Z7647,Z2635,Z2635⟩,Z3619⟩,⟨⟨Z721,Z6018,Z721,Z721⟩,⟨Z1594,(R Z7066 u74 74),Z1594,Z1594⟩,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),Z3875⟩,⟨⟨Z966,(R Z6348 u64 64),Z966,Z966⟩,⟨(R u117 Z1909 117),(R Z7220 u11 11),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4594 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4672 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z6448 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2014,(R (R Z7264 u11 11) u64 64),Z2014,Z2014⟩,(R Z3101 u122 122)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5296 u48 48) u112 112) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R Z6730 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u46 46),(R Z7467 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3415⟩,⟨⟨Z546,(R (R (R Z5800 u48 48) u112 112) u126 126),Z546,Z546⟩,⟨Z1448,(R (R Z6916 u11 11) u64 64),Z1448,Z1448⟩,⟨Z2684,Z7699,Z2684,Z2684⟩,Z3691⟩,⟨⟨Z750,(R Z6122 u74 74),Z750,Z750⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z7117 u64 64) u74 74),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R Z2880 u64 64),(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4994 u102 102) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,Z6494,Z1090,Z1090⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z7337,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,Z3230⟩,⟨⟨Z323,(R (R Z5398 u48 48) u112 112),Z323,Z323⟩,⟨Z1305,Z6779,Z1305,Z1305⟩,⟨Z2446,Z7529,Z2446,Z2446⟩,Z3495⟩,⟨⟨(R Z620 u14 14),(R (R Z5846 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1499,Z6979,Z1499,Z1499⟩,⟨(R u53 Z2735 53),(R Z7762 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R Z6206 u11 11),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z7173 u11 11),Z1782,Z1782⟩,(R u121 Z2936 121),(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5064 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,Z6545,Z1161,Z1161⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7403,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨(R u4 Z352 4),(R (R Z5569 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1372 91),Z6842,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2576,Z7598,Z2576,Z2576⟩,Z3581⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5966,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1556 32),(R (R Z7039 u11 11) u74 74),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u117 Z2752 117),(R Z7852 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩,⟨⟨(R Z916 u86 86),Z6298,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1831 4),(R Z7195 u11 11),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z3000 57),(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R (R Z5176 u48 48) u86 86) u112 112) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1190 32),Z6622,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2235,Z7434,Z2235,Z2235⟩,Z3355⟩,⟨⟨(R u65 Z427 65),(R (R Z5698 u102 102) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),(R Z6894 u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2649,Z7655,Z2649,Z2649⟩,Z3635⟩,⟨⟨Z733,(R Z6034 u11 11),Z733,Z733⟩,⟨(R u91 Z1598 91),(R Z7073 u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u53 Z2809 53),Z3879⟩,⟨⟨(R u4 Z978 4),Z6361,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),(R Z7230 u11 11),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3052,(R Z4614 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z6456,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2025,(R (R Z7282 u11 11) u64 64),Z2025,Z2025⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z250 u14 14),(R (R Z5333 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),(R Z6734 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,Z7477,Z2401,Z2401⟩,Z3441⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z5819 u48 48) u109 109) u112 112) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,Z6938,Z1470,Z1470⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7717 u64 64),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3726⟩,⟨⟨Z755,(R Z6138 u74 74),Z755,Z755⟩,⟨(R u65 Z1698 65),(R (R Z7127 u64 64) u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2885 u64 64),(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5029 u48 48) u109 109) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z6509,Z1129,Z1129⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z7351,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,(R Z3235 u64 64)⟩,⟨⟨Z330,(R (R Z5402 u48 48) u112 112),Z330,Z330⟩,⟨Z1313,Z6787,Z1313,Z1313⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7545 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3501⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5850 u48 48) u112 112) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1504 32),(R Z6991 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u117 Z2739 117),Z7785,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3794⟩,⟨⟨Z877,Z6242,Z877,Z877⟩,⟨Z1790,(R Z7178 u11 11),Z1790,Z1790⟩,(R u121 Z2940 121),(R Z4267 u102 102)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5076 u86 86) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1174,Z6561,Z1174,Z1174⟩,⟨Z2210,Z7412,Z2210,Z2210⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1376 91),(R Z6862 u64 64),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2599,Z7638,Z2599,Z2599⟩,Z3593⟩,⟨⟨Z707,Z5982,Z707,Z707⟩,⟨(R u32 Z1563 32),(R (R Z7044 u11 11) u74 74),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u53 Z2756 53),Z3860⟩,⟨⟨(R Z941 u27 27),Z6310,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),(R Z7200 u11 11),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3011 57),(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5192 u86 86) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1197 32),Z6646,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2241,Z7442,Z2241,Z2241⟩,Z3375⟩,⟨⟨(R Z436 u74 74),(R (R Z5732 u48 48) u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u32 Z1406 32),(R (R Z6900 u64 64) u74 74),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2661,(R Z7666 u64 64),Z2661,Z2661⟩,Z3642⟩,⟨⟨Z737,Z6061,Z737,Z737⟩,⟨(R u32 Z1608 32),(R Z7087 u74 74),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2819 53),Z3883⟩,⟨⟨(R u4 Z986 4),Z6378,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1981,(R Z7236 u11 11),Z1981,Z1981⟩,(R Z3075 u64 64),(R (R Z4652 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4662 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),Z6409,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1998,(R (R Z7247 u11 11) u64 64),Z1998,Z1998⟩,Z3088⟩,⟨⟨(R u1 Z186 1),(R (R Z5254 u102 102) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z6708 u64 64),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7452 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3384⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5737 u48 48) u112 112),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1424 91),(R Z6906 u11 11),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2668,(R Z7681 u64 64),Z2668,Z2668⟩,Z3675⟩,⟨⟨Z742,Z6094,Z742,Z742⟩,⟨(R u32 Z1617 32),(R Z7108 u74 74),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2844 117),Z4080⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),Z6470,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z7301,Z2030,Z2030⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z302,(R (R Z5366 u48 48) u112 112),Z302,Z302⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6747 u64 64) u74 74),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2416,Z7502,Z2416,Z2416⟩,Z3470⟩,⟨⟨(R u68 Z581 68),(R (R Z5838 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R Z6958 u64 64),Z1476,Z1476⟩,⟨(R u53 Z2721 53),Z7739,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩,⟨⟨(R u78 Z785 78),(R Z6162 u74 74),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1724,(R (R Z7144 u64 64) u74 74),Z1724,Z1724⟩,(R u57 Z2920 57),(R (R Z4174 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5040 u48 48) u112 112) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1143,(R Z6530 u64 64),Z1143,Z1143⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7369 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3246⟩,⟨⟨(R u4 Z339 4),(R (R Z5535 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1336 u122 122),Z6812,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7568,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3531⟩,⟨⟨(R u78 Z681 78),Z5861,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1513 32),(R Z7015 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u117 Z2744 117),(R Z7817 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3808⟩,⟨⟨Z890,Z6266,Z890,Z890⟩,⟨(R Z1814 u100 100),(R (R Z7187 u11 11) u64 64),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u121 Z2945 121) u122 122),Z4290⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5141 u48 48) u86 86) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1179,Z6570,Z1179,Z1179⟩,⟨Z2222,Z7425,Z2222,Z2222⟩,Z3331⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5687 u48 48) u102 102) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1384 91),(R (R Z6884 u11 11) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2613,Z7644,Z2613,Z2613⟩,Z3614⟩,⟨⟨Z715,Z5998,Z715,Z715⟩,⟨(R u91 Z1591 91),(R Z7056 u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u53 Z2761 53),Z3868⟩,⟨⟨(R u91 Z954 91),Z6342,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1879 53),(R Z7209 u11 11),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4526 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4669 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z6426,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,(R (R Z7256 u11 11) u64 64),Z2008,Z2008⟩,Z3098⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5285 u48 48) u109 109) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6716,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2293 u100 100) u112 112),Z7461,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3390⟩,⟨⟨(R u91 Z535 91),(R (R Z5797 u48 48) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1436,(R Z6911 u11 11),Z1436,Z1436⟩,⟨Z2677,Z7691,Z2677,Z2677⟩,Z3686⟩,⟨⟨Z746,(R Z6110 u74 74),Z746,Z746⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7113 u74 74),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u117 Z2848 117),(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4945 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z6490 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,(R Z7331 u64 64),Z2046,Z2046⟩,(R Z3183 u46 46)⟩,⟨⟨Z317,(R (R (R Z5390 u48 48) u109 109) u112 112),Z317,Z317⟩,⟨Z1299,(R Z6753 u11 11),Z1299,Z1299⟩,⟨Z2421,Z7516,Z2421,Z2421⟩,Z3489⟩,⟨⟨Z599,(R (R (R Z5843 u48 48) u112 112) u120 120),Z599,Z599⟩,⟨Z1496,Z6972,Z1496,Z1496⟩,⟨(R u53 Z2728 53),(R Z7747 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z6186 u11 11),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R (R Z7166 u64 64) u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z2927 57),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5048,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,Z6537,Z1153,Z1153⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z7397 u64 64),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3260⟩,⟨⟨(R u4 Z346 4),(R (R Z5566 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6833,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7586,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z5954,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z7035 u64 64),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u117 Z2749 117),(R Z7836 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3829⟩,⟨⟨(R Z913 u86 86),(R Z6290 u64 64),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1825 4),(R Z7192 u11 11),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2951 57),Z4303⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1184 32),Z6606,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2228,Z7431,Z2228,Z2228⟩,Z3351⟩,⟨⟨Z387,(R (R (R (R Z5691 u48 48) u102 102) u112 112) u126 126),Z387,Z387⟩,⟨(R u91 Z1389 91),(R Z6890 u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2639,Z7649,Z2639,Z2639⟩,Z3620⟩,⟨⟨Z725,Z6022,Z725,Z725⟩,⟨Z1595,(R (R Z7067 u64 64) u74 74),Z1595,Z1595⟩,Z2806,Z3876⟩,⟨⟨Z970,Z6350,Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z7227 u11 11),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z3039 121),(R (R Z4596 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z6450,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2018,(R (R Z7271 u11 11) u64 64),Z2018,Z2018⟩,(R Z3102 u122 122)⟩,⟨⟨(R u65 Z219 65),(R (R Z5297 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1253 57),(R (R Z6731 u11 11) u74 74),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2319 u46 46),Z7472,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3417⟩,⟨⟨(R u4 Z557 4),(R (R Z5801 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z6917,Z1450,Z1450⟩,⟨Z2689,Z7703,Z2689,Z2689⟩,Z3692⟩,⟨⟨Z752,(R Z6126 u74 74),Z752,Z752⟩,⟨Z1659,(R Z7122 u74 74),Z1659,Z1659⟩,(R Z2881 u64 64),(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4995 u48 48) u102 102) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z6498,Z1093,Z1093⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7338,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R Z3232 u64 64)⟩,⟨⟨Z327,(R (R (R Z5399 u48 48) u112 112) u120 120),Z327,Z327⟩,⟨Z1308,Z6781,Z1308,Z1308⟩,⟨Z2447,(R Z7530 u64 64),Z2447,Z2447⟩,Z3496⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5847 u48 48) u112 112) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1500,(R Z6981 u64 64),Z1500,Z1500⟩,⟨(R u53 Z2736 53),(R Z7767 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩,⟨⟨(R u65 Z851 65),(R (R Z6230 u11 11) u64 64),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z7174 u11 11),Z1787,Z1787⟩,(R u121 Z2937 121),Z4250⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1163,Z6546,Z1163,Z1163⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z7405,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1373 91),Z6846,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2581,Z7599,Z2581,Z2581⟩,Z3586⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z5970,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1557 32),(R (R Z7041 u11 11) u74 74),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2753,Z3854⟩,⟨⟨Z917,Z6302,Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z7196 u11 11),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z3001 57),Z4398⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1191 32),(R Z6626 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2236,Z7435,Z2236,Z2236⟩,Z3357⟩,⟨⟨(R u65 Z428 65),(R (R Z5718 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R Z6895 u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2658,Z7657,Z2658,Z2658⟩,Z3637⟩,⟨⟨Z734,Z6046,Z734,Z734⟩,⟨Z1599,(R Z7074 u74 74),Z1599,Z1599⟩,(R u53 Z2810 53),Z3880⟩,⟨⟨(R u4 Z980 4),Z6362,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),(R Z7232 u11 11),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3072,(R (R (R Z4622 u48 48) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4714 u120 120) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z6457,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2026,(R (R Z7286 u11 11) u64 64),Z2026,Z2026⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z254 u14 14),Z5334,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1270 121),(R Z6736 u74 74),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2412,(R Z7478 u64 64),Z2412,Z2412⟩,Z3445⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5820 u48 48) u109 109) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,Z6940,Z1471,Z1471⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7722 u64 64),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3727⟩,⟨⟨Z756,(R Z6142 u74 74),Z756,Z756⟩,⟨(R u65 Z1700 65),(R Z7129 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2914 57),(R (R (R Z4162 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5036 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,Z6510,Z1130,Z1130⟩,⟨Z2083,(R Z7352 u64 64),Z2083,Z2083⟩,Z3237⟩,⟨⟨Z332,(R Z5406 u126 126),Z332,Z332⟩,⟨Z1315,Z6791,Z1315,Z1315⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7556 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3505⟩,⟨⟨(R u78 Z633 78),(R (R Z5851 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1505,Z6999,Z1505,Z1505⟩,⟨(R u117 Z2740 117),(R Z7786 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3800⟩,⟨⟨Z882,Z6246,Z882,Z882⟩,⟨Z1802,(R Z7179 u11 11),Z1802,Z1802⟩,(R u121 Z2941 121),Z4278⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z5081 u48 48) u86 86) u112 112),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1175,Z6562,Z1175,Z1175⟩,⟨Z2216,Z7417,Z2216,Z2216⟩,Z3319⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1377 91),(R Z6873 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2602,Z7640,Z2602,Z2602⟩,Z3594⟩,⟨⟨Z708,Z5986,Z708,Z708⟩,⟨Z1567,(R (R Z7045 u11 11) u74 74),Z1567,Z1567⟩,(R u53 Z2757 53),Z3861⟩,⟨⟨(R Z942 u27 27),Z6314,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1838 4),(R (R Z7201 u11 11) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3013 57),(R (R (R Z4486 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z5196 u102 102),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1198,Z6662,Z1198,Z1198⟩,⟨Z2242,(R Z7443 u64 64),Z2242,Z2242⟩,Z3376⟩,⟨⟨(R Z461 u14 14),(R (R Z5733 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1407 32),(R Z6901 u11 11),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2663,(R Z7672 u64 64),Z2663,Z2663⟩,Z3644⟩,⟨⟨Z738,Z6070,Z738,Z738⟩,⟨(R u32 Z1609 32),(R Z7089 u74 74),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2820 53),Z3884⟩,⟨⟨(R u4 Z987 4),Z6394,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,(R (R Z7237 u11 11) u64 64),Z1982,Z1982⟩,Z3083,(R (R Z4654 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4664 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),Z6418,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2000,(R Z7248 u11 11),Z2000,Z2000⟩,Z3095⟩,⟨⟨(R u65 Z202 65),(R (R Z5261 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z6710 u64 64),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2271 106),Z7455,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3385⟩,⟨⟨(R u91 Z529 91),(R Z5743 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1429 91),(R Z6907 u11 11),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2671,(R Z7686 u64 64),Z2671,Z2671⟩,Z3682⟩,⟨⟨Z743,(R Z6098 u64 64),Z743,Z743⟩,⟨(R u32 Z1618 32),(R Z7109 u74 74),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2845 117),Z4088⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4730 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),Z6471,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2033,Z7302,Z2033,Z2033⟩,(R Z3180 u64 64)⟩,⟨⟨Z303,(R Z5371 u126 126),Z303,Z303⟩,⟨(R u121 Z1279 121),(R Z6749 u11 11),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2417,Z7506,Z2417,Z2417⟩,Z3471⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,Z6964,Z1479,Z1479⟩,⟨(R u53 Z2722 53),(R Z7740 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩,⟨⟨(R u78 Z786 78),(R (R Z6166 u64 64) u74 74),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1734 u42 42),(R (R Z7151 u64 64) u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z2921 57),(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5041 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,(R Z6532 u64 64),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7376 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3247⟩,⟨⟨(R u4 Z340 4),(R (R Z5552 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6819,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7573,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3538⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5865 u120 120),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1515 32),(R Z7021 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u117 Z2745 117),(R Z7822 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩,⟨⟨Z899,Z6270,Z899,Z899⟩,⟨(R Z1815 u100 100),(R Z7189 u11 11),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2947 57),Z4291⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1180,Z6577,Z1180,Z1180⟩,⟨Z2223,Z7426,Z2223,Z2223⟩,Z3337⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5688 u48 48) u102 102) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1386 91),(R Z6885 u74 74),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2623,Z7645,Z2623,Z2623⟩,Z3615⟩,⟨⟨Z719,Z6002,Z719,Z719⟩,⟨(R u91 Z1592 91),(R Z7059 u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2762 53),Z3873⟩,⟨⟨(R u91 Z958 91),Z6344,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1885 53),(R Z7213 u11 11),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z3036 121),(R (R Z4528 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4670 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z6442,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,(R Z7259 u11 11),Z2010,Z2010⟩,(R Z3099 u122 122)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z6719,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2310,Z7462,Z2310,Z2310⟩,Z3412⟩,⟨⟨(R u91 Z538 91),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1446 u96 96),(R Z6914 u11 11),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2678,Z7695,Z2678,Z2678⟩,Z3689⟩,⟨⟨Z748,(R Z6114 u74 74),Z748,Z748⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z7115 u74 74),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2875,(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4946,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R Z6492 u64 64),Z1087,Z1087⟩,⟨(R Z2052 u48 48),Z7332,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3211⟩,⟨⟨Z321,(R (R Z5395 u109 109) u126 126),Z321,Z321⟩,⟨Z1300,(R Z6762 u11 11),Z1300,Z1300⟩,⟨Z2444,Z7520,Z2444,Z2444⟩,Z3491⟩,⟨⟨Z615,(R (R Z5844 u48 48) u112 112),Z615,Z615⟩,⟨Z1497,Z6973,Z1497,Z1497⟩,⟨(R u53 Z2729 53),(R Z7753 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z6193 u11 11),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7171 u64 64) u74 74),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z2928 57),(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5053 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,Z6538,Z1158,Z1158⟩,⟨(R u106 Z2164 106),Z7400,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3263⟩,⟨⟨(R u4 Z347 4),(R (R Z5567 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1368 91),Z6837,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩,⟨⟨(R u78 Z692 78),(R Z5958 u74 74),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R Z7036 u64 64),Z1553,Z1553⟩,⟨(R u117 Z2750 117),(R Z7841 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩,⟨⟨Z914,(R Z6292 u64 64),Z914,Z914⟩,⟨(R u4 Z1827 4),(R Z7193 u11 11),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2953 57),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1186,Z6610,Z1186,Z1186⟩,⟨Z2230,Z7432,Z2230,Z2230⟩,Z3352⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5692 u48 48) u102 102) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1390 91),(R Z6892 u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2647,Z7650,Z2647,Z2647⟩,Z3632⟩,⟨⟨Z729,(R Z6026 u64 64),Z729,Z729⟩,⟨(R u91 Z1596 91),(R Z7070 u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2807 53),Z3877⟩,⟨⟨(R u4 Z973 4),Z6354,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,(R Z7228 u11 11),Z1931,Z1931⟩,(R u121 (R u91 Z3040 91) 121),Z4598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4678 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,Z6453,Z1018,Z1018⟩,⟨Z2021,(R Z7275 u11 11),Z2021,Z2021⟩,(R Z3104 u122 122)⟩,⟨⟨Z225,(R (R Z5308 u120 120) u126 126),Z225,Z225⟩,⟨(R u57 Z1254 57),(R Z6732 u74 74),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2320 u46 46),(R Z7473 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3418⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5817 u48 48) u109 109) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1453,(R Z6931 u64 64),Z1453,Z1453⟩,⟨Z2690,(R Z7704 u64 64),Z2690,Z2690⟩,Z3719⟩,⟨⟨Z753,(R Z6129 u74 74),Z753,Z753⟩,⟨(R u1 Z1663 1),(R Z7123 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2883 u64 64),(R Z4122 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z5005 u48 48) u112 112),Z35,Z35⟩,⟨Z1098,Z6502,Z1098,Z1098⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z7342 u64 64),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R Z3233 u64 64)⟩,⟨⟨Z328,(R (R Z5400 u48 48) u112 112),Z328,Z328⟩,⟨Z1310,Z6782,Z1310,Z1310⟩,⟨(R (R Z2448 u109 109) u112 112),Z7533,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3498⟩,⟨⟨(R u78 Z627 78),(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1501 32),Z6986,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u117 Z2737 117),(R Z7768 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3786⟩,⟨⟨Z859,(R (R Z6232 u11 11) u64 64),Z859,Z859⟩,⟨Z1788,(R Z7176 u11 11),Z1788,Z1788⟩,(R u121 Z2938 121),Z4258⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5071 u86 86) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1164,Z6549,Z1164,Z1164⟩,⟨Z2189,Z7409,Z2189,Z2189⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩,⟨⟨(R u68 Z361 68),(R (R Z5571 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1374 91),(R Z6847 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2582,Z7633,Z2582,Z2582⟩,Z3589⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5974,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u32 Z1561 32),(R (R Z7042 u11 11) u74 74),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u53 Z2754 53),Z3858⟩,⟨⟨(R Z938 u27 27),Z6306,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),(R Z7197 u11 11),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z3002 57),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5188 u86 86) u120 120) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1195,(R Z6628 u64 64),Z1195,Z1195⟩,⟨Z2238,Z7438,Z2238,Z2238⟩,Z3359⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5725 u48 48) u109 109) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R Z6896 u74 74),Z1394,Z1394⟩,⟨Z2659,(R Z7659 u64 64),Z2659,Z2659⟩,Z3639⟩,⟨⟨Z735,Z6050,Z735,Z735⟩,⟨(R Z1603 u96 96),(R Z7076 u74 74),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2817 53),Z3881⟩,⟨⟨(R u4 Z982 4),Z6370,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),(R Z7233 u11 11),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z3073 u64 64),(R (R (R Z4624 u48 48) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4718 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z6462,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2027,(R Z7290 u11 11),Z2027,Z2027⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R (R (R Z5356 u48 48) u102 102) u112 112),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R u121 Z1271 121),(R Z6740 u74 74),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,(R Z7482 u64 64),Z2413,Z2413⟩,Z3446⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z5821 u48 48) u109 109) u112 112) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,Z6944,Z1472,Z1472⟩,⟨(R Z2716 u100 100),(R Z7731 u64 64),(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z3729⟩,⟨⟨Z757,(R Z6145 u74 74),Z757,Z757⟩,⟨Z1706,(R Z7131 u74 74),Z1706,Z1706⟩,(R u57 Z2916 57),(R (R (R Z4164 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5037 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,Z6512,Z1132,Z1132⟩,⟨(R u57 Z2095 57),Z7356,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3243⟩,⟨⟨Z333,(R Z5410 u126 126),Z333,Z333⟩,⟨Z1316,(R Z6792 u64 64),Z1316,Z1316⟩,⟨(R Z2452 u112 112),(R Z7560 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3506⟩,⟨⟨Z637,(R (R (R Z5852 u48 48) u112 112) u126 126),Z637,Z637⟩,⟨Z1507,(R Z7000 u64 64),Z1507,Z1507⟩,⟨(R u117 Z2741 117),(R Z7795 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩,⟨⟨Z885,Z6250,Z885,Z885⟩,⟨Z1803,(R Z7182 u11 11),Z1803,Z1803⟩,(R u121 Z2942 121),(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1176,(R Z6565 u64 64),Z1176,Z1176⟩,⟨Z2219,(R Z7422 u64 64),Z2219,Z2219⟩,Z3321⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z5680 u48 48) u102 102) u109 109) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1378 91),(R Z6877 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2607 u122 122),Z7641,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3595⟩,⟨⟨Z709,Z5989,Z709,Z709⟩,⟨Z1568,(R (R Z7048 u11 11) u74 74),Z1568,Z1568⟩,(R u53 Z2758 53),Z3862⟩,⟨⟨(R Z943 u27 27),Z6318,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1871,(R Z7204 u11 11),Z1871,Z1871⟩,(R u121 Z3026 121),(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z5201 u48 48) u112 112),Z175,Z175⟩,⟨(R u32 Z1200 32),Z6666,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7444,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3378⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5734 u48 48) u112 112) u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1412 32),(R Z6902 u11 11),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2665,Z7675,Z2665,Z2665⟩,Z3647⟩,⟨⟨Z739,Z6074,Z739,Z739⟩,⟨(R u32 Z1611 32),(R Z7093 u74 74),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2821 53),Z3885⟩,⟨⟨(R u4 Z989 4),(R Z6398 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R Z7240 u11 11),Z1984,Z1984⟩,Z3084,(R (R Z4656 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4666 u48 48) u112 112) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),Z6422,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2001,(R Z7251 u11 11),Z2001,Z2001⟩,Z3096⟩,⟨⟨(R u65 Z206 65),(R (R Z5278 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z6712 u64 64),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2272 106),Z7459,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3386⟩,⟨⟨(R u91 Z531 91),(R (R (R Z5789 u48 48) u109 109) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1430 91),(R Z6908 u11 11),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2673,(R Z7687 u64 64),Z2673,Z2673⟩,Z3683⟩,⟨⟨Z744,(R Z6100 u64 64),Z744,Z744⟩,⟨(R u32 Z1620 32),(R Z7110 u74 74),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u117 Z2846 117),(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4914 u48 48) u86 86) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z6486,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2040,Z7305,Z2040,Z2040⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z304,(R (R Z5383 u48 48) u112 112),Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z6750 u11 11),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2418,Z7510,Z2418,Z2418⟩,Z3472⟩,⟨⟨(R u68 Z590 68),(R (R Z5840 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z6965,Z1485,Z1485⟩,⟨(R u53 Z2724 53),Z7742,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z6168 u64 64) u74 74),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1736 u42 42),(R Z7158 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z2922 57),(R (R Z4182 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5042,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1150,Z6533,Z1150,Z1150⟩,⟨(R u121 Z2123 121),(R Z7387 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3258⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5559 u48 48) u109 109) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6823,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7576,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩,⟨⟨(R u78 Z686 78),Z5867,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1518,(R Z7026 u64 64),Z1518,Z1518⟩,⟨(R u117 Z2747 117),(R Z7831 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩,⟨⟨Z905,Z6282,Z905,Z905⟩,⟨(R Z1816 u100 100),(R Z7190 u11 11),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z2948 57),Z4294⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5161 u86 86) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1181,(R Z6597 u64 64),Z1181,Z1181⟩,⟨Z2224,Z7428,Z2224,Z2224⟩,Z3339⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z5689 u48 48) u102 102) u112 112) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1387 91),(R Z6886 u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2634,Z7646,Z2634,Z2634⟩,Z3617⟩,⟨⟨Z720,Z6006,Z720,Z720⟩,⟨Z1593,(R Z7062 u74 74),Z1593,Z1593⟩,(R u53 Z2763 53),Z3874⟩,⟨⟨(R u91 Z961 91),(R Z6346 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1891 53),(R Z7216 u11 11),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z3037 121),(R Z4592 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4671 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z6446 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2012,(R Z7263 u11 11),Z2012,Z2012⟩,(R Z3100 u122 122)⟩,⟨⟨(R u65 Z214 65),(R (R Z5295 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,Z6725,Z1235,Z1235⟩,⟨(R Z2316 u46 46),Z7466,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3413⟩,⟨⟨Z541,(R (R Z5799 u48 48) u112 112),Z541,Z541⟩,⟨Z1447,(R Z6915 u11 11),Z1447,Z1447⟩,⟨Z2680,(R Z7696 u64 64),Z2680,Z2680⟩,Z3690⟩,⟨⟨Z749,(R Z6118 u74 74),Z749,Z749⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7116 u74 74),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2878,(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4972 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z6493,Z1088,Z1088⟩,⟨(R Z2055 u48 48),Z7333,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3228⟩,⟨⟨Z322,(R (R Z5397 u48 48) u112 112),Z322,Z322⟩,⟨Z1302,(R Z6778 u64 64),Z1302,Z1302⟩,⟨Z2445,Z7525,Z2445,Z2445⟩,Z3493⟩,⟨⟨Z618,(R (R (R Z5845 u48 48) u112 112) u126 126),Z618,Z618⟩,⟨Z1498,Z6976,Z1498,Z1498⟩,⟨(R u53 Z2732 53),(R Z7758 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),(R Z6202 u11 11),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z7172 u64 64) u74 74),Z1765,Z1765⟩,(R u57 Z2929 57),Z4243⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5061 u86 86) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,Z6541,Z1160,Z1160⟩,⟨(R u110 (R u106 Z2167 106) 110),Z7401,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,(R (R (R Z3311 u112 112) u120 120) u126 126)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1370 91),(R Z6838 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2560,(R Z7596 u64 64),Z2560,Z2560⟩,Z3568⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5962 u11 11),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1555 32),(R (R Z7038 u11 11) u74 74),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u117 Z2751 117),(R Z7847 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩,⟨⟨(R Z915 u86 86),Z6294,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1828 4),(R Z7194 u11 11),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2955 57),(R (R Z4394 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1187 32),Z6618,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2233,(R Z7433 u64 64),Z2233,Z2233⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R (R Z5696 u102 102) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R Z6893 u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2648,(R Z7651 u64 64),Z2648,Z2648⟩,Z3633⟩,⟨⟨Z732,(R Z6028 u64 64),Z732,Z732⟩,⟨(R u91 Z1597 91),(R Z7071 u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2808 53),Z3878⟩,⟨⟨(R u4 Z976 4),Z6358,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z7229 u11 11),Z1937,Z1937⟩,(R u121 (R u91 Z3041 91) 121),(R Z4606 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4686 u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z6454,Z1023,Z1023⟩,⟨Z2024,(R Z7280 u11 11),Z2024,Z2024⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z249 u14 14),(R Z5309 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6733 u74 74),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2321,Z7474,Z2321,Z2321⟩,Z3420⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5818 u48 48) u109 109) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z6934,Z1469,Z1469⟩,⟨Z2694,(R Z7711 u64 64),Z2694,Z2694⟩,Z3725⟩,⟨⟨Z754,(R Z6130 u74 74),Z754,Z754⟩,⟨(R u65 Z1689 65),(R Z7126 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2884 u64 64),(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5022 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z6506,Z1100,Z1100⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7347,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R Z3234 u64 64)⟩,⟨⟨Z329,(R (R (R Z5401 u48 48) u112 112) u126 126),Z329,Z329⟩,⟨Z1311,Z6785,Z1311,Z1311⟩,⟨(R (R Z2449 u109 109) u112 112),Z7536,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3500⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1502 32),Z6990,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u117 Z2738 117),Z7776,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3789⟩,⟨⟨Z864,Z6238,Z864,Z864⟩,⟨Z1789,(R Z7177 u11 11),Z1789,Z1789⟩,(R u121 Z2939 121),(R Z4265 u102 102)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5074 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1172,Z6558,Z1172,Z1172⟩,⟨Z2194,(R Z7410 u64 64),Z2194,Z2194⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z365 68),(R Z5583 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),Z6850,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2598,Z7634,Z2598,Z2598⟩,Z3591⟩,⟨⟨Z705,Z5978,Z705,Z705⟩,⟨(R u32 Z1562 32),(R (R Z7043 u11 11) u74 74),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2755 53),Z3859⟩,⟨⟨Z940,Z6309,Z940,Z940⟩,⟨(R u4 Z1836 4),(R Z7199 u11 11),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z3010 57),Z4410⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5189 u86 86) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1196 32),Z6630,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2239,Z7439,Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u65 Z431 65),(R (R Z5730 u109 109) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1405 32),(R Z6899 u74 74),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2660,Z7665,Z2660,Z2660⟩,Z3641⟩,⟨⟨Z736,Z6054,Z736,Z736⟩,⟨(R u32 Z1607 32),(R (R Z7081 u64 64) u74 74),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2818 53),Z3882⟩,⟨⟨(R u4 Z984 4),Z6377,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R Z7235 u11 11),Z1977,Z1977⟩,(R Z3074 u64 64),(R (R Z4650 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4720 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),Z6466,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2028,(R (R Z7291 u11 11) u64 64),Z2028,Z2028⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z281,(R Z5357 u102 102),Z281,Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6742 u74 74),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2414,(R Z7487 u64 64),Z2414,Z2414⟩,Z3462⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5822 u48 48) u109 109) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R Z6945 u64 64),Z1473,Z1473⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z7732 u64 64),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,Z3732⟩,⟨⟨Z758,(R Z6146 u74 74),Z758,Z758⟩,⟨Z1712,(R Z7135 u74 74),Z1712,Z1712⟩,(R u57 Z2917 57),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z6522,Z1135,Z1135⟩,⟨(R u57 Z2102 57),Z7360,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3244⟩,⟨⟨Z334,(R Z5414 u120 120),Z334,Z334⟩,⟨Z1319,Z6800,Z1319,Z1319⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7566 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3527⟩,⟨⟨Z639,Z5856,Z639,Z639⟩,⟨Z1509,Z7003,Z1509,Z1509⟩,⟨(R u117 Z2742 117),(R Z7802 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩,⟨⟨Z887,Z6253,Z887,Z887⟩,⟨Z1808,(R Z7185 u11 11),Z1808,Z1808⟩,(R u121 Z2943 121),(R (R Z4287 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z5131 u48 48) u86 86) u102 102) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1177,(R Z6566 u64 64),Z1177,Z1177⟩,⟨Z2220,Z7423,Z2220,Z2220⟩,Z3323⟩,⟨⟨(R u68 Z372 68),(R (R Z5681 u102 102) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1379 91),(R Z6882 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2610 u122 122),(R Z7642 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3596⟩,⟨⟨Z713,Z5990,Z713,Z713⟩,⟨Z1569,(R (R (R Z7052 u11 11) u64 64) u74 74),Z1569,Z1569⟩,(R u53 Z2759 53),Z3864⟩,⟨⟨(R u91 Z948 91),Z6326,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1874 53),(R Z7205 u11 11),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z3027 121),Z4520⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5228 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1202 32),(R Z6670 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2265 u42 42) u48 48),Z7447,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3380⟩,⟨⟨(R Z464 u42 42),(R (R Z5735 u48 48) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1418 u27 27),(R Z6904 u11 11),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2666,(R Z7677 u64 64),Z2666,Z2666⟩,Z3649⟩,⟨⟨Z740,Z6077,Z740,Z740⟩,⟨(R u32 Z1612 32),(R (R Z7094 u64 64) u74 74),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2822 53),(R Z3903 u86 86)⟩,⟨⟨(R u4 Z990 4),(R Z6400 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,(R Z7242 u11 11),Z1986,Z1986⟩,Z3085,(R (R (R Z4658 u48 48) u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22186 ok22186)
