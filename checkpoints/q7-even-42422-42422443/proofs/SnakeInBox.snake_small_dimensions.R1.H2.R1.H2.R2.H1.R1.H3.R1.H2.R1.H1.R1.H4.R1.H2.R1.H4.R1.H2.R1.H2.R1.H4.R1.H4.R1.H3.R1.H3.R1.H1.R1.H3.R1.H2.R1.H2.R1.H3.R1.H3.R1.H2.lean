import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s34022 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 102266661453876) (lf 12416524453) (lf 12416524453)) (node (lf 963883583378350214) (lf 855771899526119436) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906709669) (lf 6936804522011184791584) (lf 15906709669) (lf 15906709669))) (node (node (lf 7379454317793767374980) (lf 3318163) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 139654620758136) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 8560009904213916385294) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941709) (lf 855787295105056816) (lf 1941709) (lf 1941709))) (node (node (lf 3422724115) (lf 13825531982) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 9298276001523035996206) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 855785094202720276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 990906279982235728) (lf 7852433461) (lf 7852433461))) (node (node (lf 119859250946186) (lf 1144013270459334708) (lf 119859250946186) (lf 119859250946186)) (node (lf 1548349) (lf 9371927891819419615318) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 1044939577221775382) (lf 120410684874907) (lf 120410684874907)) (lf 2089087))) (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 12483084346) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 855787292689137676) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 999903581619077152) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 918828888829296684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 7674674275065304383502) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 8117504237917893689392) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182981044251920580612) (lf 16107044869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16577454265) (lf 918836585410691130) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415303) (lf 8191327227616722354196) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 8117540278809540624454) (lf 2089207) (lf 2089207))) (node (node (lf 270361) (lf 981897977390645326) (lf 270361) (lf 270361)) (node (lf 1135011022429913260) (lf 936830092997951508) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 138553297944780) (lf 7674566195271317061658) (lf 138553297944780) (lf 138553297944780)) (lf 2089201))) (node (node (node (lf 1613957) (lf 3293511) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 119860592590926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 8191020979543525720078) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 855780697229885476) (lf 893027) (lf 893027))) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833321) (lf 9298140892434703007788) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901283135817486237712) (lf 8117459183229922230286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177961) (lf 999903583229689912) (lf 16175177961) (lf 16175177961))) (node (node (lf 963853893275631750) (lf 783720902088310828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639465) (lf 1135019264605585484) (lf 3825639465) (lf 3825639465)) (node (lf 66526426882133) (lf 855771900197208086) (lf 66526426882133) (lf 66526426882133)) (lf 16712114409)) (node (node (lf 99517413499043) (lf 136348368306278) (lf 99517413499043) (lf 99517413499043)) (node (lf 175925618933792) (lf 999895880944042032) (lf 175925618933792) (lf 175925618933792)) (node (lf 14967038159) (lf 855785094605373466) (lf 14967038159) (lf 14967038159)) (lf 3293449))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 6936669404126758780942) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 855785095410679846) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 9298077843139431333934) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 8191048004439824875540) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 999903583498125372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 10805780629) (lf 10805780629)) (node (lf 11585104750433446281258) (lf 9150566958536455831630) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52233044189211) (lf 855785094336938006) (lf 52233044189211) (lf 52233044189211)) (lf 2056411)) (node (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 13490495683) (lf 7231790286609372577804) (lf 13490495683) (lf 13490495683)) (node (lf 1826977) (lf 855774099891585056) (lf 1826977) (lf 1826977)) (lf 3277079)))) (node (node (node (node (lf 548871) (lf 3277107) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 117659824472116) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 7674593209172499939340) (lf 5436416071) (lf 5436416071)) (node (lf 15906414757) (lf 8117396142730743578656) (lf 15906414757) (lf 15906414757))) (node (node (lf 5033271307) (lf 3424615) (lf 5033271307) (lf 5033271307)) (node (lf 105015240155279) (lf 7895990184446622285868) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364581849158054887438) (lf 6936723447322287325198) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906480301) (lf 7969840213335401267248) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 1106004) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 837768493582991412) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8191183112428646236180) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 999920076306759772) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214780943) (lf 102261426962437) (lf 2214780943) (lf 2214780943)) (node (lf 33539064504365) (lf 9298276023513268551766) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 8191246163922941165590) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1720444884832075870))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 139650460008506) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 936853185493598220) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 7674737335355692335136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 7896134299634698403884) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 855787292823355406) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 855787295641927736) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 16643981317) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819259543) (lf 8043744288718243676218) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631447) (lf 6789095455934860443670) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 8117540284307098763344) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2886000675) (lf 117656670355540) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 138001461231642) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 8560009910810986151962) (lf 6376087639) (lf 6376087639)) (lf 2040049))) (node (node (node (lf 319495) (lf 3457359) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 138552290541646) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504331) (lf 6493929531958414721038) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 8560081973902582349860) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 3441021) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8855234388183685070992) (lf 9298239971626505338924) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 8191327224318187470862) (lf 14027448525) (lf 14027448525)) (node (lf 16175145137) (lf 8117450199120411656248) (lf 16175145137) (lf 16175145137))) (node (node (lf 3825410071) (lf 918828887084204039) (lf 3825410071) (lf 3825410071)) (node (lf 8120639513) (lf 1135019264605732940) (lf 8120639513) (lf 8120639513)) (node (lf 12691760790363645214744) (lf 8117288050842128351254) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 136905641107641)) (node (node (lf 12148088997) (lf 1135043454465704056) (lf 12148088997) (lf 12148088997)) (node (lf 13624713411) (lf 990895278759051324) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 7674692296060883664922) (lf 140202699612375) (lf 140202699612375)) (lf 3244301))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 131956025983066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 7969687072256372719630) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126030764565676202) (lf 8117414160427787976742) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10805715087) (lf 11678048302) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 9150512897748741242926) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 7969714097152671875092) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 8191237177614407335996) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 927837189676056622) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559987) (lf 9298239990318203011150) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357895706) (lf 8560117995003019984918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14020088513050675347548)) (node (node (lf 7046766631) (lf 98967723868206) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 5903633720499123699724) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 7674593220167616217120) (lf 1810641) (lf 1810641)) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3309881) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 136351522422836) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 7674638245168773726220) (lf 5973286981) (lf 5973286981)) (node (lf 129757942939812) (lf 7231970441589584003104) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 9371729710346070769708) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945543) (lf 6936768483318561112078) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211023) (lf 972881984928546864) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1080962874132299828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 8117414150532183326740) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 8191291225207982391364) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375563287) (lf 1144016568860000314) (lf 6375563287) (lf 6375563287)) (node (lf 8389107765) (lf 9298239996915272777818) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605909) (lf 8191327228716233981974) (lf 68725718605909) (lf 68725718605909)) (lf 17114783935))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898317) (lf 119860458373196) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 8191327223218675843084) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605859799080) (lf 8560226086891635212320) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 918813498284261508) (lf 3539315) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719377) (lf 9371873825534146887724) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 936853185627815950) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8117414170323392626744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (node (lf 16577257623) (lf 1135009369001082938) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 7674539171474529533974) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 8560289163674697580624) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013838499) (lf 138547391594580) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 936839988602601510) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364418639) (lf 6789194537325686030362) (lf 69825364418639) (lf 69825364418639)) (lf 3416479))) (node (node (node (lf 1368199) (lf 3293521) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 835668) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 7305586271203111387150) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 999903581887512612) (lf 811083) (lf 811083))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8043591159733843034158) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 5903633724897170210836) (lf 14027448465) (lf 14027448465)) (node (lf 958547) (lf 8191291218610912624696) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 981879285692973100) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 1135020364117213262) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 8191093041535610290198) (lf 16711885015) (lf 16711885015)) (lf 136904835801273)) (node (node (lf 10846892702916925472774) (lf 98967589650476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161633475) (lf 5534662810227242549260) (lf 14161633475) (lf 14161633475)) (node (lf 14967087321) (lf 936853186433122330) (lf 14967087321) (lf 14967087321)) (lf 3178773))) (node (node (node (lf 1384581) (lf 3440987) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 16107044966) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 6789122473134578204686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 8191246172719034187814) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 12482723845) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 8855401021365870575662) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 8191102047635353419796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 8117504244514963456060) (lf 1728691) (lf 1728691))) (node (node (lf 3959644179) (lf 1116988374025961518) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 1117024657037197396) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350219) (lf 7969840199041750106134) (lf 122610379350219) (lf 122610379350219)) (lf 114852565098911132447113276)) (node (node (lf 3825606697) (lf 11677630510) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 7674521151578461880332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14564335777) (lf 8560036935707285307424) (lf 14564335777) (lf 14564335777)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 113262180548666) (lf 3959775267) (lf 3959775267)) (node (lf 7047159881) (lf 7231952416195958210572) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 8191201133424225517600) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3539307) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 837764095536480300) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 8560081961807954444302) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 7674728336952530599984) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 835589) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 9150566944242804670516) (lf 12819308723) (lf 12819308723)) (node (lf 119311441748167) (lf 1044939577087557652) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 8191345268403510935620) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288081172622163982) (lf 1117004866700378188) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 139100906021045) (lf 9298276037806919712880) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853197) (lf 6789122479731647971354) (lf 14832853197) (lf 14832853197)) (lf 9408965512754617893054))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 138552156323916) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 5903624714399380570126) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 8191345248612301635616) (lf 16712016073) (lf 16712016073))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 7583703081) (lf 9371909854331165917228) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 1044939576684904462) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 891817192172601400) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893331) (lf 17046683653) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675349635222) (lf 927853680270098508) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 6125039690877872898070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130745)) (node (node (lf 10773096719422698307588) (lf 1117012562409111557) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 3825606689) (lf 104465416609840) (lf 3825606689) (lf 3825606689)) (node (lf 12913288357382577635406) (lf 7969786158045244817434) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3178761))) (node (node (node (lf 598033) (lf 3424597) (lf 598033) (lf 598033)) (node (lf 130304812884133) (lf 17046683732) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458639373) (lf 8191029986742780477454) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 6936768496512700645414) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 3473791) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 9297996778346138517550) (lf 1482931) (lf 1482931)) (node (lf 16174948553) (lf 8117243013746342936596) (lf 16174948553) (lf 16174948553)) (node (lf 974899) (lf 882809993186279484) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 1135001673023848492) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 8855401038958056620110) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711884953) (lf 855780696290361366) (lf 16711884953) (lf 16711884953)) (lf 1007707)) (node (node (lf 11342766243) (lf 11543412780) (lf 11342766243) (lf 11342766243)) (node (lf 97926090784102505085681668) (lf 855762003921321996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827033) (lf 8191291202118238208026) (lf 1827033) (lf 1827033)) (lf 3293461))) (node (node (node (lf 1646737) (lf 3195229) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013457934) (lf 136355548954736) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854109071898083468) (lf 7674566188674247294990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974509) (lf 7674674293757002055728) (lf 1974509) (lf 1974509))) (node (node (lf 14027202705) (lf 13691297868) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 8855419035764380090414) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076821) (lf 7674638249566820237332) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 8560262131081817030716) (lf 8121131093) (lf 8121131093))) (node (node (lf 120409073868939) (lf 98964972666932) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 981902373356781654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 936853186164686870) (lf 121510733373595) (lf 121510733373595)) (lf 16980484317)) (node (node (lf 11879653543) (lf 131953073193006) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 5903651734897633214476) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 7674638256163890004000) (lf 843875) (lf 843875)) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 112162266251316) (lf 15637749925) (lf 15637749925)) (node (lf 963883583311200390) (lf 8191075021639542636556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580613) (lf 855785095008026656) (lf 16443580613) (lf 16443580613))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 139654889193596) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 6936714440123032567822) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941677) (lf 7231970450385677025328) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 688133) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 9372062977818008420398) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 7231952420594004721684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040053) (lf 999913479236993104) (lf 2040053) (lf 2040053))) (node (node (lf 2214813719) (lf 918836587491065914) (lf 2214813719) (lf 2214813719)) (node (lf 4094124085) (lf 1144031961552830550) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 8117450180428713984022) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093884496544902529118))) (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 131953878499386) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 7969840193544191967244) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 1044939577892864032) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 8855355984270085161004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491791) (lf 8117396132835138928654) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194319) (lf 8191291214212866113584) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840614172431630340) (lf 16107217008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416508055) (lf 7896134307331279798330) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 8191345242015231868948) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 8191327255104513048646) (lf 2023639) (lf 2023639))) (node (node (lf 270353) (lf 981897977524863054) (lf 270353) (lf 270353)) (node (lf 138551150198964) (lf 138001461198870) (lf 138551150198964) (lf 138551150198964)) (node (lf 1826911) (lf 7969714100451206758426) (lf 1826911) (lf 1826911)) (lf 16980582641))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 13825261646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 5682272792713718054926) (lf 14698537163) (lf 14698537163)) (node (lf 1007725) (lf 7674638258362913259556) (lf 1007725) (lf 1007725))) (node (node (lf 113811198713999) (lf 3375485) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030833297) (lf 9371927868729675431980) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540220432) (lf 8191246159524894654478) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177937) (lf 1044939579503476792) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 810742499852582956) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 1144026463994544204) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 7305631311597431685142) (lf 48934106603545) (lf 48934106603545)) (lf 16712114393)) (node (node (lf 11611185315) (lf 138547391594598) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 936849884207251512) (lf 4765294659) (lf 4765294659)) (node (lf 17114587351) (lf 8117396139432208695322) (lf 17114587351) (lf 17114587351)) (lf 3326217))) (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 8707655931444491223180) (lf 138552827412566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 855768601125404686) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 8117396146029278461990) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 11677319173) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 7896134300734210031662) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 6789122476433113088020) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7674728343549600366652) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 837765192095219719) (lf 12416393365) (lf 12416393365)) (node (lf 11585104750433446281242) (lf 9298140911126400680014) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 50033349713947) (lf 7969822184643240591382) (lf 50033349713947) (lf 50033349713947)) (lf 2056379)) (node (node (lf 2751782949) (lf 136350985551916) (lf 2751782949) (lf 2751782949)) (node (lf 13758931139) (lf 7674512144379207122956) (lf 13758931139) (lf 13758931139)) (node (lf 14832836817) (lf 7969732118148251156512) (lf 14832836817) (lf 14832836817)) (lf 3359007)))) (node (node (node (node (lf 155659) (lf 3375413) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 6789194529629104635916) (lf 5973286983) (lf 5973286983)) (node (lf 16443285669) (lf 8191183119025716002848) (lf 16443285669) (lf 16443285669))) (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 131404458762415) (lf 8043564137036567134252) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465358) (lf 7305658328797149446158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 8117414165925346115632) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 14362001413) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 927840484922605620) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 855787293226008596) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 7674737355146901635140) (lf 2007221) (lf 2007221))) (node (node (lf 6375612439) (lf 102261426962439) (lf 6375612439) (lf 6375612439)) (node (lf 68723570860085) (lf 1080983764853375066) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 8117504223624242528278) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544902529118))) (node (node (node (lf 1335443) (lf 3457347) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 113263388508236) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 999903580276899852) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 8191246169420499304480) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3391859) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 8043708252224643252268) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 7674692289463813898254) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 7231970454783723536440) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 16644087928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819161239) (lf 963872581684478010) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 6936669408524805292054) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 8191327260602071187536) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422871587) (lf 8926314580) (lf 3422871587) (lf 3422871587)) (node (lf 17114325179) (lf 792721501991600160) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 8191093043734633545754) (lf 69825364451407) (lf 69825364451407)) (lf 139654890193136))) (node (node (node (lf 581639) (lf 3490127) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 139651802185806) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 6789077437138304417806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007727) (lf 6936804524210208047140) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 3473789) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026328720) (lf 9298276000423524368428) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595533) (lf 8191345238716696985614) (lf 132505178595533) (lf 132505178595533)) (node (lf 16174948529) (lf 7674737348549831868472) (lf 16174948529) (lf 16174948529))) (node (node (lf 5972893719) (lf 927836090164428844) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 9298276018015710412876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 8191075027137100775446) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16712016089)) (node (node (lf 12148121765) (lf 1135043453861691399) (lf 12148121765) (lf 12148121765)) (node (lf 14161584323) (lf 114361960783952) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 7969840201240773361690) (lf 140202699612367) (lf 140202699612367)) (lf 3260685))) (node (node (node (lf 1646727) (lf 3342681) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 8117261024846317568014) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8191201136722760400934) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 12080021509) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 963865983540953134) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 8117288049742616723476) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7969885255928744820796) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 95666437783598) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 9298276019115222040654) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584816600607743361050) (lf 855787293360226326) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14020088513050675347516)) (node (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 47834057990211) (lf 855766401967898636) (lf 47834057990211) (lf 47834057990211)) (node (lf 14832771233) (lf 7969741125347505913888) (lf 14832771233) (lf 14832771233)) (lf 3195173)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 3154468899) (lf 138550545711156) (lf 3154468899) (lf 3154468899)) (node (lf 7047028805) (lf 8117360102938608271372) (lf 7047028805) (lf 7047028805)) (node (lf 134155989450916) (lf 7674692299359418548256) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 7527109346167288709164) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 855780695753490446) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 990896383438061616) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 14630469637) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1116991671688134708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 8191201126827155750932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 8560226106682844512324) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375563279) (lf 112159112200268) (lf 6375563279) (lf 6375563279)) (node (lf 8389107757) (lf 9372026973210245202010) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605901) (lf 8191345243114743496726) (lf 68725718605901) (lf 68725718605901)) (lf 17114718431))) (node (node (node (lf 106501) (lf 3260741) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 13691043916) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 8191345237617185357836) (lf 6107537483) (lf 6107537483)) (node (lf 16712081641) (lf 8117540257918819696672) (lf 16712081641) (lf 16712081641))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703087) (lf 8043744281021662281772) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 972881982646845454) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 8191201146618365050936) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838675991) (lf 16912523388) (lf 5838675991) (lf 5838675991)) (node (lf 855785096216887446) (lf 9298239979323086733370) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571270) (lf 8117261029244364079126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496542763149099064) (lf 8191345279398627213400) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11476983971) (lf 139646903238740) (lf 11476983971) (lf 11476983971)) (node (lf 4094107697) (lf 846773493613166640) (lf 4094107697) (lf 4094107697)) (node (lf 6376054863) (lf 6936768489915630878746) (lf 6376054863) (lf 6376054863)) (lf 3514795))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 16107044948) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 7674521152677973508110) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 1044939578161299492) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 3383707) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9371756733043346669614) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 6789077440436839301140) (lf 14027432137) (lf 14027432137)) (node (lf 958515) (lf 8117540271112959230008) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 94566926303276) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 1144027563506171982) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043081) (lf 7305658333195195957270) (lf 136903762043081) (lf 136903762043081)) (lf 9187586568371679461560)) (node (node (lf 88859811084653856798556166) (lf 102266124582956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 945866985711370435) (lf 5903597691702104670220) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1827037) (lf 972881983452151834) (lf 1827037) (lf 1827037)) (lf 3195157))) (node (node (node (lf 1646725) (lf 3473755) (lf 1646725) (lf 1646725)) (node (lf 11142049619144025096206) (lf 16643981414) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 8707800064226900869260) (lf 6936696425724523053070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 6936804530807277813808) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 12483338298) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 9150548926545760272430) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076883) (lf 6789194534027151147028) (lf 51133264076883) (lf 51133264076883)) (node (lf 1126035163149123762) (lf 8191291220809935880252) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 3959644171) (lf 1135002772535476270) (lf 3959644171) (lf 3959644171)) (node (lf 105015911276699) (lf 1135039055815114836) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 8117414151631694954518) (lf 122610379350171) (lf 122610379350171)) (lf 14020088509751603462204)) (node (node (lf 7046832169) (lf 117659421818926) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 7969669056758351577100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1777825) (lf 6789194540624220913696) (lf 1777825) (lf 1777825)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 12482936890) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 7674674273965792755724) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 936853186835775520) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 131404458745999) (lf 9297996777246626889772) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 6936804512115580141582) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 8117450194722365145136) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 1089638) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 9298276004821570879540) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748119) (lf 7674728321559367811092) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 7969930297422576746566) (lf 16712130775) (lf 16712130775))) (node (node (lf 1288081172622131214) (lf 1135019265209892940) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 139100906021037) (lf 104463134908430) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353243) (lf 6936696432321592819738) (lf 16980353243) (lf 16980353243)) (lf 17114833145))) (node (node (node (lf 1155205) (lf 3211591) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 139651667968076) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980291) (lf 6936642382528994508814) (lf 13758980291) (lf 13758980291)) (node (lf 16712016041) (lf 8560289137286418513952) (lf 16712016041) (lf 16712016041))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 7583703057) (lf 981879283612598316) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 7305793436785970806798) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194345) (lf 936853188446388280) (lf 16175194345) (lf 16175194345))) (node (node (lf 118207768879251) (lf 17046741118) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287171734) (lf 9298086866831360507980) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061472918) (lf 6493974572352735019030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775456473)) (node (node (lf 10773132748219717271556) (lf 1117012562409111559) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 175925887434800) (lf 104465416806448) (lf 175925887434800) (lf 175925887434800)) (node (lf 14967070935) (lf 8117360110635189665818) (lf 14967070935) (lf 14967070935)) (lf 3211529))) (node (node (node (lf 335897) (lf 3490133) (lf 335897) (lf 335897)) (node (lf 130303739076749) (lf 119861129461846) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 5903651735997144842254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941707) (lf 8191147093527231856678) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3506559) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 7600977388355065577518) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 8191029990041315360788) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 936853188714823740) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 1144008872278605868) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 9298122896727891165262) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 8191147084731138834454) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1007675)) (node (node (lf 11745435815) (lf 117659287601196) (lf 11745435815) (lf 11745435815)) (node (lf 11953832472922519257092) (lf 7674485122781442850828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967054497) (lf 8191327230915257237530) (lf 14967054497) (lf 14967054497)) (lf 3326229))) (node (node (node (lf 1384601) (lf 3277149) (lf 1384601) (lf 1384601)) (node (lf 11142328842871013425166) (lf 138554572243056) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1695823) (lf 7969714093854136991758) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 8117396151526836600880) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 9150566940944269787182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 8117360107336654782484) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 8191345264005464424508) (lf 8121131061) (lf 8121131061))) (node (node (lf 102264984453258) (lf 98964972814388) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150619963546) (lf 8855419057754612645974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066955) (lf 972881983183716374) (lf 122610245066955) (lf 122610245066955)) (lf 16980484285)) (node (node (lf 12416524455) (lf 136351119769646) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 8191048000041778364428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811075) (lf 7969786161343779700768) (lf 811075) (lf 811075)) (lf 3391789))))) (node (node (node (node (node (lf 548869) (lf 3522863) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 113261777895476) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 7674584201973245181964) (lf 1646665) (lf 1646665)) (node (lf 16443580581) (lf 7674674284960909033504) (lf 16443580581) (lf 16443580581))) (node (node (lf 1006739467) (lf 3359079) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 6862972516317008347180) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 855774098683625486) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 7305757426680649449520) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422773267) (lf 1089620) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447573) (lf 7527109350565335220276) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 7969822183543728963604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114357) (lf 990910678028746840) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214813711) (lf 927843783054671879) (lf 2214813711) (lf 2214813711)) (node (lf 4094124077) (lf 9298239994716249522262) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 8191237156723686408214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1720444884832141422))) (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 136351925076026) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 8117414146134136815628) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 7969876233336327274528) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 9150503889449974857772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 8191183109130111352846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 8191327243009885143088) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516071190675) (lf 16107044871) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577405095) (lf 8043708259921224646714) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 5903651740395191353366) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 8560262136579375169606) (lf 2039929) (lf 2039929))) (node (node (lf 10805772432) (lf 1144027563506122759) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198956) (lf 1130525562327777302) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232909938767) (lf 8117288053041151606810) (lf 52232909938767) (lf 52232909938767)) (lf 2072825))) (node (node (node (lf 122887) (lf 3391821) (lf 122887) (lf 122887)) (node (lf 90673421238059478307602444) (lf 131955220676686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197963) (lf 5903633721598635327502) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 8117360116132747804708) (lf 893003) (lf 893003))) (node (node (lf 113811198697611) (lf 3391869) (lf 113811198697611) (lf 113811198697611)) (node (lf 797232803100295312) (lf 1080958476085936172) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226540187664) (lf 8117504219226196017166) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177905) (lf 7674728341350577111096) (lf 16175177905) (lf 16175177905))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 981896875798642764) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 7674566193072293806102) (lf 66526426865737) (lf 66526426865737)) (lf 16712114361)) (node (node (lf 12148056227) (lf 1135039056419192944) (lf 12148056227) (lf 12148056227)) (node (lf 97322144410151951708749891) (lf 990893079735795768) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587343) (lf 8191183115727181119514) (lf 17114587343) (lf 17114587343)) (lf 3178765))) (node (node (node (lf 1187975) (lf 3178841) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 139652339056726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 7305604285601620901902) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 8191183122324250886182) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 11678031918) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 8043708253324154880046) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 855771900062990356) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 7969876248729490063420) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 918829990421299246) (lf 14563877013) (lf 14563877013)) (node (lf 11585104750433446215706) (lf 9371927887421373104206) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 104576584825608357357961290) (lf 8117396137233185439766) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2072701)) (node (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 13758963909) (lf 8191020978444014092300) (lf 13758963909) (lf 13758963909)) (node (lf 1810649) (lf 8117306070738196004896) (lf 1810649) (lf 1810649)) (lf 3490079)))) (node (node (node (node (lf 286731) (lf 3424565) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 12080431156) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 6936768482219049484300) (lf 7047028807) (lf 7047028807)) (node (lf 134156258181316) (lf 8560118000500578123808) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 9597722763) (lf 3506535) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 9150368781461153497132) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 7674593210272011567118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 8191201142220318539824) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 14362386518) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 9371873829932193398836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775720983) (lf 7231970434992514236436) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 8191246189211708604484) (lf 2023543) (lf 2023543))) (node (node (lf 6375612431) (lf 1080966174076698682) (lf 6375612431) (lf 6375612431)) (node (lf 68723570860077) (lf 1117012562409209946) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 8191291199919214952470) (lf 1810525) (lf 1810525)) (lf 17114783983))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 13690896460) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 8191237151226128269324) (lf 15638143177) (lf 15638143177)) (node (lf 13282160193960348811304) (lf 7969930276531855818784) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688749) (lf 9150512896649229615148) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 8117414147233648443406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788145326) (lf 7674692312553558081592) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 98966046916740) (lf 16643981319) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577454247) (lf 9298122885732774887482) (lf 16577454247) (lf 16577454247)) (node (lf 135804653068487) (lf 855768601662275606) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164280) (lf 8560262142076933308496) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11208532131) (lf 131950321729620) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 138001461280800) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376087631) (lf 8117315074638915878938) (lf 6376087631) (lf 6376087631)) (lf 3162371))) (node (node (node (lf 1171591) (lf 3211601) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 14362001492) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 6936651389728249266190) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 855785095276462116) (lf 909387) (lf 909387))) (node (node (lf 927837190414786694) (lf 3506557) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1080961229026295952) (lf 6862999539014284247086) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448521) (lf 8560289127390813863950) (lf 14027448521) (lf 14027448521)) (node (lf 8892402629997261095088) (lf 8191246182614638837816) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 94566926155820) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 9372081008709192351820) (lf 12416622761) (lf 12416622761)) (node (lf 12691900403601495359512) (lf 8560009908611962896406) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 16712016057)) (node (node (lf 6641602578041397330052) (lf 1144052852743716988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 138003609010270) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 8191201130125690634266) (lf 140202699579599) (lf 140202699579599)) (lf 3326221))) (node (node (node (lf 1187973) (lf 3359067) (lf 1187973) (lf 1187973)) (node (lf 26941189349415) (lf 138553095848026) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 8191048001141289992206) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 999903582021730342) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 12080685108) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 1116988373153251374) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 8191075026037589147668) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 8191246184813662093372) (lf 2056403) (lf 2056403))) (node (node (lf 7969822190145161576596) (lf 95666437931054) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559963) (lf 1144031961552699476) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 7305757412386998288406) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14020088513050675216444)) (node (node (lf 3825541157) (lf 112161863598126) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 7231799293808627335180) (lf 56630687948871) (lf 56630687948871)) (node (lf 1810593) (lf 8117315077937450762272) (lf 1810593) (lf 1810593)) (lf 3260709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 139650057355316) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 8191147079233580695564) (lf 5973352521) (lf 5973352521)) (node (lf 134156257886372) (lf 7969840204539308245024) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10403045515) (lf 3391851) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 7600896322462261133356) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945487) (lf 7674638246268285353998) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 999903582692818992) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 14630821978) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 9371909858729212428340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 891817189756682260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 8191327254005001420868) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375530511) (lf 112159112347724) (lf 6375530511) (lf 6375530511)) (node (lf 68723570810925) (lf 9298276025712291807322) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556749) (lf 8560289131788860375062) (lf 68725718556749) (lf 68725718556749)) (lf 17114718399))) (node (node (node (lf 172037) (lf 3293509) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 131955086458956) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 5534689832924518449166) (lf 6107553867) (lf 6107553867)) (node (lf 16175145161) (lf 8191327234213792120864) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288702993) (lf 8855401020266358947884) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 990896381156360206) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992432) (lf 8560136028093227171896) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838659603) (lf 16912449543) (lf 5838659603) (lf 5838659603)) (node (lf 1107989974287270054) (lf 9298276008120105762874) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8191327264458147414166) (lf 8191048005539336503318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130793)) (node (node (lf 801734203301724323) (lf 981902375571374166) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 4094107681) (lf 846773495223779376) (lf 4094107681) (lf 4094107681)) (node (lf 8523604055) (lf 855780696558796826) (lf 8523604055) (lf 8523604055)) (lf 3547567))) (node (node (node (lf 204807) (lf 3375445) (lf 204807) (lf 204807)) (node (lf 130304812916909) (lf 16643981396) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 7969669057857863204878) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 7674728330355460833316) (lf 614443) (lf 614443))) (node (node (lf 2214731791) (lf 3408255) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 8043618181331607306286) (lf 3959840803) (lf 3959840803)) (node (lf 16174948557) (lf 855766402504769556) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 8191327247407931654200) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 1080958477495304236) (lf 5972959257) (lf 5972959257)) (node (lf 16711622809) (lf 8043744299713359953998) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 8191102048734865047574) (lf 136903762043033) (lf 136903762043033)) (lf 1024123)) (node (node (lf 10847144904496058220550) (lf 112161729380396) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 6493893502061884063756) (lf 1613893) (lf 1613893)) (node (lf 14967087265) (lf 990896381961666586) (lf 14967087265) (lf 14967087265)) (lf 3227925))) (node (node (node (lf 1253521) (lf 3490139) (lf 1253521) (lf 1253521)) (node (lf 11142328842871013457958) (lf 16912449638) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854109071898132620) (lf 855771899660337166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 855785096081768496) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 9371909855430677545006) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369429) (lf 6936768486617095995412) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 8117540273311982485564) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 837768495663366196) (lf 6107389979) (lf 6107389979)) (node (lf 105015911211163) (lf 1135043453861691476) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 8191201127926667378710) (lf 121510733439179) (lf 121510733439179)) (lf 16980549853)) (node (node (lf 7046897705) (lf 119858445107246) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 8117243009348296425484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1712289) (lf 6936768493214165762080) (lf 1712289) (lf 1712289)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 117660227125306) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 8117396131735627300876) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 972881983854805024) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 7600977387255553949740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 855785093800067086) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735087) (lf 8191237171017337569328) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801122323) (lf 835591) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819308711) (lf 7896125300132025040954) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881991) (lf 8191246162823429537812) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 8117504250012521594950) (lf 2040055) (lf 2040055))) (node (node (lf 1288081172219478030) (lf 113258623828046) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 139100905971885) (lf 936826794463068174) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766861) (lf 855771900465643546) (lf 139103053766861) (lf 139103053766861)) (lf 2089213))) (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 59927477723149) (lf 13825114190) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698520779) (lf 855765302590472206) (lf 14698520779) (lf 14698520779)) (node (lf 1117024664621220008) (lf 6789194542823244169252) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5301985295) (lf 3506553) (lf 5301985295) (lf 5301985295)) (node (lf 91882494582086001678942224) (lf 8855419034664868462636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226540220488) (lf 7674728318260832927758) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194321) (lf 972881985465417784) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429659287) (lf 17046683655) (lf 14429659287) (lf 14429659287)) (node (lf 1107989973884518550) (lf 1080976068271833164) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798001593970114710) (lf 6789122477532624715798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775456441)) (node (node (lf 10773132750418941878276) (lf 1144034161180262490) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 175925887434784) (lf 936845486160740400) (lf 175925887434784) (lf 175925887434784)) (node (lf 14967070927) (lf 8191147086930162090010) (lf 14967070927) (lf 14967070927)) (lf 3227913))) (node (node (node (lf 598041) (lf 3359063) (lf 598041) (lf 598041)) (node (lf 130304812884109) (lf 14362132566) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 6493947546356924235790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 8560081975002093977638) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 8043699246124900122670) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 5903651739295679725588) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 972881985733853244) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 1144008872412823596) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 9371909873022863589454) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8560081966206000955414) (lf 1794139) (lf 1794139)) (lf 2072827)) (node (node (lf 11745419427) (lf 119858310889516) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 8190993956846249820172) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1827025) (lf 8191345245313766752282) (lf 1827025) (lf 1827025)) (lf 3162391))) (node (node (node (lf 1646745) (lf 3342685) (lf 1646745) (lf 1646745)) (node (lf 11142328842320922066958) (lf 139654083887216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523139655) (lf 8117288046444081840142) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177901) (lf 8191183127821809025072) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 13825064965) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 9298239972726016966702) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610133) (lf 8191147083631627206676) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 999906882167226436) (lf 8389566549) (lf 8389566549))) (node (node (lf 119857170497674) (lf 1080962875541815348) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224218816401005428890) (lf 9150566962934502342742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 990896381693231126) (lf 122610245066907) (lf 122610245066907)) (lf 16980353213)) (node (node (lf 15637749927) (lf 138550143057966) (lf 15637749927) (lf 15637749927)) (node (lf 927851487757353094) (lf 6493974566855176880140) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16443613417) (lf 8191147090228696973344) (lf 16443613417) (lf 16443613417)) (lf 3457325))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 12080283700) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 8191093036038052151308) (lf 4899528773) (lf 4899528773)) (node (lf 15637979301) (lf 7969822190140798730272) (lf 15637979301) (lf 15637979301))) (node (node (lf 1812045835) (lf 3408231) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 7527055302971760164908) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465414) (lf 7674584203072756809742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 7674692308155511570480) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 688135) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8043618184630142189620) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 8117396136133673811988) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2072821) (lf 999917877283504216) (lf 2072821) (lf 2072821))) (node (node (lf 6375612443) (lf 102263507550266) (lf 6375612443) (lf 6375612443)) (node (lf 8389107771) (lf 9372026971011221946454) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 8117459187627968741398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1720444884832141406))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 138550948364346) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 8191201122429109239820) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 8117450185926272122912) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 9371864818334892130348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191291231262545068174) (lf 8560117990604973473806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 8191345257408394657840) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 16107233392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 9298086856935755857978) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631495) (lf 6493947550754970746902) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295481) (lf 8191345269503022563398) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2617548835) (lf 1144027564110495822) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 792718203456716826) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364451415) (lf 8191075029336124031002) (lf 69825364451415) (lf 69825364451415)) (lf 2072817))) (node (node (node (lf 188423) (lf 3457357) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 136353267253326) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 6124994650483552600078) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 8191147092427720228900) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3416479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961229026328744) (lf 1135001672419688492) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716465226405969936) (lf 8191291195521168441358) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175145169) (lf 7969876246530466807864) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214797335) (lf 918828890909671468) (lf 2214797335) (lf 2214797335)) (node (lf 8120639529) (lf 9371927886321861476428) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865689) (lf 7969714098252183502870) (lf 66526426865689) (lf 66526426865689)) (lf 136905641238745)) (node (node (lf 11611218085) (lf 1135043453861691397) (lf 11611218085) (lf 11611218085)) (node (lf 13356277955) (lf 990893081346408504) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 855787293628661786) (lf 122610245099727) (lf 122610245099727)) (lf 3195149))) (node (node (node (lf 1253511) (lf 3211609) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 14630568026) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 7674539167076483022862) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 8560118003799113007142) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 11677319175) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 927837187595681838) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 7231844334202947633172) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 8117450201319434911804) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 927837185984806917) (lf 12416458905) (lf 12416458905)) (node (lf 11585104749883086422042) (lf 1135020364117360718) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 8191183113528157863958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329366109)) (node (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 5682272791614206427148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14832836769) (lf 6789149504627947126816) (lf 14832836769) (lf 14832836769)) (lf 3522847)))) (node (node (node (node (lf 548875) (lf 3277113) (lf 548875) (lf 548875)) (node (lf 3020251171) (lf 131953475846196) (lf 3020251171) (lf 3020251171)) (node (lf 5436416069) (lf 7231916387398939181068) (lf 5436416069) (lf 5436416069)) (node (lf 134156258181284) (lf 855787294031314976) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 10403029131) (lf 3260777) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904807) (lf 9297942734051098345516) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 6789194530728616263694) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 8560136023695180660784) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 14362001415) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 963869282075836468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 7969840197942238478356) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7969930296323065118788) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127759) (lf 1116994971095728186) (lf 1812127759) (lf 1812127759)) (node (lf 4094074925) (lf 1135026961187127386) (lf 4094074925) (lf 4094074925)) (node (lf 51133398294605) (lf 8117540252421261557782) (lf 51133398294605) (lf 51133398294605)) (lf 17114783967))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 117661435084876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 8191291194421656813580) (lf 1663051) (lf 1663051)) (node (lf 13282196222757367775272) (lf 8191291205416773091360) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 774698310208405636) (lf 3473779) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719401) (lf 9298086849239174463532) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 8191201123528620867598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7969840217733447778360) (lf 1974385) (lf 1974385))) (node (node (lf 98966248267908) (lf 16644104312) (lf 98966248267908) (lf 98966248267908)) (node (lf 16577454231) (lf 981886980193992762) (lf 16577454231) (lf 16577454231)) (node (lf 122609976533143) (lf 7305604289999667413014) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466033208) (lf 8191345275000580702288) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476967587) (lf 136348368306260) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 936838889090973732) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 8191102050933888303130) (lf 8523604059) (lf 8523604059)) (lf 3195139))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 14630469716) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140427) (lf 855766402102116366) (lf 51132727140427) (lf 51132727140427)) (node (lf 909355) (lf 8191201135623248773156) (lf 909355) (lf 909355))) (node (node (lf 927837190347636870) (lf 3539325) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961228892078224) (lf 7896017207143898185774) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948559) (lf 5682272796012252938260) (lf 16174948559) (lf 16174948559)) (node (lf 974965) (lf 8117504242315940200504) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 963864887183458348) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 1080977167783460942) (lf 12416622745) (lf 12416622745)) (node (lf 12691900403601361141784) (lf 855774099220496406) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 16711884985)) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 999917871176597592) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088654) (lf 882809990904578074) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3244303))) (node (node (node (lf 1253509) (lf 3391835) (lf 1253509) (lf 1253509)) (node (lf 26941189349391) (lf 139652607492186) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 6493974567954688507918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 7674728331454972461094) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 963865984614711342) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 8117315071340380995604) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 7969930291925018607676) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 1080959577006932014) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1135026961187029076) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350227) (lf 7674692293861860409366) (lf 122610379350227) (lf 122610379350227)) (lf 14020088513050138345532)) (node (node (lf 7046766629) (lf 113261375242286) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 7305586270103599759372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1777873) (lf 8191102054232423186464) (lf 1777873) (lf 1777873)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 3154468875) (lf 112162668904506) (lf 3154468875) (lf 3154468875)) (node (lf 7047094345) (lf 855785093665849356) (lf 7047094345) (lf 7047094345)) (node (lf 61029942616135) (lf 8117414157129253093408) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11476787339) (lf 3457387) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 8043618180232095678508) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967695) (lf 8191147080333092323342) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 1044939578966605872) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 981883681659109428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 999903580813770772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 8560262135479863541828) (lf 8523800663) (lf 8523800663))) (node (node (lf 1288081172622163990) (lf 1080976069681348684) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 103916399665325) (lf 1135043453861691494) (lf 103916399665325) (lf 103916399665325)) (node (lf 1567303803656110156) (lf 6493974574551758274586) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 17114587327))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 136353133035596) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521091) (lf 5682263785514463297550) (lf 6107521091) (lf 6107521091)) (node (lf 16175145129) (lf 8560262115688654241824) (lf 16175145129) (lf 16175145129))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 9298122878036193493036) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434513) (lf 999903580411117582) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 882809992917844024) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 16912539772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270038) (lf 7896134317226884448332) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571222) (lf 8559982887014198624278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130777)) (node (node (lf 1351717) (lf 1144031962157006934) (lf 1351717) (lf 1351717)) (node (lf 4094042145) (lf 1130506872374657072) (lf 4094042145) (lf 4094042145)) (node (lf 8523604047) (lf 7674638252865355120666) (lf 8523604047) (lf 8523604047)) (lf 3383707))) (node (node (node (lf 204817) (lf 3391829) (lf 204817) (lf 204817)) (node (lf 103915460010125) (lf 16912449620) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 8117243010447808053262) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 6789194543922755797030) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 3441023) (lf 3288473615) (lf 3288473615)) (node (lf 11289668610479358230546) (lf 837765195048108078) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 14027432081) (lf 7969669061156398088212) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 8191345261806441168952) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 1116987274514333740) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280873) (lf 963883576800755790) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711885001) (lf 6936768487716607623190) (lf 16711885001) (lf 16711885001)) (lf 1040507)) (node (node (lf 10847144907794660253702) (lf 113261241024556) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 46734412128323) (lf 6936615359831718608908) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967054545) (lf 999903581216423962) (lf 14967054545) (lf 14967054545)) (lf 3277077))) (node (node (node (lf 1384593) (lf 3539291) (lf 1384593) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 17046683750) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 7305631307199385174030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 7231952435987167510576) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 13690830853) (lf 14027071633) (lf 14027071633)) (node (lf 64324987297813) (lf 981880383124226094) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133264076869) (lf 855780696156143636) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 8191327249606954909756) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073868947) (lf 918833288956182580) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 1144052852273938516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 882809990636142614) (lf 121510733439131) (lf 121510733439131)) (lf 16980549821)) (node (node (lf 11342766245) (lf 11677777966) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 8191029985643268849676) (lf 118211393167559) (lf 118211393167559)) (node (lf 999920078052524192) (lf 855780696961450016) (lf 999920078052524192) (lf 999920078052524192)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 119859250413626) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 8191183108030599725068) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 990896382364319776) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 8043699245025388494892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439662223) (lf 7305739393590442262542) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449731119) (lf 8191246178216592326704) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 1106022) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308695) (lf 8043699252721969889338) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881943) (lf 8191291198819703324692) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 8560226107782356140102) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 963883579015348302) (lf 1318945) (lf 1318945)) (node (lf 103916332548268) (lf 999877189246369806) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980353229) (lf 7305631313796454940698) (lf 16980353229) (lf 16980353229)) (lf 2089209))) (node (node (node (lf 1351813) (lf 3260743) (lf 1351813) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 117661569302606) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 8117234003248553295886) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 6936768495413189017636) (lf 909421) (lf 909421))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 9150566939844758159404) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396576851988690042896) (lf 8191237152325639897102) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175194289) (lf 990896383974932536) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429642899) (lf 17046757502) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1117004865827668044) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 6936696430122569564182) (lf 1777753) (lf 1777753)) (lf 136905775325369)) (node (node (lf 99517145063587) (lf 131950321729638) (lf 99517145063587) (lf 99517145063587)) (node (lf 175925887369248) (lf 936845487771353136) (lf 175925887369248) (lf 175925887369248)) (node (lf 17114587355) (lf 6936804518712649908250) (lf 17114587355) (lf 17114587355)) (lf 3260681))) (node (node (node (lf 598057) (lf 3408215) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 131955757547606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 6789095451536813932558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 6936804525309719674918) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 11543085061) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 8855355985369596788782) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 855768601528057876) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 990896384243367996) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 810743599364210734) (lf 14563877015) (lf 14563877015)) (node (lf 32439015923739) (lf 981897975310270542) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189259) (lf 6936804516513626652694) (lf 52233044189259) (lf 52233044189259)) (lf 2089211)) (node (node (lf 783718705347707014) (lf 11543560236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953868503918762827780) (lf 5534689831825006821388) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14966988961) (lf 8560289133987883630618) (lf 14966988961) (lf 14966988961)) (lf 3211543))) (node (node (node (lf 1646761) (lf 3277151) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 138555109113976) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 8191075022739054264334) (lf 52232238784583) (lf 52232238784583)) (node (lf 2072813) (lf 8560118009296671146032) (lf 2072813) (lf 2072813))) (node (node (lf 1812111379) (lf 13825515598) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 9372026949020989390894) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 6936804515414115024916) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 999907981678854214) (lf 8389566517) (lf 8389566517))) (node (node (lf 119859250946194) (lf 1135006071070359604) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227823600260169882) (lf 9298140915524447191126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 999903580947988502) (lf 122610245001371) (lf 122610245001371)) (lf 9335178535360133824700)) (node (node (lf 11879653541) (lf 139649654702126) (lf 11879653541) (lf 11879653541)) (node (lf 963880284776317062) (lf 6936696424625011425292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709701) (lf 8560081971703559094304) (lf 15906709701) (lf 15906709701)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p34022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c0ef508f90ca1f7645f87dc9157231c45586e0a117422c090908d90ce1f4e46087d2a11710442a7508980c2028c843c7c70f7542160278051067922b645d88ad0dc1420e42687c791821f1a840c1cf07620cd283fc0f7010106e603081b90fd61eea83ec54f0f7f01843df8868a0f7018426390798f7a22cc42750779e860eea0c0c7610ec605fe0c0802502fd41d6108838d06c941ce15f86a5054541c60a481570a2941be7a486fd0c8a1da2831c36520c615b2836c4e7079e0fea835c33d066a043c0ae81409fa7110c7e950698ec21a9c22187990dd2160a82dc7610b0e161432f905aa0cf162433484ef09da088410e8030a0cb19d41c9876ea0c7206c414887690c322ec43050619106212a82fc8291035222e452888a91a30aac13c481391a2204c3c2c7570f0a1b641b0505d9f0e230a82dc6e90f313e463ad81751e8e0d8c32a8f90a0b301fc1674fe98ce23fa27eec5f91fb9415e38a86950f05415607580c8a04f0fb430d4ffda04e3ff2829cf3520a308141ad504f899612a2826c2ab077d412e21c846ea093109c0404f3d8ec63cec1be8f3d05ce0ba480650478f7e018279dc7630cce08a41158f3a9023220440847b78d1e1eda822c68f0f05225e44b8656a08719f42219020a0831d5438b8786a0131d8c37882e705d240242c5503f89da00c281ec4f91e0d23163b185850de20dfa3d8c7b1118940ee25986b69fdf1d6421986731fdd40e611286688f6f1d6481387b71ff940de1638dbc90db1d8c11283ad0d520ddc37587988f6f21b43c187b70d9e230c3b4503591a621b27fec7590ad2159c3268ffca06711243344f838ec605e42248f8320611e263ab8788a0631d8c115817906f940be34d8788a05b1d5433a839305561dbc1df902b918a231c41050298d463eb2813c75511a223543db87b1118621bc8134f5b8ec63d6a813c5690ace191436887689ea71d8c7a942cb8e4614f2163c2cb00ee0b1a812c76307563cda811c76307561e6229dc673203914d629d86e90a6940863518668a03f11142208030a03b1d5c3b4901b9fc240663ab87150d2a1e1230fc5f90c3d405e21c8ff296271bf458947738ce61bf43b94f4f83fa07dc30748939e9e1e0a43ac7b71126195a3d9c7b310e940563398593202716ac3ab90110ed2230c3db886d11a23dea808c5ab086a1a6c3ab86cf0da21e0c7c28564a01f231c437500d88924022805c09d02ee40262238030887710fc21d8030a00f1e0c7c2cf8510dd4016016817ca00702741e881170061400615b86b49fff222446b4ffd8dae1e0a7fdc76305c20dfa7fcc7170b621e0a423c8a5108d3fde35a8e4d918a231c44f41ef83ea07bc7264ff59e8222727f9c6891f593fc6270858f0ac93fbe46a87b110de23443db88c30b261da436885649fdb1a3c7f5c7570f093fa615b86b69fcf1c1c33f860e9fcb08941514fe38d063eb27f0cfc911a120162c88b188f6b1ed44024889917622227efc20d055a09d244ac8950cad3f761f6861e9fb7099c07882cc9fb31e2c7e282749faf195c43988a5112d3f5626f85129fa319647e84fd389ce160a3c1c7570f053f46383860e9f9f05ac1ad4fcd842a0acc13a4fcb90da3f2646988c29f8f1d5c3c58fc504f5200e45288029f8b200c45288d89f87033c066802500ea05027e0c061101e1efe44d87be9f7f0b943798113066d0c5e1e383fc861b0c343738316815f00ec12980ae9f7b139c2c24fbb821a042c3794fb985b60dda7dbc72302813ed635280b5015e19ec04982270cd13ece16c83369c6f00f4382812e9c631bac37885329c5b38c471b84171c5938c620c84151c613ec63858310893312647d7840107fe12441e3846e9f5f106c20e846e893312641e64fad8ec6087c3344fab887219a2000c00f000213fc1ec4fa980a207ec04041278212049a7d3c57f0cd13e960848163024d3e8e10d86890a5b10f433445278a5a149c3794fa182ce06927cfc053084202027cec117007604a27cdc109060e049a7cccf9501621a241304f9786da05ea7cac03b015d1fae46087ea9f27003c003800100c20fbc3dc8839917e20e2269c4d301013e4636f856a9f1f230c3db881311520d8432986e09f1b190432386e106c222b445d88169f17041c0964f6d8ec216f47b64f898d5612ba7a8c4e70ec23d442c5844707f93e1e46988129f0b1ec446a4f838de2162a79ccf390b153e0616d83149eff1c8c3794f7d8ec210f42c44f7b8eae1a6c21a87830dae15927bcc7611ea13dde46e83bf104f1ed44134f7582ea0d9a7b9c2e10de53dc63b7864706c13dbe3b084e70b8e3db622185829ed71d8427385c70886162a7b4c6ff0cea0e543b54f678ec60b841bb4f5f8eae3d9a40ac7571ebe1edc4618f65102a1ec446a8f678f0e1e24367863f0ed53d961b186d31eb13d8e46a8f61918e20527afc757102623441b186d90f0d3d7616983609eb70b8411283769eb30d94323876a9eaf109c31e4f558eae21b443787b70f62230c46a87690c7e1e0a7a9c2e106f13d4622184e70b153d3e32b88d5112b231c44a4f4d8dee19cc3b54f4b8df60d143974f498eb213842c885649e8f1d640ba83649e8b0aac34e83bb0f0a3d0e40f8f4191a6234279fc7b311b53cf62c486f106f93cee2c48f3989da13bc01843cd879a100a79bc7210f313cd603a807b059d) (ReplayFast.packedGroup 6 0x19343b4911b9fc21e0a88ac6fd0b223d147aa856511aa445288cc829109d445e7a08565222b19343c151139fc21daa888c1b10399443e42d88cca21b0f1c1fd510b83061452884c76b220f41741b15105821e3eda881d00f0ac944061ec883700c143fe2a08512a1fb223445c50fb91721cac87cc8831169217e3d8885ea1ef1a041f2860ca1eb222c45c50f38eae0b4c3c188ab11a9437633f90dca1e3025406350ef8f6222da830c2090c79223621a84e3110e2234807906110c615b4246818f0a2d43b627185411e92144c43088708257058c09550eb844a0dda3b8c7710ad1206e40d90cca1d3025406750e783960c3a872c8d5201e223a3b8cfcb0ee1438e33a87709e8b403c3d88f44a1c31c1418850df826e1f743d750dd8e0e183286dc0950191430e087817aa12b132421c84a4a0eb19cc3b4506f8dee41ae3398593204e419e7e58768a0cb110c2cd8582a0c703b4066502789c6164c7f8c4330ac93f7e2cc85829fb313847e4c4350ac93f1e2dd84e70b053f0e103863c9f6b03ac06644a78cbe129a09ac3c707fd04ce09981351f371eb43d74f998a821caa447c433111d02a601980a89f1b1d848334f7b8eb6418a7bac7571fb13dc63aa8f709eb31d547ac4f65809a436a7aec2e521853d46842906a9e8b1d548374f398d3a3f1a469c03b1f69231e3b08f38918300ec7cc46438c863e3245fc7551ec922ee3ab8f4491731c64813449980a61262459c0531ea122c62d58f7a915f1d6c7ba484b8bf2212a2aac13b0aa922a63ad8f5c914b17e484a428380a20a0a451c7571f91226e3ad907491331d5483248978d263f7a448c04f1f85223e3ac8ff0910b058c7cd43658eb60d9208fc035023d186e2fc861a837700dc0dd43db80720f6a1ecc03907b10f7601c83dc814f00cc05340a38066028a052c033014904de0238136824700d409140bf808a02fa0e9c04903a5075602481d483a301240e843df80720f7a0dec0370379075e02481d6824300d409043f180960fc21f9c04b07e50fbe02583ee87eb012c1fa47878eae1e1a30ec5f90c391fee46387fa908b231c4224857918e215a3e0c8d30f81220e469888490bb234c42e47e391a61f8a419c89b10651fce44d87f28fdb226c3f647cb91361f2a41fc89b111d20f644d883e906322cc41847d591661f52414c8b310791ffe41487fe8fcf20a43f348639106218a42dc88310b51f9644187e49103229444b43c5914a0f1243ec8a5114521e645d88b8901b22ec40648599176216240ec81d10f920de40e883690d720744354853903a214a421c81d108520be4408890900f220440347f591021fd23f7c8810fdd005646080149057230443c4809918220ba3d6c8bf0f591fc645f87f08dc322c437047c3915e1b823e0c8a90dc1195e44c8656878b20ac1e242d790120b5a030c7c300c11eee3e080608f731eec03047af8f72018200ac7af0029206e40d882911ba1e0a866c5af02ea0d8c36f875706ca195436c864f0f0621be46a88c710de15b2817c757205d0d863ad836086cf1d6c1b343638eb60d8a3b4c7550ed11dc63aa87708edf1d543b74f4d8eaa3d322b4c7590ad115b63ac856c8acb1d642b245678eb2159a2b5c7590ad5431602690cca0ab013482a50b789964312839c67b216d41b6029906c9fa71d847e95069843641ca2e5c5cb20d13ede0278fb6815f03c4057431780a60c5a7fcc69b1ff13ef63b08fbc9f731d8c7dc4fa5807a3e92093c03d024d077e02881de87ff014c1ff440380a6100a1fec05307f90fee02983fa8803014c20043cd80a60f323ccc75f0f313cde3af8f368b0f1d842c345858ec216121bfc76306fd162e3b0858a8b071d842c145898ec21622059c03b016502c601d80b0825b00f40964129807a04a2065c04d0195033e02680ce9f1700f47c54141809e0502066c04d0199031e02680c68193013406440b5807602d2095c03d025504be01e812e839b00fc0e643e780820f9a1bbc76306ed0de63b1837886f71d8c1bd437d8ec60df27b4c7551ed11dfe3ae877ea19f013486750998cf24262852c67d21491eb63d68014a1b7031c04b90d9813219a286bc061023e1f4c3dd4afd95fa0acc15b8a8e95fb2bf41558ac8a1ab0ffc1e786f2a1a708ac11490d18de6422e27484eb00613cfe0a880392115112e01680250895212e34a861c8f171d5c34d848b0f163cfc42550cf81da123c866c0990191432e11283a90545432602680510541431e02985348aab13ac2aa50bba17628e22aac5550a71431635184390955430e842802b021e077c19e50c19a3e31042408d1ca17f36946a4818f18f942f600f802102f942ee52b858f14d942e610a869d10271d54409476b8eaa1daa3fec8a50ff942de01d804109aa11e285ac0bd04f542ce35184cf095942c67a183bc8edb1d543b64f5d842a3d72857c2470cd13f2627185a70acd204e3b58fc9102521264528848a15b169c3c150ab919e42a641383baa0371d5480d876aa11713ec84545198a321bca853c2d305f1429601d803f057e086c13150a38e0a00f401f82d906a20c4a843d08700c102a6030908701514286352822507520a9a84fc06d00e20b1284ecf87103d426e1708334a1331c0c319860ca12f1d7c3b182890761425634a861a8f7b22cc3de8060a127131483cd07900c142460ae80808507)) (q (ReplayFast.packedGroup 6 0x27e48b092898c4627da8b0c7a513f61e744ff87a713f245844f5867f0d1e1c3c9449001139e0e6c3bf858d0b3e3fac4f889ed11aa1384219900f0b5e1592800c67120014a2638792671139458633f879d13fe1e944fd870f0f4e27e43478feb11aa3d8480788d710f2236443e875724ea4584310872d068a27a494892790efe16342cf89f113da1384337856b0d6a4a241d986d5110149e6946839d24f14a463d389f90f3a27fc347864508661ad44f682b70b3e273c1ce877ea2c31e744ff87a513f61c3c3d389f90d1e3fac46a8f6122c210cc4f6859f0efe0e0486651618f3a27fc3d289fb0e1e1e9c4fc868f1fd623547b088d7101a49d48b0877f07024a3410889cf073a27a41a282d305f24a3e0db860ea51b0e0494283610ce20b4c4e7928b873a27a28b0c79d13fe1e944fd870f0f4e27e43478feb11aa403c3ab92750b1a167c4f889ed09c219bc2b59289250a0e0c1c289e922c2273a944c65306be22aa3e1c8810f854a1e2d689eea4f7474c7f55275a4f649d44fe52858d1e47ea93ac7a524e94a0e1f68ff90b6223644248486a50319bc359509da13a0eea908c75f0e42484293fc2b7077549f61088360a4f71bf44f85275a4ea27ea93cc211139d49de31082a90d6949d637c89f0a4e73f7c4fa52718992412a937c5bb0a6549b616d8f81061e058c094526b83961a0c1305269a3da235a933cf411fd549963748752a4c71c741a88fb2a4c31bfc1c5876aa4bf3fd43c1525d8d06458292dc6fd0ed1496608881130e75485e90b83e68e771d1c39d86f2a4af3eec9235255822604443795253811a039c7ca80b123fa031c928c4390d5648aa414c0d9014a1f24414848107dd493e07481a4a49b13ec925c0fd024511e632c865f08e511c623c865b08e14926173822906f948a620383c3024248a41ec524782c204a2922c1c324871a0c3074843800e02920e9c61903a60fd442187f69f570f9c3408faaa48300cc06f87aea47f14841ff523d81b600cc02380fd24771ee43e98120a47319743338474a46f1d341ad52358e161852256c4fb07860f62253c4a7095948ce02580471b1148c63dd8807057948be1ec88370f9946b603d91aca45b196432f8474a4571a248be5229906e1f6a913c81f077948963f881d0a447041c0944ff78cda3fda910c40d0f79487e33686ff07221daa90ec2d923e9486e43e882488d71a1c384877e8677118c235866886670cec3758332a433054407e850f026d485e26483faa42b0454379521381fa0482908c2d90de5483e3028fbaa41b0424094520b864e0c6c379520981fe0482903c08f0161481604d817ca4071f7409b520185e6047c3eb87cb0fda029400681baa3ff0b9401841d78fea075a8fec08d01ce03223c2cf411f0e1e128fdc75b0daa220440c88d90f091b5636a86dd23f33fac8fbcf6306c13fde7fb8768a3eb1c7419a5049808241228f9d04700c21f84421813700220fba8f8c41501c6424a8f7c4e70a6d215e42b88b6a3db21e439651eb8b4e44b25b7c4e309be2dba8f4c63f1fd5479e36c83608987035c06a8df8897b038c06c8c6e80b312f402c84c290a320bc42851e589f20482318c7bb105e18c28f1c289018d478633a86fd0ed5477e8458536a3bb1c5480c8fff1149476e3788536a3b3085413c51d7883604d28eac80304f1474e43c88d6a3a3183487b8134a39f0a2407582c4a39b010401d84729eff1d8c1708f7ea397059409751c9843e0dea8e3c6e706f946ae17091aaa38b0ba41be51c38722283a8e0cfe10ed946fe07480cca37b023c0be51bb812a05f28dcc18f18e946de1708336a36b1bdc3b650e38dfa438a8d9c2e107560de28d8c7cb0fad46be169838306c546b603a82cca3570ea48d4c22506fd423e8478136a34f423c2a551a58e1e1e1a8d1c11709e200a40be51a1839e09ea8cfc0df098e420c053519d8ce61dba8cdc10f02813d767ae81df004e05f28ccc20d22b143861a890e0a32f236c46687890f0e18fc3678768a32b05d445fc387117d464e387916ca31b21dc3d9905f11b646328c8c07502513dd634e8f74a31f19541b3518d8f121e1c32786d906cd462e34e8788a1c30b6487051898dfa1db28c3c2e303bd22be10a88aea30b0b641a8830ea307086c132518184360a8a8bfc70b0de545f610d8668a2bf19cc8af517b89c2159a8bcc6a9075a1e628bbc1cb062945d621a869f091945ce1b786f2a2e3407c334516f8f6a195a873c70b21cd45b63b48fe10f0d45ae1f480bd091945a6869837ca2cf1a04385860ca2cb19442b24b118dfe1bf458851638a8214527fec5410a013d567aa8ffca2c3072c307515f8cea2a8a260c4170981457616d8378a2b71bfc3b65159817a1a7c13c5157830635ea5b8c6f70dfa2dc28aac66704c9454e21a80bd0d3e122a8a8c6210c1d453e1ba8668a29b19542b6514b85560eea8a4c50f1e4d451e16d8310a28b0db40bf51439b220624664514184b219a287fc4df21fd44fe0e5913d8d06185289dc3990efd44e61c2913784220d9289ac6ab0cd144ce26f8500a263087c1bb507985b61bca176c85910f222b428182ed0e5d130683c84c0a25f1ecc46d8786a25b1c3c37b911ca257025c0675129843e3ee2893c0911f2944960e08260a247138488a4fdf887a3f7a890c3cb07cd447e33a83930ed544767aa85650c8a) (ReplayFast.packedGroup 6 0x27dc35089ff0176222446b901881774adc4f780bb080627e435184cf087212941f486a113fe27dc85b867b0f5227ec3878763114a188436692c781d63d92960c6a113fe45844fe92750ce6164c80e89f6a56f1a844ff916113fa02ec4fb871525824adc35089ff13ee1c548b089fd258e27d488a89f0a58f45844fe86a113fe27dc38a92c1017649d47ef89ed0ce61da44618f410b6e415a88ac4e122294b0626e84e713ea27c488ac5ab22294abe2db902ea55316dc3c15023887a160a350c0bb080627e4350871f2045446e34d911aa53f22d4945cf41234902ee20189f922c21ea44fe89f1251627fc05d89f30b4627ec38791230b7627d2945c0bb0b8627ca943c71d066d49ce8898782a1fb100c3d089f8817702ec20189f90f4227fc34a89f6817745844fe85a3017627bc2de85c513ea27fc45cc4e30e2e4a2a05dc509080627e423d80bb0f42173a05dd16113fa1d542d1840313f249d447388e30b7e27fc38b878311b2235c46a8849111621843d8911f139e19f47e586410c8a19cc4f6843d0b32135423789f107aa137c4fb88ad07da22e4941861f091a145c1e2841703d206ac05c80bb02653f2e46a87b124ea4a7a2d2c5f91171100e93989ff075616947e589f509ce27cc27686e924e627fc47288e91e761e6435389f7080627bc1f685b31dfd43ee0ad81409e771bc42b7857d1e760dfa7e5d0fb1f9649cc4ff86a7250d43ee7e585a321f53f2e2d286e924e627fc9638fcb118640d48b089fd086a4b027e5d16113fa19b493989ff24ea447c90f876b139e27a41c0821f07563ee27e4c7691f963f2287dc5a50dd249cc81189fe8b4b16944fb50ed8f62487a7bcd11f1c9a40022d2d2c922c227f487d89fb255e27cc3898f7913ea49cc4ff868d0c4643f496692a90e2616941f690ed13e14b36939872113fd43f62fc85a30b8a27bc1f690fca59349cc4ff872125914b2e3b490ef0e554b2693989ff1ef227d421a92c793de4b1635385c520454b067a489f0a5630eac1bf52afa4e627fc2e1927313fe1e7c93989ff0e3e49d44fd92af13ee1a3431182e107561e6433083771efe0e043bb89fd0cda1dac46588c9111621e430d872b07d214fc29952af8e2227da944c5c90f3143ee939879f13fd43d61f484b109493f4e34885f90c4643ea7bcd27313fe0eac93989ff1fa63de43cf89fa9ef33de44f9927313fe16fc87a89ef0d4e3cda87ac5bf1e6e45844fe866d0b7e49d432f858313ee16342fc862321ea1da2441c883118543d687a88ca9ef33de47e9c68d13ed3de6170927313fe172438f87631fa616142c58f79087a27bc37989ed09664a227e9c2e124e627fc2e4871f0ec61bcc8b08fdf13fa27b49578fd313de10c494485830cb6199c32f879906da4adc95852b5919621f435952b18cda49d43b488cb108e21f422e86b701420aa415b8265139d4a268b089fd0cda49d49444fd38cda49d47e99289a56a163494452afa4e627fc2e48fdf13da1c7c25992a993de1a9c81152898d6639343b450098b16112480452738d1e45844fe866d25624a2495489f50b7a27c495792c10de249ca961c4e70a654b064f885bd22c227f493a92c107021dac4618f410f064b0c939d273257a27ca961c4e70b6a27ca960c9f10b7a45844fe927511ca23a481892bd13e649cc27684ef00623fac8898391072627a44e792bf838249b295ec4e71efd49ce8b089fd24ea49cc3b488c31e8216d43c152a9a2c227f493a866d257a4aa43b452bd91863d044fb85af20ad42b638b90aca51345844fe866d13de4a2495e89f520264a6c4f852bda2c227f493a84e713e63fe446a87b1253f1da43b588d5253e0e444f452b38afa3cf2945d11513e14a268b089fd0cda27bc2db927513e24afc46a92bd0f6227ec3b4870f25124acc94552bfa0ae27da95ed2b125771c747b952898d1e49d4387878311ae21e4944872aa5731a0c13252b7a4e627c2958d2af13e245844fe868f24ea19b437292b10b4649cc3b49267a4ce230a95ac9f70c461c0c4fd5273a2c227f42ca929b24e627b2958d16113fa19b43479275255e1e0c46a87b10ed24ac43b552b38b1a45844fe91230b2a27d44f6843d0b76160a958c8d5072227a494f89f5224627c2957c71513ed4ab63d988db0f11217e42f85149ee71d8c7b952a79e82415a7acc33f0e2a1a5493a92a70c8e19ac336867513f2273c3d489fb068a27a416c870b0396183c18789f10c420e041cb89eb1fd61e1446a88b511863d84395876d1eb215042c6929b02de27cc4fa92ab8b763ef2953c7150d2a49d49538387072227ac7f5901d13d2235494f89f5255316444f852a7a4ea406a952c44309494a7e3d8929f24ea447c4e788e911ca163479e81770e164a8e0e5926ca54316ec7ef529fa4ea0e5c94ed11f139d4a6e2c8929993fa45863839160a52f3fac948c64f06c149e64068879115a0bec27a872ea2c31e944fd879d0f4e27fc4fc916113ea166c33f877f070249e44f58399073627a494889cea52b1cb4949c87911414a4615b83450e1e4a4441183baa5230d1493a887925121cb2945c54113e549e61c0868f0e1e49d47f588d911ae23543fe880d1ec24a2c310860f036e429c4f4839d24f2273c32a8645251b0adc12050a7868a429a945c8d710f2236443e927520021cb44e78345251545863d289fb0f4e))) (q (q (ReplayFast.packedGroup 6 0x514023805b01f6034491d483780ea4c9c07b8c0d08aa3a1a363c0df1d0d175e287804700b600943e887d71072411c1f780d108f602e49b2405f80be149e203938080bf33d40a28047006a016c02f8e89085a181c74183c30a4e144474685d700c220dc1ee84ff0ba23a2a2ebc02500420064068808102d237d407180d51d0e324424a80c88a4f0f0c216804700b603ec0108019026e1f7c3f08809107a411c1f780d108f602040b48df501c63a1c363930c866310b4023805b01f605ac99c937501a2142486f41e38a2207862ec8e8c80bf4b8c9c0405b80be0cc46ab81e31ce607d4747805b084210b42138e851d123a0c0f092e319e907860f18e7303ea3a3c0f68e3f03ce39645db81e080b7078c73981f51d1e07b471f81e71cb22edc02d81e1a41e0cb4740405b83c639cc0fa8e8f03da38fc0f38e590662355c02d81e101f600ac5db8cf50c0e3a0c30281df05ca149c8688e85270a1cec37987230bad4e160f18e7303ce39641988d57176e1ba408b8fbf1b660a549c1c18f192143460128021003200ac016923f21a24df2293c1e31ce600ac17281f51d1e0cc46ab805f004a008400c802d176e3a249718e8526fa422c39185270a6d4b8e27d83c324324b8c1ee537b82d24c9a96cc2df1f61175e2ad81690bca37d474584ff031648a474684530bae3a1a926c02b03bd43f617286f2864b077c352863c85ff43f42a441e385fe38fc0f1937a85ff0cc46ab805b01f600b417f83250e4639640f48e8f26ea3a249be8e850a1e04dc3ef87d310124b64175830719ea49349c0c6071d054b6602f86071d060f0c1ee84fb25b233d29bec42107fd0bfe17f937ca6ff127c064537d9d1e07a49bdce59063a3a029bcd2cf0399469e23680b085ff0bfc8d35377a6de30329bac16b0ea24dda17fcbb7241e33d417582ff06a20d3c27581170c0e36cc74193751d124dde216855aa6eb0cc46ab805b01f600b492687d10fba04dc90c850d1d0a063c7468421262e32428d3cbb7241e33d417283311aae181430386f31d0613ac08b8db3234e059c9b9c1831be9469e1988d5700be016c0f080fb005a0d6c3a886391d120ffc27d8e850a1e469a198cbb7066239cc19183271cb207a40f18e8f26be38fa198cbb703ce07b40fa8e591c7e3a3c198935ea6e3008400c842320fd4dbe226936d81de02c29b5c74924a94da60778f94a6cf39641918e72a6cb032464853638dc60c9c1885361816230329afc60524a94d760c481851aae043c6d9535b89f64d661f38e82a2ff0b648bf5357878e106c1f3535581be11540525353810e02922e6c71f0b9a4c929a8c65b095d4d3e92a8140a69b0c7c740534b86520cbc3795349981a4b846485347883e0fea9a2cbb703124d0e9298c90a683023407380b0a67f041c0a0533d86420c64379533b8f8e202422c83d9001e0292460c08f11814c660849318a443012c9105339803200840405337802e007c0404e379c6e04a2184cfbb02510bfe18482ff0de54cd6204847f097d4cce22c80a49f4b10a4248851d07f538de71b8fba860b11b41f34093860a3e92048c091012619a27e5c1f71f954cc601483e6a47700d491d532f806a054420a923a87e30f0c30c83f0a65b095416340a7810a1154053532b82be466a994c0e71f294c9e01d80ef0101123e24784970cd14c96353879891530e0c45453238dee1daa990c2110f0911ae1ce846aa17742ec99093230b2a28c2991ca4f264316442c98a2c8937126c250866885030a041468668a63f03fc27f9228895b101403c882d095a1134058531d81fe0bcc08f424580f601f431e423f847e191c12241d58092103430c87bb0fea075298dc0ff02a213e4090908d0a9114a6294811302814c660b28128a62f127c1fd531583be009c063531383c6069c0dd5311841208043074005907a411c00283eea61f106c24f910ca61b10ac26d844d07b54c2e01c8411208d0c2e18592d8a613098413380f101614c1e0968129060e05943a953059e821e1a981c87d10e54c0601f803b04cd4bfe06d92fd810e028a97dc311066e488e0ac9222a5f3058c90652f781d60a2416652f5a3fa0a82979c07700ea0d6a978c07d00fe0d6a977c15b03494bb60b0812ea5a3142c96852eb821204b2974c34524d24062973c02501614b9624983fca5c720cc3f052e1892a47f296fc82f0f754b767b0836091db23b4477808091d323944748080a5b707f419a52d982c604ba96bc20104c54b56383877ea5a71a3c3878feaa4bb1c2c92e51a786b61c948d381368f7f1efc2a452d1882a11fc1f79119a23212fa967c6830c194b360af85232593107c2ad50fd906621a2298c443095514ae29585310de53f2e0d681cc9eb303c47ca4c2785ce08a41bb49ef8c2a080c30649cf8d12099a473cc271c9e08d474648e38e721d1437948b9a4a611d2201c0e921e102ee94c80bb117227d205dd27521fa27fc05d89f30e2e16d43c388d50f62447c4e788dd104e235c43088d91116212420189f911ce238c7e5863f0c8a19cc4f6843d1fe61a8c4fb89ef1eb24a0c1f685a50c3e123420b81e901b227c426f85130a2e150c0c49231078122e605d89f321fa27fc2da88b8a58310f42cc8586a0131bc480452b78cce08a411588c68d43138c2b640bb8d4227fc8b089fd017627b433992c113ea3f2c80c89f68177) (ReplayFast.packedGroup 6 0x1d0e23480b08baf480c920452781c61efa292cbb707e3037c1f8451d87f6124498b8e8709fb036464842699d0e0786012818b26ba3a34648849501da0322054c7430e6e4952053c0a70152355c6fa818b03c102a60538df5021e36cc0c381e0814f029c2ed8e8c814f02a474280a71aae011c0068e8f06623a1c20b816900ae33d401a805b176e144423f8269084a3a0c1e183ef107210ae3d7924107e303649a18c0c84d3008400c808101d2065464840a9814e355c0b480210032107c04080e91922176c0ca8e8c814f05a40108019021e36cc0538e85083e02040748c910bb6064c74640a7821e36cc0068e8f06623a1c0b4805719ea00d402d8021003200b40538e83084a4c9c0408c0d01a2021c91087c9014a11341f340a78096043c6d98417006a016c0538c0d010e037c8439354814f043c6d9802526de4c7c053405799ea050c02e814d028a05440a78df51aae3a24739810f1b66015c606808704d23a0c1828e85078602a4743833188520cc2182cbb7083e148c117936b0ab509a65db8425045e49543a4813f0ab508be39f8524815311549aa87c910620f6427f80a680af33d40a28d57029e39cc0a88e89029a37d402b805d028600347478025004203bc993841f084a10a47428e831d0e04e49b7911907e20c8c72c400d99ea008400680a9029a05446fa85d71d1102a60068021003202a4744842d0bae37d4117808101ce4342117c0210bae057c6ab93451be902a60068cf501f600b405481210fae20cc134844d045e3a0c20883de84d333d4293800d005a02a4973805b01f60344079932f1d0d08be07d802d015204843ed886b0a4e016c01084691d0e4cbc20a80d901a2038c6488549209237d4284815b1aae14342878e8d261e3a12054c4fb09f23a0c74584270609003667a8527181a02a400682691d12054421580fb02421f5c02d851d09fa4ce474480db01be034c6fa8e87045e3242215c05b01f6101421586c72475147607d815102421f5c293805b01a213f698586031d0509a6293805b01f6008400c842d0e8e180c74182691aae051427e80810ab6034491d8407081e3a14743851d107913f60a2805b02d24b8c6fa8e85080e48f2134c42d0a4e016c07d80210032057c04080d104d248ec20392cd1d0909a60878db3010e0064216802102be020402e814d029e37d47398331106e03a49ba8e87192214242918e85078620a2006ccf5176e00340a28151029e355c7448e731f4a4952006cc0d015233d407d80210032048400680d101b6037c0698df51d0e3244215833101023a24117c15b04d208bc74242699aae1f443ee9218845f009402fc4930191003660680a901f633d4293805f1c7e016c016923b080a0034226822f08224d62117ccf500be38fc60680a9001a113429380fb00b648ec202802d1d124d64202802d176e101c2078e851d0e48fc19892551bea483c6ab400d8a4e03ec02d923b080a04843eb87ed0f96008400c802d176e0294006800f010e02146d98c91021e045c08a8d570de608bc744923f1d0a102474380ed010205ac739823b85e606ea117c0fb00b648ec2028121006a00b499782691d0e4b9474240a98a4e017c71f8cf5006a016c07d802d176a2ecc5db87511d12054427d84fd09f213d47418e8b084e0f9c301844d08ce3a1c06f8415208e1ee43de80a90fae1f1c427823b045e047c05282ef010e02246d98117022a1bcc38687c3098e1a4425f4527808e149c6ab475180be38fc67a805b01f600b45db842d1f3e3a2c27f8e830c060f9c87e872524b21d446ab8e73028a1f6287ec44d085a017c71f8cf500b603ec5db935f1aae051487e816902d637d473980db240143f65db842d004a008400c802b0ab6422c39190fca6bf057c914d2550a4b14942ad4f9f885a2edc7cf8d57021e057c92c8db30ab6179c28f8df5030e3a323ecc2f3023e1f64408834a9f3f179c6fa85d103163a322ebc42d26f511b627d935b08da3a0a134c40b0bad097e12f865d04d104e623d848126c9017e67a81391bea017c3038e8309f613fc74480a78bce3a2a02fccf500be355c9af8527027237d40ad80a700b603ec01280210032181c91d8e8301a202047cf842b1d0a3a1c91480df089a4d829afcbb702a2053c7448e7326be3e9629293748a4f00b40258e85027e4df209cd38100be355c01080191f4a149c743842b02720202293cfa5014e017c6ab810f1b6633d49868e8902be10b4293530d81c6053402d80fb004a13ec91d804b008a061c74292d999224dfc7464fa599ea017c6ab810f1b660534053805b01f600b403c807501a2149c74484fb2476012c02281871d0a3244746852f262d149e02f8d57176e49642ad852526bd029e02f8d57005a10142938e850c0e3a0c208840f1d123a1c0af8523267213441fd405f805a017c74284210c0e3a0c0538411081e3a247438fa5107b3a34198818b1be90cc60b480f72671029e02f8e850c0e3a0c2108cf5028a011c01a805b004200ac41e930d00ea03443de87c90662483c6fa932701ee03a46068e871922029c11692d903994c3600c8f9f25c705a46fa920f884200b40c58e8d0a3a4c5c868d35d192120f602f8e850c0e3a0c67a8e89107a13ec210814501f600b486883df105a1f741ff8509026d4346012844d0162303422c84551d1617a4743483d89f6)) (q (ReplayFast.packedGroup 6 0x3403f805b005a143c2868e851d1a0fec24f931708f612446488e87082a10146d9810919ea00d43de87c9109e00349ae83dd1be910ae22b810b810a042a202c0a70a1a3a342878e85005a003403f8509262e4e0a0f0c0d31819029e05381e10bea37d21f8c00d00fe00b427d84f926b61f64741410b81a60292053ce870216052c744800d00fe01ec5db814519ea0524739813b0ab607846fa81091b6604340988077004a1c8c05385db0a7908ee340860e821708ec67a81091b66042c0068077004a063c9b2410b8a4a00b411d8cf50216043413483f087ef092c33443f188f604246d98047001a01dc02d80fb004a029c7428005066108ee01a8047001a016c1f887ed0a4a411c20b8e8f03fa080c1048e591c7e39cc0d3823a87e31f8407d813687bb175474583dd181a115c04280a487bb01dc3a8920683c3011c02d80fb005a051c0c18db3022e04540848cf5006a078474380e304d2437a198c7e1026d015e19d80b0801b003408481071b66355c02b9372860f11ec1fd4269880a105c2048e8f1d0a2edc20784151d060c1c7444057801a058402b826926710c1e301923f0de509a60848db3020e355c074938282771cfc3a48fba80af015c2f98e8880af01e400681071aae04246d9802500ae3a14053c191031e4b6202bc00d014e3a1c09d8e83084e3a3c0838d570a1e052c2028079008e016c012805710ca1fa49208c0d1f2a08b497682eb0a9a1ca47398307037a38fa09dc1071aae143c2028079004a0f0c09d883902720fba09dc039020e355c0a5804700b62edc21540a7801a05840838d570042006419880f726e23a240408e830296101420e8e850a1e0f0c02b882d07ba13dc2f58e8a80af00340838d5701f6480a006c05b01f6008400c8cf5001a3a3c02b80a71d121064134813b07e2056c1fb8e8701ee4dc40408e83083a13ec742804b24750fde13483f102b6029c7448cf507ee13ec7418467009601147428c91083603a499c446799ea09a40878db307e2029c74483f702760034747841900ae00d402d802d0f721f1c233807901de4d6c606844d26a5119e67a80fb004a09a40878db3014e3a241fb84fb1d0613e47458057001a3a3c20c805b027600d482387d7023e0bac3dc87c70056469c6068087014608b40e68e3f05e64d3473943f784d20fc40ad813b001a3a3c0538e890832015c67a805b01f600940108019247604840258045000e00243eb8e8519221f2c41980e90102106c741935526ee0f621f8c13b04d2003474780a71d12106402b8cf500b603ec6fa83f11d0613ec79f923b0e5201249b343f1821e36cc20c805b01f60fc491d804b008a061c7428c911d1a14bc98743f1821e36cc27c8e8b030e174c746413b84d2029c7448cf5005a04ec27d84f91d063a2c1f88df501c6036c7438c0d084611b21f8c0d1004a056c9b891a70a4d0f7e07180d501b64d24743413b82763a140688269001a3a3c0538e890832015c67a80fb004200641ef808102ba056c7398df50e52038c06a80db0a963a1c6488c0d0a164b8474643df87be01f409d8e8501a209a40878db3001a3a3c0538e890832015c67a802508463a0c1e183f1181a12b441c83f707de11ec0648c9101aa06946fa43f7804a33d402b80a71d120034747841904d2043c6d9813b1d0a0f0c1f88c0d0a163a349708c9101aa177c6fa43f181a2034c9048c910fa2032441c847b092a0fbc2858e8c87bf2edc1f88e868277034413480a71d1233d4012802d08ce0f7c09d9339083a0fdc74380c909f9119e27d84f91d063a2c20d935708da119c293c6c718190f7e02b8cf501f604840688269001a3a3c0538e890832015c01080190fb621ac1ef8e83083602040ae8e730a3b1ca42a743df81a209a40878db3001a3a3c0538e89083233d401683df1bea4c3406a8e8719220fce20e849307f50f7e3eb883304d203440068e8f014e3a2420c802502b64ce420e8e8701be30349b783de84d3003474780a71d12106402b8cf500b603ec0168d57008e09a474184fb24760fcc284850d0a1e3a34742849f8a3a107474380df01b23034648849f23f90fce09092030fa109a66ab8047001a3a3c0538e890832015c67a803500b61f0c3a38df507e6149c13443f388321f743e1804707e6175a3eec7c3008e00d402d80fb08463a1c07190de87e713e47458419006a016c016935b08da11342338c0d1d0e036c9209221208e20e43e4884f10d20294263854d001e188c1f945d789f23a2c20c87c3008e016c07d802d1d0a106c9ab846d08ce30342eb8e868f87011c01a805b01f600b4284850d0a1e3a34742841b07f6147423d84910f7a48ec743884f26b61d4622684be8e8f003474780a71d12106402b8cf501f6009401087511d0a106c3a38c0d01de469c9938e8b02ce13e473987290a951d1e3a88e850836355c023800d1d1e029c744841900ae33d401a805b01f600b43e18e7302ce4ce406880e90f7248ec64887c70e8d1f0e742841b0832016c07d802d0e52152c9ad87c309f23a1c3ecc4671d151f0e02385d68a970484846854a8ea3355c023800d1d1e029c744841900ae33d402d80fb004a00b43a892190fbe1f743e9812109f23a2c8d38c0d24823a1c211846726b51d4620c803500b603ec016807901a203bc07492212476303464887c90e8f4d6c042844d0149) (q (ReplayFast.packedGroup 6 0x16dc05e83ef0f0547ce27392a0a3e30b841be51e5804e00ac0be47718866164c3b851d1a52a1ad28d3c027043a4c228b4d1131fd50e26169838924f904ce0238132a2bf1d8c8b4514f8ec6453a001c40b000507560f481d4800b012c002515382aa47c2446c5ad1119434e3b190d2a1ab014c86a4fd387063f4a41dc4151075176e37e85da8a9b19b42a6452f8cda14ba89fc3852641069e38781a6a267036c99d51198d364a0a886c56f256543f634091d08dab192436a481b8b5e206a28ec4190a391cfe027873e864b07f419241e3888e078a7a2c5911e8917ee212855a878b17ec1e2430b81e20c2a236c39908d905660ac933ea1b30d4490e45a58d2e1692261c0d9098512f607284bca0cb19b48af4e3f8b7a4192425c7151095155638d8554914b1c54452428383f20a0a442c03d110927ae05d89ea81cf039c71f408d811a4ca2868c161241942ae385913ea14f106c886431788360c5a84ec38305663f4a843c1890316329283fc391056642ac90f507987563d9a3ecc2df0fb140f637d90a688cb48ac23282629fa742744544fb78b5a454a7d2cf8706c13e7e189922306713e5631f864723f10c2e0ff8251059d058e0b1830a847708ec1f34e8f882a03943d74e8381e602d272cc6850efd0c2e18583089c7f02348fe8bb78d56031a198c6ab21e1000e025850f23e600140018330976b01fc03c82cc9703011c0a587bc96cb1c0c3074ae78d460b3243dc2270532436224ac0ed092a436a434c6a30d9a219632d84aa9083154429a483d81fe05448f2483b890612fa41cc67d0d9914760ab851c87b300e441887bd00120f6241bc0f103a520b607590f090531f2c43d47ed8d5e136a3f4c3c907cd1f7e69f818518991f7604e809b0cd11d0e07987428fb30b7401847d1815600c23e1c6a3087219ec3344751918e1d260bb80308e8f19cc219859308b51cfe0ad907e85ff103c27b845305fe0f6239dc76320f11b1e33d8439216e177e14092c68bb7165489945d78862116a2a6c2b7223e152e72686b68a5f0acc35a4527883a0ff2292c52516ba16b45c045258b6616a45b242a582c2069214ec2a50cc20a7228fc69304f113f635386a915cd12b62fc868d10e9127e372877e892319fc96a446d9f721c2432e877e88cf1bfc9394107820e11ba203c0bd19250c1e0ad8307028213bc2c143f5838606d21f8c68108e90fbe117819887bf03a486d430782b60c16294919b0b1109a627385c90b0508be3f288da83c700a401684ed02f616220ebc0ef03a7023c7ca41bb8e3215047e941a78dee49ca09dc221013d04e681e8d168243332479584811e45041e3448f9508e1029e7a08ff880bb0514909405b9f6e14a43794015a3ae129a009c3e726ae0f24252400d976e003403f807b014e355c0098509002a3a24054855a802b004c284805d014e355c0838cf5006a043c6d9800d00fe016c016801502420fc49ad84f91d0e1134745846d181a037c9a987c90f9a1ef4429804b097e0c1c7424015881600547424121814e355c00981211d0a142c746805d0096041c67a80fb00b648ec1ef85e11be90486016800d00fe004c28483fe82231f1c9a9408b8cf2183a009c0a71aae04fc00984671d0900560538d570222044c006807f005a09a474380151d1e10642098e891d06148c90b4015805a029c6ab8113022209a4743805d020e33d400680fb03fa080c1048e591c7e39cc17980151d120fc409187d70fda4c4a00ac0a71aae04440898bb70e764b32009c0a71aae0444089800d00f601fc5db80130816101c2068e891d063a3c39d86032451004e0538d57020e33d400680151cb207ec73981f71c7e0bcc02e810f1b66016c98e87d10fae20e43f6808b1d1a004c0068077004a11ec24293648117029c6ab810719ea00d402d804b00ba003400a8e5903ee38fc0fd8e73021e36cc98e87d7208e01dc01283df1bea022c09c85df1d0d022e0538d57020e33d402d87d70fda1f4441c800d002a39640fd8e7303ee38fc179801387de004c0dd4015811639cc02e80a71aae041c67a810f1b66003409082031c7e4c740068121040638fc0d38015192201dc01280c704d6016c91287d082430054648800d00ee009406480c704d611ec02d8e8f0c320fd40eb8840811700546488025001a01dc063826b019211ec02d8201041238fc74781a703a500560068077004a005409c84851d0e3a342ef935d1be900560538d57009601740838cf5006a016c07d801500260fbc41d88390fa61ebc06a80d91bea3a1c09083f10be23a2200ac04b00ba029c6ab810719ea00d40878db3001a016c00a83f507de18641e18e8f1d06080c1048e3f1ce6022c82387d72639022e0068077004a0364069813a802b029c6ab810f1b66022c025805d020e33d401a800d00ee016c07d8025107620e400a87af078603640698e8302773a1c3a18c0c80bb029c6ab810719ea043c6d9800d00f601dc03f805b004a2edc02e8151029e3a2473981fb060a08bc10082091cb23a1492a8e3f1d1e069c3a4855b0a12147c746813b0326324209dc0c9018e11ec13581d2814f003403d807f176e029c28481e3028a05240a58cf51ce63a2409d855a88cf0034016807f07fd078e006802d00fe029c28483ff03c50f7696f862e83c7029c1ee8e8903c63a12202c11724290f760538509008e) (ReplayFast.packedGroup 6 0x16b44474bbb9776062c9c8c18d18914e360e78896a7174e2c0c18187063e356a9c5cdbd03160c7c693521d8c461ad2462c5e10b8a170c6fb81850306324c4488d588abf1e7446283ab0abd3a2626484aa977739f464b831f0312356a5d5cdf50bda3a2c6fa85f321a22eac744455f8abe2e9c2af879d058e279453d89fd0ce21a4c5dd8a6d0b7e4d225ddc20d17762ee43ce921d2716292474a85cd0b52298a1bdc22506f54dc695b900906f94d9e74681871b653b4e509834514fd23164f282b714f5157e3ce855f0ba63b4c462937315f93b4e9b982c6918b157c2e988c506da2a449b9836d1d2a1c8499290e9267d157e462837106da1e7c3ce855f0b7e05e42e58ed326e22bf4354917905461c7c86d807900ea03a4076855b0bed3b4e16386a922f2415438f81f91da64d9a9b8c8c506da157c2df85cb02f22a4474a9373019e4cfe0c68c928abf157c35488c5204a0dc41b6879d267e0e9a2afc8c506da1e741d3879f058e2bf45dc8bbb1d264e3474a89e513fa29fc5368a750abe29ec10686710d264dc29c6c37106da4cfe3c785c3267d23163ce88c50ba64e329c7c54114c54e361d382db27130eac1bf93858cc24092462c79d14f61e741d382db23522bf416393850b7e0eac4625385a70a1e741d382db235227944fe8a6d0ce24e2c1d59388a7171d643ce87970b8a2ee492c8a48a7133a542b08db4a70b0eac74951a9875a46a2981c4e12709076e0ed930315054e1e8d680f4a6074c0c53e5385886615aa981c39b174e4c0a9c1c09101614c0e10f839b0d0e1e941ae916f0b1a167c3ba859b270605bc9bf9385055207fc1668079200a0f9c306862114de27ac51d84e10d2619bc21993030d694e1610f8265240e01e48028fd0a707087c8f85381a3e605f29bfd309011e099a103c207059945be1cd849087930f2433440f181e202d27ebc6590cbe11ba7adc68524e135ce34986b499eb28ec2c78a6e8caf32b470b81891ae5076e0ed865715052f060e2803089e30f8c2784bab89f233d232bc707092239642c685d30b3617b45d382c7174e2f1c1ae865702de29f44f38a3b14de27ac219875909c21ed4439856a974f0ea47ad47b5900619c4349820d1102147c5d5818d1781195e170835d23560df41058a7d13ce28ec53789eb0ce210cc3ac84e10d262e9c7eb8dfd1756064c32b87b504f13f5e0c2818704f22f048b74ba78eb22e9c7eb5005805240120edc1db07322a0a7cfc671041a225c12081cf036e3e7a548cdf70bda4344548537b80c2214c25f41db83b60e9a20dc60f0c26106c1e3868107cd076e3d2828d03b54d6e03c807d03492a467498cf71bee13e42f98e90851b28541a28a8083b70b843be87a50cfe1c1c1c0876315220db41b892eb03b64c44829835b02d629f44f382b71d2633dc27c8e9083b74bac3d2867f0e0e3afc68084ff09f23adc75e85d90be610947608e0314fa279c15b818d1cea3274163828d26b6076a548c35d23562a429bbca8114ca4a3e3898aff8a821cba548ca7d15220eec41287fd10fa279c4f586710d26083435a82410c424a3a548caff15210f7620b83dc978b2f1445a537583f6077a9b9c6a920494c0e981856a9faf3f5c2b553718c464b629b7c0f303a50a7614f829d0d56436a9b5c15f02814d9e9b382cf01f217da9b3cf3501eb03d40d24ed39e6a3b4c2ad53658e2229da9b0c54114c92f1e4f38aff856e0aac57f4bc5978e2f143e05059813a023c23a4ed380f24162683ced31a0e13ec764535fa6ae183421089ee90af215c395535d81f20b3a462c8c50cce161a548c2b3152140fe3b1837f0de610140bc903ea6b719a4221843d0892111c82a83e71f96185282ac29f20aa0a9a192c2e723ca0dfa0edc67f0e0e479485e934d064a1c8c0ed935d26b60ccc087814102fa3cd404a829ca6bb19a404e817d021e0a7c829833283b7076c7e5930d8c7a183a7e8c3e713df27bc31e860c864b19fc383930d00824d34379840520060f2c33484f126ba0cd47e583251fa14d76383867f269a4c440e6835b1fa204f4192833ca69b4c3403f842726994d6e33f870725e24c4483081cd1fa14d660ef8332a69b073430753499ece198479b53458e221a34311861d21f21cb29a1c67104850726170870b25b607241818f5d06694cfe38582db0e76468c1bf533b8d2e0fb4446861e91571d6427088aaa653183c7ab8614a6431a0c127931f8c1e185498ec4271f854b6e3078615084e3d5c83092daa62f01ec0fd8129062506ee37c81baa61f4adc804837ea61b18544f781cca6170b848d584e702f213b47a881dd00614b9e2d68566a08316d482052e58b5e1e1a971c4390cf642dc0468474a5c316bc3c45103a15a138c2d3910311a94b7e04780b2a5b3400443a889c9cb3167c72c5125843a449296ac2d903824902959c15d02814a86310833f0e594a5631086b4a50708947dc527da1d2033c04b837ca4b31a7c155820d2439490611181dd036948fe21e8586a01b1bc416f900d0b1514be349852ea47b1124018522989da111c2c15225887a3fca26bc1c10369134e26b84d2a4431a8c2de84aaa43b10d48b79158a43319f490bc21f04c148568f29248a42749a49694fa59186193c7d2520f843e3d9a901c21b0cfa19a2900c5af02ea1e243c3864f0c9a1b5c7bd50298cfa110c81443ef8d3a))))) (q (q (q (ReplayFast.packedGroup 6 0xe8435787ab0e120f8472c868516362e445c782110ce20e0439287fb172a04340db82410ffe229c5cc410d842219c416c875b0d5e48d4307831307ca18f453b807b0bf21a34094920d25b24004086842f113e16247b08f4714dd1fee3578725069a0c0c91a8f570c1d113e91a83d510ad0f861d08b1b17222e1439286af0f561c240ed849107021dec1f0844f13ce08445ca867105b21be45cc88a1113e21643fd8241036e2e249db84e103c629ba5ccd0010d731a3453b444f8e1212441c08cf513ce078c3388211276e00fc0db81c504821fe43ff88a7089e2e5435c86b50d161d7449f8a3b0966292c71f844309de19a41138030972b188c53b444f842219c47c3875b147627fc34983610d6e1b74227887497230adc1d08b8f970a279a5c4d23506260f5408d8506970b1c9435787ab0e121a1c1ce8b0090af1be430783130c42046c42b4b7f8e263e625b4cc1b08a630625b1c7fd04850f8618193b7246a183c1f0906090af215c2824b358642058a078ce8b01e23092599c4b30d652c6e1d081db14512c0616c90ab24ba439c9888f5695b319444564acb87062852564c1cb277200a49844ac18e3222b255bd2cd094d2a6e16c870b03964b6a455c5f90e2222aa547c62124b9135e16e84d6918b150428148b98d4e11921d0c1db11721e7455b83a10f3e1e844628b3517322c6c565838304220adc1c488191f0e200c40f83bf15920b1c5808e810a3e1e5c0c68e8c918b1e7455b83a116c623141698383153622a41c491af151e05d46db8ac095370d1437c87a10f3a205c7c3880d103e0bec1dd8afd15220ebc2e985d91dbe13e476e48c596c60d143ce8ab707422a6c1c78b6916fe05bc3d0879d16662a6c15b82c715b22314349820d23a92da65b18ab70f3a2a6c1c7834516d22dfe3d0879d16662a6c15b83a10f3e2a441d7938b20a63aa25b4c7a10f3a2ccc55b8a9b056e0e843cf82c71b663a04739938b17564bcc18f90f117752ade3cf879d14fe1e843ce83a316c60d149e0838314f642744fe8b69235e05bc55b4b69868a42744fe821b0d520e0c40b8f87101a207c81e83bb036e0aa4130825f0d124d041d7918096c71e7450943678eb621c443b88ad20be194c1b34b318df249e2593c42507cd2abe2c7930291731e7c3d0879d03b622e459882c7155e2cd4565838504222b261d7872115222cb42d185c30b7e2dac5c48b2717292abe3d082c705521e741d7872115222cb42d185c30b7e2abc5998ac916d22e145c8838504222c9e21a8b6f02ea3dea557c3af0e422cb454885c30b7e168c5938aaf070a19c41088b6309c205d47a38f7b1032193421a887d0d6a188c5b34b6396c62dfc0dd8b8e911b0fb444685a496632cc445c4d039d8e340c6834b318f421e7c855931d24b92cb62e2932489af087426b4ac78cb6199c133446588723a221e4c21b08ca0f2255bc3af1522371c2df93c891731e7c3ce8a7f03b622e46dc879d27820ebc54885d90b8616fc9e4938f1ba51196344821b2156072c23243c98d0642ac1e493b8955f2adc55781bb158d2c9e54885c50b862c9c59681bb16614e2e3ce879f166a1e5c2ec85c31d2215045964db99172076c0bf8db78b7e2a426d8c03f0076097a548c6a9075e3cda45cc79d03b62a4445c89fd0f3a0e943d08afd27824f0c10a8db3118a29ec34991d49173076c548879d13fa1e743cf8a7f0f3a1e8453d93c1056622e42df93c521564ee40208023005200bc22388c6917308543ce93c927961a24536844d1b6a1e543cb879d0ebe200445c85e50bda17a46dc8d971b6e15142a381a3271612fc49889351b62213c1a387bc91732924264843911723a229e5d0bb0b4236ea9e4c17514d947569b38e8d077e064c8ea8824a78f114435b53c58b7e4b02462c79711894ede91a93b70c1d2a460ed8a9102fe16fc3d0879d15fa0e9451393c3001a2eac746817b012a063464853c3870a2792548c79d0f4229ec0ed879d13fa00b41598a91277100b6014802d02f52a460bf85bf0ebe4eec353879521d22a4499f8e94a7831e7451353bfa15649748bf93bd87964eda9ddc17f0d1210f47ef8669022e08840bd51638e26458a9dcd0ab24ba4ede21383e6a76b13249d9c43908e945de75284f919f93b3e3859176983b3b3c22a8c1ca76319ec2964e019d6217b470053af87022e9a9d6d2f31f41076e0ed87a10f4e2a0a9d5c07b00ea0b129d4cdfd1b2e064469d4801a2b24e5480788008abf19dc44041db83b60eac2af53a79a8e065463d53a59c7213e471a4c7398e634fc0ca8e189da7115c2634ec79a0e13e427f8ec68abf3b4c15493a50d52157c8c091290f3e46ac04a82e10e423cdc2e285bf02fa436c08792f3066d4e96769879d14f60acc4fe4ed38f3e1e7476983ad0d523cdc2e285c31492298c53d8a7f037629d29d1cc7d1a92065471c53a1876a4e7e9cf8d75031a31329cfc18b031232ba682d087273d340e68184f71a094e7e7058d3d032a31c2843d0871ace06346254ed387563b4a9ceccd119da065461c539b98062f4c0ca8be89f87087c16d839706f93b4e2af91290f3e1e749ce91ad176a41447e18ed327363b0a9ced39d25e241849cd8e96a73b3b4c73a539b94f629fc9ccc62314e944a61cb9128a72f060c6b04e9d9d4e3a9427b8e9ca72b13842d684350ad940ee348903aa727) (ReplayFast.packedGroup 6 0xd2413b81050b4617147ec8565130a194454a410586920d1c37e859109c219b43b488c910b20f6c461903510f2232c43e888b0ffa141c21b8651020a15aa328c2b70726195432684352686153480080df0c564dea21bca91150909de1a286fd0b221384336876911922164465887d0a5e188431187290a020f548b38b08837b040408686fd0cda16443b488c3206a232443c880b1a0e2c8c16b810d0b221bf43368769118640d408088c910f2202c59181ab04d60b1c08686fd0cda16443b481bd0566232443c8d070eca09dc54c8393074a3a3213bc2b3119e209c13b410183562b6c226810d0dfa19b42c88769118640d42708833020210dc6d985a30f2e174c2f085d90aca193427e8ff70e523c1227ec3b91c3d10de37e866d0b221da4461903509c215ac2b3864d086e10d42d18ea909f9040637e859109c219b43b4844d118640d40808f491cb215aa080c69309c2164432a8651086e10d40804833821a1bf433685910ed2230c81a88c910f213844058d07106620d40b78db70b4617142e18fd923562b8a41ac56b0ace10d42d184fc906704342c8826b05660b1c41987970ba63a4a419c10d1b6606f634986fd0cda16443b488c3206a13842b585670caa20d20d5cadb037a06aa082c10505ad202629787c18c421c9e92e8b088a0f2a444b143db806a00e428342d795222b5a0d5c10d0dfa19b42c88769119221e427088c31196222c43e81ab020a288213bc187078106ae37e866d0b221da4461903509c215ac2b38655085e193421b84351b721644270844d0dfa19b43b488c3206a15ac32a864d0ca210dc21a81010ace3aa42178bb282030d1437e866d0ed2232442c88cb10fa200c46187550a5e0acc31587290e4e1adc28085030f820f6c080880910660b5c42681ab097e036413b4db98dfa11347548bb3106b1bf433687690566233c41388cb10063a020decdb903791fbe15983bb06170e0483c41058eaa17e434686230e221874683852f0f8206ac1a28347020a07443f982d6837b2b6c344822d089a043437e866d0b221da4461903511922164465887d09c215ac2b38655085e193421b84350b463a241a283471d5213f429782b30c561ca435b850109620f541ed846f08e620d440485e50bda1fbc42681bd097e038c6fd830b1bc53aa63368769119221e4465887d1116188c388861b1fee1acc39582bb25a13a2637e866d0ed2233c41388c910f2232c4018e8889fb13f48124e899a0e2ecc1598e818782063413c4d078c461c443964cf58d021842591c5a30b8a170c7ec8b22976713f43af8bb324562b5a5d9c4fd1fc52b6e08686fd0cda16443b488c3206a15743b285a115b6341c67a8e811b662eca740c5a30b8a3f645154cf595b6341c37e866d0b221da44619035111e168c7408a9119e93a0637e866d0b221da44619035111e39662d18db382de36da683c55d0eca168437e866d0b221da44619035119621f42708aaf0ad6159c32684350b461d946838bb395222a4c1d282c707260adc7454adb95b636cc6dc8a170dfa19b42c88769118640d4465887d111e168c5488bb3177627aa6dcc16f043e0b849584db38ebe2ce639093be95b71bf433685910ed2230c81a88cb10fa1384557856b0ace10d42d1872115222b6c1d58a1695b72cb456d8db3167136de17093889b67188c2974d0787561c845968a9d1672188c8004cf58dfa19b42c88769118640d4465887d111e33d415b8393119e209c0c383be99eb2a142978623153130961c9927e98331c2c8af4bc587564d225ddc34520fd2ece566852f0c462c22580c70b0d062c025d5ca8f0a5d2e6610f9078972b05d49ca4b918d221ad2560c5f915812e3e7dd812c8d730b8c92043a1888616f42c3410d8742043435c87a515012e26113822300612e1625985d696ff10140bd4b338e0a461258dc21506c92b2e27d8e3291570d3c82448a78bf2215e34b8880821b0e8408686b9104b1e9c53e46b987422a0a1f2c4e70de5076e2dd92c2821b1c941d086af0f562c6c08681db0b1a166c3bc877d15960f9450a834505a61ae21f2cacb05520adc1598a1522c2279c10d826107ca29ba0edcb1b03b60e840868a15068a0b4c56586b9972a0eec35c88210c8e4b72384c6f916fd1ae61dd8825104221f47b092910d69076e0868b1b0e4a0e8435787ab03b61ae4384839f09211c2615991610eba1be49288a15068a215c3848a6e90af47cc5258a65037629da384cb950e1222dc9b2872c8e130b4c3848a7690171be494747fb89be3ff2384c6f911551ae615b83a113ce0e8458d810d0e4a1abc3d5875d0d0e1fec10d86b90ffe28ec384880a908b1a44599480b8cde2b2c37c8725142a0a345ca8a4b05a61a4425986b31142227c4068879108a0bec39984fb0bad1c263378acb0df21c945ca8a15051a292c169869109661acc450880d10f20bec27c87328d731abc5ca8cf50e4a1eac38386870df228541468a6f05a6138435c93650e111ae650a8acb0e4a4bc435c83e5836e40f41f2880a8fff1aac22186688ff71c9435787ab05664582384cbc50e591ae6830860e87c30e0c81e410d96361c941d086af0f561c245c88b85021a16342cf859b0ef21df44f38b9514de28ec21982110ce20e143ad86af0e4a0f8498f81b704821fe41f2d0351f0e3e421f0c67117661ae496c410d8e4a)) (q (ReplayFast.packedGroup 6 0x1fbc2e985c51d26164455f919916c11fbe33687eb1196200c3f78abf0e420b849c683348fdf1a4c159866d0fd6230c81a88cb10061644270872105c20cd46db81cf02de15ac32a82748fd71bf43b4911f0b222afa393c187030a159432a827889e31e7c1d584f08c3b420c25f4507952227ea278d12909e2230c81a8a6b0b22141c2d185c51fb2291a283c7211b6e2cb40b79395148d13c633686fd0ed2487c40241bb8f3e1bf40dd8a9513c510de37e911f13c506ee0dd85bf043e0eac9078a91070227ac37e866d0ed6233c41387ee85471bf43b481c98b2a28da0ddc1bb0f3e29aa0ddc66d0f3e1bf42c884e10ed2230c4679035104e06ec1d581c90b4617147ec8a951559072681a81c904ef1c846db8a91165a05bc9738ae883930acc9a48381077506ee37e866d0b221da4461903509c21e7c10f83ab0376168c2b3816f1ff506ee37e866d0b221da4461903509c21c846db8b2d02de15ac21a8a4683572abc0c3888e8203043433686fd020209dc19f8345035607240dd88cb2646447c1c08a1f0546274a185c1ad06710a8e2df8fdf0dd21bc437282a325f628020ddc88b037616fc7ef86e50de21ba41858a9110fa222c37e84f1086e447c4648879152e2b5a278c87d10061ff4297862305662a6458483931f3d0c2e2df8fdf0dd21bc43cf868905460cd40e782d715362c22151c5bf25821d7c3ca93ba837721f43af8b070e4206ec56a852f1756188418586810e1645fc30687970b863efc27841bb952217142e18b25165206ec59741c983560d1433686fd054607244659323223e2a7c1da87970bc217642e185bf1c3a150455941c9867e0d140d582a30eca07242df91f31fbe1b9437886e909de45e41d59349066e0cd41d38141244601ec18984bb835a077a0e4c88b067e0d14151879f0392168c3cb878f0b860b8419b83350262073c16b86fd15762de488f84df0e26150442f42d78d1a188c388861c839321f42838acf10fa141c13583ab162e1c846db93490d020722151c2a311962b8a151c66d0dfa222c43e82a30b7e1f041c083970ed6232443c898514190a8e43e888b05ad06ae1a48347068a19b40d582a312c6232c39385bf106a21f4297862b0c4621f433682b30d261adc40187fd056619b45908a991316262425d47278cda06ac1a282a312c6232443c88cb10fa0c2c2e18ad1165d0c2e43e8507165d0a8e33686fd054616fc18588cb10650c2e3af830b0e422a449df8acc861721f429786210c461c9a151c75f16722c1a0d5c66d061606ac46582a30b7e1fac5424a978d1a188c388861b20021cac38483e90a7e20245488a888fd70a8c2df887d067e0eac39082e1066e40946db865f0fd63f1c9958aee8fd7179457744bb89760e4c10688970f7209043f59312854721f419f866d152e1e5c2ec878f0f2617142e18aef05c20cdc56e82252356466c03a8f3521b60a8a56eca8b15ba2b9415b903a95df09ac159852f058e1ca47484ad18d1a188c800870915652a5e43e866d0a0e2a5c567ca9115ed2a5e43e82b30d261adc1d58b4509661c845968b5e8a0f1a34311852f20022a44545430b868a19b410f830b11962324445887d10f2141c2df8985075644a450649858dfa1a3431187110c3614bc395870907d214fc1d5912910122a4456748098e3e4b0a283c66d043e0c2c465887d11160d1416bc2d7075644a458b42d7843e19b434686230e22187429786b5039e0aa416b86a9075a0a7a16bcad1075644a213bc101021a1bf4283827705ae26148f988090dfa447c4e949858dfa2a5c88f88c910f2341c59742d784ee1bf450f91f305ae202646488791016341c59542d78b7e3f7c27792c10b321bf455582d72526202a16bc66d26460e0490f9229130a0b5c90f880895b7287c555d1f314392616344868d0c464d1435a86b3039e0aa42588db120b223d450084d7006109de13b85c50b8616fc4c286fd152a2aac55981bb157526162df85c30f2e19b437e920f07021dac46488791016296a13bc27713092a7e54f9322930b19b437e8a9f15b61daa13bc21f0d1219b43af86fd04ee10f48f987c10cd20e04354876b1192233c43c88271016341c3f78aee84ef1bf457188c9119e21e4413880b1a0e261413b4ae3843e19b41854a95a23e40ac612427795ee09dc5bc47c1843e1a243af843d1fbe19a4378879506ed141e080810d0a0e1f042e985d90bba17142e185bf16522c7c59285410b2a12cc79447c18cda1d7c37e87c112c6232443c880b1a0e2cbc16b8b2b0e422eec273917f16111f063e08835952227aa3e0c83510161d7c83f87c1163a2c1438f93be8f8341fc34982b30dfa20d468385950f823fda283c66d152a170c2df8ae3116e1ec4283821f06152b8e37e880b1a0e2de254ac66d0dfa2a540d58adb9192233c43c88271a0e30944ef4a9f87022f120d5c6fd0ed216540d54a958cda087c18588cf104e26145424a938d061842542ca910175261610f87ee86170c2c99149638dfa1da488f8595152520d633686fd116e1ec4419c7690ca3165450b45078dfa1da488f8595153d09de38f9178842f12ec06d86b70c9a11720dec1bd0bda17a471741bd9e5e17d471c41aba23e2752082c655042e117c0198f9a8203043433686fd0b2213843b488cb1192230c3fe887d10b240d456d844d07b606ac08081bd068e) (q (ReplayFast.packedGroup 6 0x1d943d5827705661fcc4f547f78aee4aea3f9c71d05c20ea484291ab0ec629bc49d817726161fae38186f28fc718841ea860c8ad70e041c887e1142a29bc0bb8705254509de0018a2904ee04343e0876500061eac3f187eb0a060b843b184e10dfa19b43b488c3206a232c3fe8765155e15ac2968655085e27fc5d3822507520e9c931870506a2488c18981b7251a2a9c558868122691f8e13b80030fc61fae0b791ab13fd1f8e00187c1021a1bf43368769118640d413b8aaf0a5a1d8c4f58a3b24a2292a281c39313cd09de08686fd0f8219b43b488c910b213844678827118640d4465887d1006000c15986930a5e1adc13b87e302de1f8439383be84ef1bf43368769119e209c4619035155e05bc3f081ab077d09d637e866d0ed2232c40188c910b2230c81a88cf104e0acc349887d0a5e1adc3f187eb082e13841ed8fd91e92195413c827501b207a425f884f0f7a140c13b47e3882e13841ed917b0ad6195413c827501b207a43f1818d0782140e0ab814f0a051fae024804504f51f8e270856b0a5a195425f8279109e01143de47e187220e4c50a89e71f8628a23e7c6e70dd61d4a3e0c10d0eca000c3d586fd0b1a16542c8871d020229bc514893b127e28ec4f583a923563f7c0bb930a8b7312c42a645078d022d92080c7650f561c74336826b05661a4c5379229145224ec49f8939127a28ec170843d23e63f7c96086e509de05e43a881010ed6232c467887d104e14bc35b83bb077e188420b81f501c60cfc0a987530f7a4cac4278337097e0db423d927d274113ce32a821303aa1232080c38107220e4c50a92bf13cd000e0868101000613cc3cf8a7889e713cc3cb85d30bb2170c2df81bb070e1bf43b68f051186150481a8f871f222dea279ca9109e627e227ec18f199513ce54884fd058e0d743b283a5070e1bf4279876d11863e1c58d816f13c240b4155936689fb1bf427983870eda230c7c38b1b02de22a425687210ebe29a49e293bf141d13ce10a83870b2a06ec3f58a35258205bc1b2881720be21e4467880b0e121f041a2862124ba283a256c3870b221bf40cdc4ad0ed9000e086810100061bf41c3866d0ed6232c44588c311921e7c3aa84f30b8a170c2df80bf137626e45be8b6109be1a440cd8abf171a2b042d282d30c42497458c43898b2a12cc780419b870e19b43b588cf104e230c7c388cb10fa1ff410882b7152a4d0c1c482410a9a40041df81ed02a6037c0cd44f38f3e1bf41c3866d0ed6233c41388c31f0e232c283880312c512b605f88c283370d2c20b8fc080071c8408686fd02020e1c336876b119e209c46187e31f0e2324465887d1116200c3aa8963017e000c3cb85d30bc217642ee85c50b8616fc0cd84ad14cd000e080810d0dfa0e1c336876b118602fc46588031f0e233c4138963152213cc00189f689e71bf41c3866d0ed6230c46588031f0e233c413896315221c843f1887d111623243aa859509e627da23ec47d110112b643c868d0c46341c27984fd0d69066e2ca8f051e0215042598b54826f05bc8d740bf9f0e40d41c385911f210016333826280070e1c37e866d0ed6232c40188c31f0e233c41389630fc6232443c887d11161d5434686230e22341c16b861b1fee1acc384872b068e0d2402482bb077212c4001847d08fe12042568199033608640b8813703a21fcc3f0400388160fa400180051f2621fc2dc819b016e02fc25387cf12ce1ef2279c8790bf21a3431187111a0e0b5c30d86b50d661cac19f8347039e102c15d83b909e622b416882d50672074409887f710a612fc99a84810335258e1598693163647640c283be85471a3490e41018f3e04041518a788fdf16443f742a382020a8c51144f180fe077a151c101021a0a8c27885bf15220eac3e08721165a232c40189f913c2291442fc2ab233113c63b284f1074e2e9c1d5885e89e30b6c3e088c3206a0eac42f91a902de4dcc2e284f090bf1c845968a69058e1d544fc883517722784522867524b120d615589e090671c7c2e191788fdf16b47ec47c18dfa447c4f045cb957a0aac57c42a3820204341d591290f82172c2df9129043e470c15188cf104e232443c88cb1116230c40590250cbe1a2c35386a9077616fc3aa843714be291453889eb0ce610c47e385f90e2221d42f2826d0fdd0a8e2df879f0ebe1bf47a6876d26460a8c2c6866b0cbe1e34914905b0b063f1c491892702f205dc37286f11ea200c40d692da8fdf187c1f488088fd7165421b45cba2521bf48e181bb0eda230c81a85ca8f830d1450745cb843e1c841708b2d06fe05bc5348a450a5b138497344f194d24e545224437946a47cc52f42a3a64619ac2968a34837716445344101821a04040dd427785661a4c39383c083771e7c512879f03760cfc13b85bf07560a8c21b88cb1006141c159869309e10a8e2df879f0a0e1e7c19f866d0dfa0acc34982a30ed2232c40184f18e420b8419a8b2d039e42d452342a38f3e16342e582a3148e232c39082e1066a02f440191a0854716fc3cf86fd0ed60a8c1c087c084ef06ec19f866d0f3e13c41d587eb1192230c43090350fde09dc57d872105c22a4419b8b2d0b46170c0988b6116fa2e341f684df0e32145a13bc59109c209dc27085a30b8a3f642b38ae9100b05bc8d547ef8f3e19b43f588cb10060cfc13582b3058e) (ReplayFast.packedGroup 6 0xa3436e845b07ae1b1c4678827119221e4405845f2556299222fc3d70dfa0db49bb85bb1ede0ef478490e9031a32d2121c67d2052090c22f834505c22c3493e80bd1959090e10f8eb125e60b8481880b104860eea36ec59514751b1e7a68a3a8c0719d488f82ab041a2d8c46544ada23e3d3455341ab80061e84537810d095a06aa280c501142913ae09f84eb0231140645489fe84eb150438487e30a0108664678827119221e41dd82190e5906ae00187a1035629ba121c2a904c906ae00187a1145204342c880030f421bf413a83d70eda230c81a87ef000606ac3b186dd021a1bf43d0867b0b2209d41eb876d14961f0c1058765074e2e9c461903511961ff426a89eb0c06168c2e98f49276a19144f380a10556090a301c67b0872473435182e10ec6129485b86c700a6023436684730c061f1236ec1ab04ea043437e859100061e841eb876d118640d436e87ac87af0e4450a42758356000c08687a107ae09d47e187af0dfa16443b688c3206a1eb433386610cf61354382867b0cce473433082db094a42dc3858053011a11cc3e2d1d70f6b1c8c86947af821a1bf42c8876d118640d43b180030f421f0c3d6c7ef14951c162e985c109324ed4254c08d095114b6352903884eb043437e85910eda230c81a816f04ea14b41b88375240a043c76f8d6b0bda062c707452d82de000c08685910dfa1db446190350a5a1d8c3d087c314950f5e3f0850302de1ed41eb8a4b0dbb1a8c80b445f95a60d1458143d78b221bf429685ad017a21dc3d987e7119a06643b483b70c8e20020d5c0030f4228ec00187a1035629ba0dcc15d20a106ae08686fd00061e840dc86730ed2117c3d483d7118640d44678827051a06ac1de445f80061e8451d80030f4229bc00187a108be28a225cc0910165117e08680030f4206e41eb845f0dfa1db44619035155e05bc8d589e70dfa1db4461903513d606ac816445f8cfa116e10f839715910f5e0dc86fd0fc229bc51d816f0ce6419c55742198c420aa436641b98b2a16445a3419b899217da0b8c387033502fe10f83a6800702fc0018a7c804742ac9dc8041004600ba080c2dd201900be014802f03c6111c2e988c6817f02fc086866d02020e1c3b280030f5605c410c81b9021a000c3b287ab020202fc38e83870dfa19b43b588c31f0e233c41388cb1006258c3b0835d21461c1416c835113fe0f5c1d290e116664bec911833900a20a5c14781dd22fe3eec27693070062180481943d7821a000c3b287ab02020d7405f83870dfa19b43b588c31f0e233c41388cb1006258c0b889ff21464b541eb816f127e28ec2cc843d0d124b040f185890bba13bc3e8847487af1bf433683870ed6230c7c388cb10fa222c424835d06ca28ec2cc91f307ae116c1d043d78c9e0f5c54786b488b71d842de86ab27750f5e53286550c9e292c2d98a7707da1694358848684331bf43b588c9147647cc53283d714ed05c622d81b90dfa19b41c3876b11863e1c1b0821102e106e61698a1482e3165437e866d070e1dac467882711863e1c464880d119621f4423910906c205cc0b8864f0caa086449e81b91429116e226871d0ec20d743b290a30e0a0b641a893bf22fe0e9427684ef21c22ccc97d9307244638dc0e283b10c020ce40338031052e0a3c81943d78dfa1d541a1c4df15810bf632986dd06c106e60dc8035006e0bf210bc4430b0d02fe086810100061bf433683870ed6230c05f8a6e837306e41dd83bf0d6e085c1a0834309720f5a0dcc2b90576116c25c81b906860f5e3de87af0f921eb405183d708bd06e61de82f9034206e222dc45b08ba0f5c05187ad0f8925762a8871b23dd21fe09881cf067906be01382e3248207740d7865f08864152228d22324c509de38e870506a21d4a13ac59122f504060018a29020217642e9810d0cda1d9400187ab0dfa09dc43f82750b7a140c3b588cb119e21f4413896708a20eec19f89e71476292c21e869112ba16224b3c6fd0cda140c3b588cb10061d943d5871d08a2279c4b38ba7074e1c143e04967949646644f5495da00218844adc6e524c921fe13b81010ba6043400182750b7a21fa1c4c3891c3d21fe3b287ab127624fc51d843d0d121c7438187c11f1a1fce8d586ac8f8315f47b9427584ee040408680030aae29bc37e866d0ed2230c81a85a322f609d40b791ab13d5155e2c88a6e88a30adc4f3438986da385a13bc1010b46043437e866d0b2a1da44619035111e232c43e85dd0ba6000c53785bd04ee0ea44ff82b32076292a13bc389149504060018a2908a209dc08686fd0006155c3b287ab0e3a28ec3e08599020227aa3e0c2e1075242148d58177127628ec9858fde8f6b0e045d389fe8aaf000c13b8a6e88a309dc08686fd0cda1f043b488cf104e232c3b280030f561d542ab871d05c221fc28183bb077e0cfc22891ab174e0ea45378177074e421485187f288a3067c3d5887f089a0b1c537895b074e3e0c74580b30bd23034743845113ce1ed44ff495b85c21c7438288030ffa279c7cf89fe90ff1c7415b8bc71586256c4ae91ab174e0ea40bb83a70fe74c2c38292ba8ad73a4c1b68e8a8aaf09dc08686fd0cda1f043b488cf104e1d9400187ab0ad621fc1dd87f3067e1c7422686fd0cda1da4465887d13fe14bc31087030d0618343a9855722424aea43fc10d0006)))) (q (q (ReplayFast.packedGroup 6 0x2f049db40f18e3e14ca011c0e91ec9000e01180030f521e84540402383561d8400187a90f420434082835d070e008c26a867b0b3210f48398475014203c40f1830d0d4a090c2c480912762234c277822300ca00c2121c38723e6166433d84d5087a11d405080f1061a1a9414688c31f0e232443c816f106e1b34310870904850c3637e89e70c0627fa146c6fd223e279a078c76101e208663528fa281e313542cc867b087a11d4056846f07aa47cc1c386fd01e22324461885910f23e1c4ff8a6526ee140458d84df0a820cfc16c816f0a0a162408d86e50622095c18940f1870e1bf4991893f14ca137c2a087130c860b441698a1524ba1c2c0e586371156113a011c0030f42008c51d402f89be2312011c10d020a000c0d587a1070e1b1c4618f8711961ff41ae87a90eca19cc01783a50046086407885d30bca17b42f4828d06ba1d941d283870f5a372c44d854115710a3619f84e70b16112405987230a6614dc9ab922306ca0ee44f3821104820a340db830c86cb2ffc70984551c2103c610c8023020a0d740868765005e0e94339800303561e841c386c71192216446586dd0eaa13d42a085db1dea17bc2f98ef11c2e11541dc80f0843305bc082810d005e000c3d083870d8e230c7c38364804704141ae810d0eca00bc1d28673000606ac3d083870d8e008c4618f87119221e446586dd0f521bf43aa880b08b613d42e985e926ee139c2c5865b0d4a230c7c382190db20d8410889e689eb0e849558bc909e9116e001810d0f4205bc1b2c89b13cd00be0868105000606ac3d083870d8e008c35288c910f20d743b0867d214a086c15f90c906ca0d14281802f08b6174c2f285e90d9a188438485310913139c7b58723091114c61e48b148a07008c00186a503561d8422d85792405116e00187a1020a0d940d5835d0f52078c9dc828c86cb008c10d80030d4a0afc86490a50cfa0434339810503561e841c386c704d6232443c86dd06ba1ea437e880b06ca05bc017845b0ba617942f486cd04321c343888b8302de139c7b584898e0a14ca22dc16f0ad50d9633e822d119e209c4618f87119221e442c88cb10920e1c35786fd07760ef41b2910901c2193c32a86df0db20f6c397872d043215142a381f30962133c918804b008a12244d2402380061e8451d810d00061e8408283870d8e230c7c3835d03561d942988023074a140c22d85d30bca17b431487ad94ca150477b81871c2918a631489fe88b7000c3d08105021a0e1c36e86c711863e1c011850306ba1d941d2853103564aac53285411dea17642f98efb030e385a011c53108b60d1400187a1020a0d740d58023142918a64618f87070e085417e867311961d542738f6b0b1610bc440869f149514c608680030f4204141c386c711863e1c0b7850288b7043400187a1020a0e1c36388c910f2233c41388c31f0e06ac3d4853108b616ec273850302de18a42c585e50bd2196c3d64531821a000c3d08105070e1b1c464887903561ea437e867d0a6205bc31485d30bca17a49bb87ad82de139c7b5858b0cbe111c3918533119e209c1c383bb05521b34382c42107f918a637e856ba5564dda298c10d00061e8408283870d8e230c7c38503963627fa27acab916ba2e0c108843110ad117e26f916288b7202c57a914b1571090e44d8ab8820b000c3d08a290006041435281ab0ec208949d880030356041412182250d4a1d848d585790cf219a2121c10d00061e8436e845b0a06041411286a503561d8449d893f08be0ea48d5817904861ffc33484ada0aa077480542438356000c3d0865b0d8a3f1c9b0824288bf043400187a10dfa116c28184ad119e209c4648879020a1a940d587a926ee16ec7e383bd033e117c29f85f70d96433c865445fa6ca1cba22dc0030356041414fc2250d4a0afc86490a50ec20ea48d5829f03ba402c90143d7835a098a082c0030f42041451443c589aa19ec1c4c599023b10f423a41058356000c3d0810d0dfa041408e84d50cf6166421e84750142140c4f5860313cd090e12183b90ad5090e1c485f31dea0db4782411d821a1bf400187a1020a140c25688cb100606ac4f589e7041a0aac8ac8a4b099e1a8c2de8531016e234434c8a76820b000c3d487a104860a3408281ab0b32000c33e84d5087a47cc23a80ab015a031c91087a90f42043437e811c848706ac082843d000613542cc867d08ea02ac05680c7244247cc3d487a1021a1bf416d8397023a0cfc873411da6ee299452588b509be150438985b310ba144c1f68a76820b000c33e87a90f42116c14682430bd2174c08680030f4206ac3d481050cfa116c1eb86c7119221e437e937709ce162c32f9365043104160d582430af2043437e80030f4219f422d83d70d8e232440686dd08be0db497585e90bca174c46788271196211c3aa893d147628544f5867307760ef48148fad05620abc0d090e914961a2c35d8431017a29dc5cd8cb3187a32e46588cb70c52220427a84fb023a11fc10983c50209117e3d487a1051a19f410f85d31f064c240db93010f42117c1be82d120120be44c0445f8ba63e0c81485e90bca087c33e87a90d5e4bac87485791f5a1aec35f826501624bcc75a8e011d5e3ab47598c9b19fe39cc0f98045090600d48a9424380061e843d481ab021a19f422d83d70d8e233c41386dd0486) (ReplayFast.packedGroup 6 0x9ee7738d1109f63bd2139c27b0c9e09ca883c69d102543fe26685f6a1df1a1c1cd821f238e1dfa872c185196d212e80c8fff1095438e3678fea8dab203436a50d38da61daa7eec7191fb943263b086f2a187137c38b86e0a07713b4277865b207542d607582cca15b08441c68813902642b436991f6a15b3fac3678812a13b19b43b550859952383c0c48d6a9fbb1a5c7ee50798ef6454435a506789c6169c38b911ca0c304b497591c4a0bf0e5c82dcfc305b63b3c97c90e6964721f45915049a25e15a2763c3971d8d0f963b083e49f4b1b7c36b86d1070e3e567ca8ae91f4a1daa5a2cb45145140f6385803f007a0c4a188c70b062140ee224843d02093b1e38582db10ee3b1a81cc1f7262d40ce90d83be9dcb343c27f8ee496fb10e45be437586ea4ada763cec71f8540be32c84a4a05b19ec26a846f887a166423743eba0be0d82099c3eb02653b1e7639128a057199c237502980062962806c71321fd2dde0018b76a00f38d48df8cc89ffb16dc5154ff7870e45a27f1c8c31e824b4a7ecd01d14a13f0643e83b30d693efe81a9116962b2c545a04fa387f212927cfc6e50dc649ba5c1c44317053e6e344846e9d171c5c5304e699fc21e22656ce8b195a09c473441c9839229527ccc5911e921ecc8cb4f93a03a29ca7c8c7890f0e193c8f3487f90fe145a7c6c8d923153e162d5902e9ef716ac9568fd88fa31c5c3e84f578d1e1e22782c00314a9223638c888c81f32ed407c84da9e0316a48134b898d4a2e22778c387162d3b7e221858a9d8f0dd48a7937f0382402a75ac04b0092187a758d0ef13493abe33d852c9d5316647be4e9391863d0454a48838e2219b431192ca85af19b416b88830ed13a463d78f6316353a260b793949d031c3c9348ace8a5f232c43e852e8f331b9437185bf0b06197c3cc4e738f02000a72cc6a7094938de34792e09c3f02548614e178d1e38562da87170f05384620f83fe9c0302540bd47538e361d4a6f1d0b12349372e8d8805c9b7300940a04db389aa11c26d8c3450df61cb26b9c66f0485359638b904499671c743a94c3d8e2e1eba612c70f0f05088e11187fe98330acc1df4c0d8f123d1446a4bff9fc226925e4c4e71c7d2b9e07592c715ce03325e3c1911ac92f0633d84d50d99132e21c84cb08dd2eee35f80909773089489a48238f66208a5d9c6211fcd2eae21988808a5b1d8c296432584520c925cdc38727851ffe3b087fe97131d849d84b83899e488241dc0d91075187e38a861e934b1bf44d2495d8b762572227c67b089d0bb637d82ec96fb132c2524b79896211d22c7ca030b1e282a5b1ca630b2a28ba320c64124c12d8633f810c96bf0e04569419b8b82066a5aec21506c12d56337903a968f0e1c883876c968b0e1c5414b39857e20e2599c383140d2cbe1c182f896570e0c5094b1f9ec2403c58f4b298d1e1aca54dc8b7116a1ec47a08a9a964b1a8c8b84b23a4ba49dc9354b2184c209940e08031130a023c2c44b1fa31e15b258ec4430b7a162a58cc8790da90a363ae828c962f43347b1920085431a941504b1589662d42586c6230b492c2634d85ab0f0504e609c8f08960f086c1504b03805a0ff257dc59514690f8e340843b07c600c257cc21f25712bde05e85b7196d0f8e1f1846e84eb1be413a4af5817a45d2577c679020b1c2c0824ae99f2a45a2146c6ab0519175e1ea85d695cb0b6c60c4ae38b6a45b2017c6f9005d2b763368768862b0b6c18a810924d92b661fc83d295af1b942c14ad5805605ea569c21b24d520262e488088abf10c42af4ad18c46186a567c70f2089228e4518acd9f0a42b2564c68f21591f9e3ac878311ae1f9c46a427589be09d2561c08f26d92b060a08332957f16d488548af8d3a08548fc48718fba05ea40bc8ad10e215921b3c1750eb622bc1b3881715b215b255ec85d0cbe09a255dc6e3067121d634f843110e9226e1c6889b21c52ae6330826495671a740d34ab18cf21832556c67d04c52a7e378898b088e162a54dd1e90ed12a66914923d0b052a5e7a08f87252d2a5634d92a8950b19f4132461f8d2a187a4ddc1cd269a4c324dcc0e9019126962ca907493170b8c8ff498981da43c24c2c667088e112498080308ff344fc3fc489ba0ba226a382c3450e1e1c124c0c041007a340a082c10d0209259e42c88c920e9234e03c83e6918b139c2e4858a917746cc1d587210f824d22455c70f0f5d21de01f803d0629217638f928890af4b942d790e4906f37dc6ac81891925208e46690749003401c447456782ea16bc8c685668fdf16ac7ec47e7915a403c8b247e38d46132c36646e18eae1b823f0d30511691f462d391228f8b169c89788a28f5f1a747f545018a021622254c4cb095213d23d6c68f0cda45a210cc76104311c161c788ba8d8f1c3c3ab86c68dab205c36a46e18ca61b84456905f0dab235c94b46c7868a0b4c1c186c71662194e32986d48d8f0e0c1a288171046235c8d783bd030e4692314c675072645a2301c5af2245176e35292028ad707e416245478fba2dfa2a2c2b31fed02fe05f837e8a6313bc0bd450389964b8a280c4ed09de2e2433444f58cf6132c9d9445b996a35f40c48e1e889f132c21c847286cb0e6c9074311861e058c18a430d873644c2146c68722f9090e1598d7283570acc34986b6821b010401f8614820b)) (q (ReplayFast.packedGroup 6 0x10484c89c492f72d8425089cd15d21bdc38787650f0201bc036807100e6447c46488c310f23d040b88acf20ae2e94310872d068a1eac33c803f008248d44bd4ba5807e01044df86790c212d864e68ae909422d845d28fc10c46254a5d2cb610942273457486f70e1e01bc036803f008201c40398ba50c2248d4310894312a60d1439688b502e24a9a5d2cb610cf225525b0d0a509421e044e687650f552cae3108a9295d312844e689af0dfa2cac4ab8ae9223d2cae4e689af0dfa00ec01f821b214a29e43368b2b134a1dac4cc8381139d2cae2508ae980de01b4038807311863d040b8905713812b2e037806d00e201cc47649ef8bfe25da4e6c61d126526f627d8f18936f3da43b5838d12e926d602390de936708dc72349a98cd604324d3c66d0edd1dc633987709347064c0c78d4a933f31fc0c88c4493230e1c59549499b3a46e46a049259c4e2b2c67549158e0644f238fc71f23dd24361f68fd490ef0e942ff44a180062412165ceb10e1105c6165808102e212842db88fe90831c8c38582d907c905c616580810b462a444208171127521061658081108221dc001487b8076010489848778b6a24320b8c171059602042738e3f12660b2c040817110824ce499b91f31ed605ec47c8ba707021bf4339901b1235210616580810b462a4442089b30b6e2672420c5a315220b2c040817110824cdc99c89b30b6a26a48f984e7132638fc4d5817b13622e9c339838110ee26bc37b901a90ef47cc4c98673214625e437f901a908326cc2da85b713523dac4ce4171859602042d18a91266e4ce448a88410b5e26cc2d785a31522273437e859102fa46ac0b8899090830b2c040861d8e0e2d82300c2d307162ba22ffc70b05b221da250c5a31522000c4d942cb8b462a44027804d00a6128416589a7094e3e2422184390cb626f42d489b70e4614f48af84cf108244844f742cb8b462a4425082ca89e3014402686670cbe0a9a250c4a109e216d42db899e89e3014c02785a30e4614f427385af0b6e268a250c053009a013c2d18f89088610e432d84a10e4614f489085a322be014c02684a7009e133c42089ee894316d42d789b48597014c02785a30b5a16cc4de82cb136d042e08584810c390a461488681052219e40228c59246612846c680ed19fd12862508d9510f62492250cba509e22fdc2508291008a31640248d5503fa17fc3008d851aa211544a482351ab603ac1644ba58d060a42278c2910d0601140468c58894301246aa804518b20a546bf4291808a316414880e91a9603ac6ad80491aaa35fc18e83b91acd0a460228c59009235549198ba5052213c42508f6490f7392c3588d5a89e3032c014802709e20ff2148c04518b201246aa9233174a0a4443d849b0191392e35780491aaa011462c828503f242d267fc41d0926136a56dd1cb0e160c22555c87d048627aa177c2ef0e0e289a328c7a714450bbe17785a30e062894918870f0e1628041a28a1b2246287c2dd8a1d2082474c40542ef8e062894918870f0e1628041a286f5247a1c1c51383911436194446488790e5a18841774651a31219442c88ada85df1c0c51292310e0e289c9208a230cf2286c3858a0107220e8c91e8a1d0e1e1d5c1a288f511e61bd437286e30e5e14fc29985371f1628842fc82ef25e24bcc0ae80810402180c3088a1f15564d5a177ccff09f213ec8c48eab1192182c59882ef1c9549065128a271f82188c510523d8e062894918870f0e1628041a286e5247a289c50d880b116a3d047fc8a191c7e4b9450f523d8e062894918870b14020d14372839114361f444058a1f116e3f7c3d88651231148c60018a1a9e1b48c478884811e1948c624284831e1546c68d89352a457103482351eb81d647aa088c1110f71488607f923aa43b293452883ed1479486e1c98385144d480e531859114b5480607b81a4a3ff1e9452351f982b6466a8fbc07b241947b63e392fca3d70a2487851e981de3e828f3c0e91f41473607f91cca3ab037c3dc50d781fa435a8e6c14d023d3dde7bb9018958b1a3c34a8ac4a38f1ad4726909ca38b01ec0d251c381d20a928d9c16701e9468640188d0a33307f40ef518f8d1a3de28c6c0ef0549461653b8a810c4629f28bed1ed1191404e33690128c3f415c7ff861ea2f319d499140bf817e0de2432c65910c945d61d38ba6a2e30aac15b896ea2cf0e1c3b7516589c647aa8b1c6730dee188c95a9074a2bf1b8c3728b4ea2a319649a84f279e5e332c2408f26a26b132425348838dee220a811c4e720450b2e27382caa09f139c5a750338d46014c0268439209d3f8e2189118984b1a6c6124fc198521bdc336868f0e1e4b4c9098fc111b130a63368fe32645306e1599033035520a627c80a51052165a604cc0918520c7460d48d1841a234257dd10b15f644d453e85b714f6139c71f8a4495f7288c8858a7d22a2139c3918afb0e771c2c39d4b4f809e014c29e453b935a1bf429d4afba3e616dc8af858d15f63dbc5a7515f8a1210dc5888673203a29c229dc9970a7626fa8a8d10b226b29f42da8a5e96b316d42db8b58a26316642648470a193139c38d90c8a25f1bf480d511d8d1249c288bc7610e161bcc27692bf0061442e7398a529dcf02c405a867d012123161158ffa8eff1a1c3bf485d918a197c42e4d11821e46ea327c15d2335) (q (ReplayFast.packedGroup 6 0x3da446588a7137d00ee03688af094201c448282c900e6018c22684db002e032c565803b05ea245411a892b17b50bd633b820d00da22bc2508071120a0b2434f843100e6018c22684db1596187401e803f177e33e47218bbd05ee0bd444a855f113e232c35b876b138909be48288af0c3a25541378958925700f401d803f17c6301460882f304e23022482c90512552456457806d00e6018c22684db002e1284065803f122924160368073115e018c22684db002e1284065803f0966241448ac0bd190d24164578905094201b401e8071059a0acc67c4905959622bc250806d00e20bcc48282cd056639e2482c06f00e224541ad426f896619bc0368073115e018c22684db159600f401f80410eaa1bfc137876b0ed221d422c8e5505ea346a43ac03d007600fc5f182f5180909be259866f0d3e01b403988af00c6113426d80170942032c565801b00e2232c461887d0d6e09bc5ce887504da077c646426f896619bc01e803f04de09c443a8bb117962e845d7831d05e62f0a2ffc6ff15b9018e2ff892b00c62412495c8af1245246e64e82711cc12416457861d120a2714250897300da01c416686a7159601bc01e803b002e00fc02080c70b8a1e7c232835b1392266c1a2866f1cfa38f46798e771816323c17a8455031a306a482c79f1596128445786a7120a29e44b783451fa626342e29024920b2b2c37f84a1243e232443c890512e20d14683896c920b2b2c90f88c31f0e22a483f8acb068a263c479c721258922be00c87a1127521ee39083ab2135184e250917105662502300c2e1067917fe00c893a8b733c3465e8cbf08fe32ea2a5c70b242111e635184cf0b7a4a9200cc61d0031018e1598062821b00fc020810d0c2619ac94a447388ae3a62227c70b1f010e5616988ae803324cc25080190d5e1a3c227839511f211cc23c895f094225047b488cb10fa19b415b891a88ef188423b44798e1625f2239c39505c20064227890508e617fc81e8381067e427446782b3215111de01f804119e911ce2dc844f008200ec00c866d0d1e11cc15689050a96163456e88cb10fa1adc258847908ee12840368017231616dc06385a30b5e11944d045b988e60064347844f120a16642a5c03b008216e423844778cda00ec02088d911aa21f43d886b715ba12c42c6847088e70064357844f072a23e44a1847321da2352239c0190d5e113c1ca88f908e6254423b894f1ff221ec4a5447780321abc227839511f211cc8f9895088e716bc8c54395803219b43008395125623ca12fc6890cda00ec01f804104be2b1c154847708e61634258854b15b90e563008395159524ae1c5897a8c0324ac227890500321a3c250804112c2250448a90ab12e2257c387860092570064336868f094224ac8568960923700fc020891a9257113c48280190cda1a3c01f8041055a0e544db88cb10fa246e34092950c21241637a897c91f31284036803b007e01c4344821f059a098a227c90511f2113c49548f9889e246c00c866d0d1e266438792d322d223541c088f913dd24ae48d80190cda26942ca88c3203a3d0496989c092371bdc37e89ae889f428c227897711f2235480c899491f343b400c444f889e23543d889a51209113e80c891a872b0064336868f214617fc1c0897b130e263c37e870f22d100664ab88f90ce6113c2508041125600644bf909912f226bc4b5894d072a1c3c34e916880c71284472401991f211340318019002e0074577492b92560104855492b91f219cc227894712fe24ac1c390b8925719f449583812602087c1c889749257113c4bf89470d3a23e433991690e1e1ea4495497f8dfe25e24a3c44f094225aa47cc44f11f225fc4ab8947007e01044bc86ff213218444d7862113561c3c974497f91f2255c01f8041128e48d24bdc215220d23e622788f90e1625f44c948f9889e255c3d488f892af113c4d648f9894225e47b488c31e8226bc455896a889f248c22787a9125623e44ab85fe91f325ec47c8391070e25d24bdc4a112c21b1c4af495789420e0447288f98e1e1bf40318019002e007434e87af22d2235433987b12312163483989830d8e2bbc4bb444f8f520b84250897b0bfe40f41cb8381067e23e446188cf1e82209c22789712296255a227c70f09421ebc22792af12d125ee4bd897f11863d043d790190e1e27024bfc6fd007600fc4d2911f11f20e041c889771286087c4e748f9934a46242c6907311f125ee038806f06b612844b8895f0e1e0d141c8844f12d24abc46b88d510f21ec47a591890a7e16344c0444f8dfa128401d8041089e2594339901b12d9251e33d867d128d18be75a862e894325ec85184a092fb00fc02086810c29254e83b87888a771a3c35a44a1920a25ec250803f008214ec30e90990e06184c48a897f12fa18844a186fd0d1e3de229dc53b120a1c044bd84a100de01b401f804100e201cc30e90990e06185448a866b12a62564562871507222d8229dc53b132e22747a0861d1385265e29d897b094200fc020861d0e06184c5748621174914ee4bd803f00823da4465887d19fe1c0c30a8681120a25ec250803f008214ec38186130b2a18845d2899699ff25ec02090988a7725ec250803f00821c0c30986210a762e96347900096c305c49394915807e010448a49c380e201bc036807302e2128482b89c295d3) (ReplayFast.packedGroup 6 0x2a7e01280c69533495487d49ef8df60d1457f461d85a60e0c37f861c939f1c2c89d49cda2321ac44914515a0e20ef40a381550a29268e0c289a2939331746cb81891a4d271609890bf0306062463549c398f237a41388df89383371467082f31b5526fe20a854e936f3b5c22b8ed09367013c028833291cf01440fe80808473134426680808467239c4d98233047230524d9c9b3180d1e2e05e878a936316bc2db8a40935f169c2d58a3e935b3ba468984fb1ded1a5e34786969357380c6f082f319c926a669a818918d9268668c82f31d851d9e14990cf0cd11b4632286d10ece15924cec70f1b61266e169838306c1266616c835105ed265e084817c932b344c1798e4e93271a3c10882b7070a44fc3fc91fb113a4f1a4c7c70105a6430a104c20304120bda1facfeb1ec646ba125c21d07e9015e079824b0122015a40bc0df26a51bae1c586ea8c9319343248816931b4d5422a922e93170adc1558ade895b08948d583a909e212b24c3c68316c9261616c830e8ff3084434782b70ff24d0a4c1c79d14ad260608d833f1f61258e0fb84ba927319b43b788cf9196230c46788031f0e209c4b147598eb22eaa489c0b3016a00948c846978866440a1edc98112521a5c1ed898492070ea48fa48f7806600dc15b823e87b7240c37e859107b6443c56e46338c664972478c08f02f5237e1c38feb11aa3d843d8876d0da63dc234bc9810d2e0e041c983870722237c478905b11d51a5e4948981123224e44c186971206244c37e859511ee47cc4858719000616c4939866d130b1ea449049839206244c47e859511ee25e63408978927324a44c0891912061e7c49c87150d2a499c8c4498192621e94494497f8e3a0d4416c81cb067225f691182f69247248c2d2497989921d848f9846f23ae13242de8599023a494c89a41db8e36076a053c0a710a90f6e27083da92ef0e441c38b04802f005c88b4975802e4c3a1bac01706e925ce00b8b2092e3005c59243e3802e0f8a4b7c01715c925b600b937092d7005c4c54969802e2a624b2c017153d140600b85008f6b005c3da4961802e4c2a269c01709a5257e00b903e8203005c080473f802e1cfa3ecc0170fb11d4600b875092b3005c79d4957802e40224aac0172219254600b91de929f005c845494d802e400a4a5c0171e79251e00b901e928b005c805443b802e10ea463c017118d250e00b8fa88063005c0184081802e0202239c94308e63a8422a8e9a88e711642394943982630442298c0e928311545fa493b9d0e3a142408c9092670db41d1492b9fba248e7ff8ff8922b39a484e49058d52077a2abc557150512a635184a891ff1c2c81c44a181361282376c6ed021922363b18bb88ff71be43fd44458d2e223216bc6f705ad00f60a2803c80bf03b402f406f888a01ba47cc39322f11c7e07591e28b93172438f48e98b3e3d6a275c2e509d523963859146861f1c2c1874291808e0a42457c717157d12a621c84a8914f0b4c59743158e160c5244ac65b130921de338928c90eb1d8433448198e1e484a08fc70b24d902963378b84807b03f408f400788aa0f643e480a5000e003c01e47499ee62dfa375c7b11ec20b4c930864706c11a7e1d786a92301187638b8f9482270cf419a81132565184e1cc8ba6895b005c0bc865f088612b22afc18518ad14be029804f09ce14ba29cc399092114be38d8538896b05540a9872e817310c425a80b9091514a66c484811b19136e7178c7f090238aa251ce9f1c560ee476640e78992425425380e72459128600b82290e9112761408ae688ef128c24e8668880f0964124849a86270e941d3836f05ef1c2c18942f582ba14a4905411180660442164ca7f146e164c53542ad87220e4c4e842a58066037c3dd428385b20e8a137c07900ee18f2133c333230e0cda12fc70f0e2a2e3211ac6f70dfe2c4a113c7390e8a1012086c16515b503de07b82a4819719c410682ad048101ce00b86eb0de22d3c56c803080e3023c9c0920680df089c062809e80db0edc64d82711cbd018e6388de704e237ca020c33705060ce201fc017009e424201ec03908aa103c880401b8cb2198413340198b8a0fea00bc4a111ca22bc4918019003600f400b80412156251200cc2b3139a0e1c10a801b0e1626a400c876b0da61bf45ae881910fa26b4349810c807b08b400b801b0c3a21da00cc01b1186233c7c3882706c20eec168833f2079005e00c893b0e420eac5968017094201b4063806300361c2c01e803f1f020e5c84f806f00e201cc474840711fd018e00d870b007a00fc7c083970f4212848b8861312a9007664082711be1006e00d8019003a000c4c9401d88ee22bc00c801d000626b200ec01d1596187400c803b000626c201dc52f243d007625088af0036018c565861d12e625bc4b489650dfe1a447bc894111f20e8c12f401b80c6006c00c80031339006e01d84a1115e25bc3488acb0c3a25cc37f84b3003615344a0401b894222bc01d896f09661a4430e89730ce601b40398063089a136c565801b046a232c43e80cb0d65006e565803d007e010472a8d1b05e63b1400d806f00e248da00dc04100c63c4c250801b003a0104038807303be0ff44b68e6f0c323c2a11ac6730dfe1dac3b4845910e9032e01f8041165500ee1378677041a10c456588af0c3a00ec25989c50eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3662257c6a3095d10a621284289abb16bc3264d59809a014c2534d53999606146ee4d4382f60352160c2c105860202326cf451f32235432692e08da31dbc368876c9163164445847e38cf61f8a1abc357010122c6808876d118640d47a088b095ab009c56a4281a18a0a0269cc3f9006134be42083a29a4b120c23f8c768f6f19b43db427f84fe0a2c3344c65a746354c6c98189199531460c98c7496bb2d746494c45988a09c469c4bd38b1611244b249a9935231dc6a1818f1b3d26a64d48c65031234ba4d4c18503063142008c99f002226a40c58bd2975b10e48624ba997522eb268dc10f237934664b5833697c7346c69286b117c5001e06f8006922b1a3c48a41138de2044a085c409021531ce9cf8c72933f05bc4cf4af58b5a2bd24c9c66f1325319e38c933a977305149254aef822a319a45cc5c51171268639089a087b307c45dc40e181c20f620a6c14d15dd2df63518b7c83b715440ed46ed8dd21bb231dc63b1a3132060fb8c809aaf1c1c83c496187522582088c0db022101b61dc806c8217037c0854d558d1a458a280c7610a012f366be8dd503223c225d4cbcd030e2ea20f5c1ef03d6394a6a9c18b031a315a6a8c187031a31aa6a6cd3b02fd352e74a933f1bed352673d82f31c8914f689093570a79004e21280129a8b1bdc84e4d3b8ec645ca69bc3a1218a161a5b4c0df236100165b48005205d30b66168f2f1866115478c4c139c160ecc70c49af98263b02292c525135e29042d88a5a9a633fb47fa853a96d300141318661094902369a0911d011911665b4845708b23b12616cd31185a114c6174d3188ae11647884d259c7637f43588e2e9a37365c6d486b11b412a2615982b7151134660e3898699f3497c35b4bf997f233e40c3818b1a652fe66d28d49032238e25f4cbf917d206446014485890a3c7267fc3a50746095c17b4cb1947a29242c88a4097fb2ff46584cc58cda19bc51c4b658aee152a590ccc516c9034e59080d2998b2e149c88d5a890b12146624b4f969e4ea2214c42908e132666ff8d5d03123262655cc8d03a5329e65381891ad1319e047836f02f52ef69018a4c97372e6c4e98393144d2c860708b2096571a2410e8262897b12f45de49c5938a319c0c28b2a98cf319c0c18c52990f35bc655818f1b9131e62598a4886cf138c1b34c4985123ed24e4c9c918f206140c18c4898f331bc0c78d3a938b351463c818f1b41157e64389c50abe42fa67ccddd0306364a67ac3a706f933ce93a929d13f933b6914900499cb0adc4ec4ce3887e0fc266ed0c50b15335e7468df50316355a667c2ad13ca0e3c5094cbf86da0e9265ec2d91f6132ee3ec8fb09963353471d81911b512c960238b24992b0d6c43d4c8b80fe322a646c07900ea156a645c07b0ab5321e4e28d3297b72ff45ed8b4e847710941e5823a990306b44824b4f969e062c0c18dbc98ff09548574bcb8722289a5d8cbb11795316e0478748820f041c0584c478cb6455255cc65915712b664c88a208987130c56c45478ebe151a20fc41f0801310e12491408e671a2423a47318e621b3c3994c398132033a60dc2d905ed304e74a83b91c412a3615b8a8c93430eac8db43f79342394a12dc25b07ed001632d80049823053c91d4c0f9c5e31e42428e28981719b495a8c06981305349104c078dfe42725f0c04b009201146454039806a00e40198be0980b06246584b2580962c9256ccad919a20524671400f88b2003a5fecbfd0306061c6ca4bfd9a6e062c6ef4be3832235125edc6b117852f5632e902a97872f0c0c181871b192eae0238baa97a706346214bb197623ab41db8e78979737e470283b31c251a9e35384ab094e11041ff4bc39bb2062c6984baf808e2eba5dfc4851d9512f607084bc977b0f6425e4b4f9a4e061c6ad48438306062c6eb44c3829a130a1ecc0e5169d003e1ec884300721ef43e484592666003c88048438f92210a5dcc1ed03ea39225d8c3b507723a1a5d7c04b0092354a5d5c049008a311a5d0d3a1210d2d766da818f1ab125264a48b5c95b3053c0a681451a7925264a48185030630d24a4ccd1031e30e206ac94915b1034e06a8c6f01a62ff25cec5610b2d2e3661c8ced032633725c2c1890316325a261c153028e334a25ec4c3097a32525b2cc6f1a7606546fe40d581b603545ea4b618cda1bdc8e34a8b856e0acc5454a8d85662a32543c2b3150d2bfe0a68afe96bb30dc66e8189199d2d3e06b8c78965f10247924b2b831234c2592c04518a12c8606b80dd17a52c4e0c6818919b52c160c48bf695ff05440a28d4695df051c0aa8cd695d306246c04ae5809648aa054c0a90281205e22b8816899719ec2654adf8d061836381860c86031c2c18086f295b72b6c56f81f303ca399a56fcadb1cae07a473f4adb83ce07d40f88e5c8f6b0b843da4ad99a5a36740c48c62929325240c28183189d267e00889a30306061c62c498d852644aa008c0111346267a008cc5b1a4a06546d3400b9e7e13ec00580111319028e6e580a2871b13fc22c8a2c800f103c0034361871a084433a90d306c12b2e0ba90351f0e45347a3449f9c7e166c24f443b88763fca563c21b158b1a0c3344abf865214aa418c1092379048e0a480fd05e2048a0ffc1ff049e0b3a000c453081e037c25f884f109a20c43e380012665091e12382550935) (ReplayFast.packedGroup 6 0x27a44f9861d13f911768ee89f7144229c449c8a7487b32ccc50d43cf94ae2c5453d40918ba61d042d0809109ce25742c592bb07b102462d087410ba61cd43f993410ec20f3c2d087410ba61cd4048879f0e9a1d842c6845d12ef15dc62d445d8d1618842c5896d0de23ec44bb845d1be22d1456c89ad15de2c5633788d911aa21f43d886b3134a31e24d6d21d23b9117605089ad16ee2d4c339845d233926b658a89ad166f16d42db8a3e962b2bbc46c88d510fa1ec48ce8b73162a4a02577d2af203238545ab497796862cdc46a87b1097225dc51c44b99c1a2d044d38b3c879f129c74383cf00521d242c540918ec212e40488fad1bf2469c5bf88c68fe7174c3a085a115de162c37890c90b422bbc3a685d30b161bc467f87611c0e13b43cf93411d0e1fca22ec4311196211c22e84b314f938368c48a38966f4abc70a8b3695df1d842bb8aef1be5381e12e84b89bf3096c25c44bb881e12ea687c4171e1526ce4d98d0e981f168c6074d6d87063b92046c4c901192b362d38acc879b0f346b649618dd22582412c79d1049250e0c38e2890470e1c40a47f98706250a3f3c6931f991b5e1c287f882271ba4089459d8b3a37e211dc6e5047511862308e4e8c97164c7f790450d9e10cc36b88230ac9005e16d80168c931f9c325864892730e1c49c496189de258225dc45501be4d5484184c68017103c00543d9821e23c20f7c2d909760cca0f5c1ef03d60f6473f44bb89760bda6f2c3b1065a2c1a69ec7611f4d31c635d86c10121317e03b92f326b130e633484771871312e62f8c4b18e2063c69e4c4b830a060c625433d867a0cda04ec09d0afe05f26b5c0751ac7466c4d04ca7994e383265cc027003e0094110897095d332e45748e228dcf1b9c9674d478312318269cce0f1ad6060c6e34b2f882e105459741479ac6051c6a38e069a4b1c8c19c472f8e1e49ec3974d198b3e1a149da4d0f8e46346267bc21f224d09e634e827899a333dc73a82f31c8105ae3a7816a87af1f3c94341b383660f5a660c67b0ec610fc1158b18916722cc29a414f82ae053c6874aff87fa14d20a6c14d15fd0976126825d0cd12a365468a7892a3356469c84a688cb14d40298950811b11c47eb808d08c926f637186e50a6d148669189bd1e6514662908518890b121423f848319812146428862c981f34946074aff95fe37940a58cd09bff37fc7768f2d08263c3a785c6b1098d37fe20a8f0a9bf737ec3948dfe9ac705546b14ee3882a3b8a785c40f082e3c5a776c41108323c4a771c4111dc5322602480451911311e10f86871572311c3344eeb9dee143c6ba4ea19d421fba6b4c3450e1e35a2772c70f068a0b4c54b92269d9701a4033835b13653b168268f430f5d243638c890c90ff1bc426e83ed0e322184444887e9d874bac09684ef1ef9224e3ab869d041a224a758c7030c7243da6b8c50b0a2235c2566c4e315992ad64c58aa28eb30aac55a46998bf21a643ac4ead900a15b223ac4d50cf611d2755c69b07da24ac138848c9687000c5a14dcb8e2e169c6e54b6d80062db2750c7b311b6309274dc671056e0a8c5104e99a1f2341a5bcd2850d6e02842178b788cc71a8c77393410cc53a1e9be84a69d0b1bdc3954e838aee391a5a9c00316a539f65ff8ff89cf330947f091b49cef18843064d6d9f5e1002286ceed1dd614346b64d878a1a142c6c3487f90fe3f7272cc4431cb139be37f8770867b4dd419e44f18892111c27880309cd3188c5b04e6787aa0292730c39b0efd26564ca8eb29c870e8c1d282dd03820bda609ce431825397e2ce923e9cbb08a417381b49caf0b8494346638cc612aa6cdc7610cb6197c21e93829a7f366c0c88d3e9c27384c7104e439c863acc1dc8e8c9cab38a46ce4e53936634626f2c14d15fe33a2608c1f101ae3042675ce0919d60bcc6f24e1d84020cca6e9c201039937466e88e1a8c6f374c70e46358c6e18d40404e5188464482727c4230fd1392e32d865f0d9939260258045198532de65b8dd7031e35fa198c4a50662129a723c71d22fd334e0a5815102ae334a722c27f07610fce02f802907e5390e1db83b51cf932be7468caf04e239aa71ec6cb235938ee8728dd69c27384c421c8431a5938be32e86610d9938a60c88d409c4f1ce43a2815d269d37466e881831af1384e0c18d7e9c1706140c18c4c9ba7455c6e94c0396263102582cc03160a2f72686ccb71afe0624710427b9a1a09ea702cefb1dee13e4689498583822612686cee509ee13e4686422f845e065a6b1c14b1ac537f60798dfd1d05358e0ab8d3c828f054c0a38d629bfb449c19d4df98d0a04726fac6ab158d37ce3a087350de537c65078a7b0716288a6f4c0f3240d379e2068f1a9a8f05246a34bbb974e02ea187cbbb1eb106fe0df830e9bab1bdc8c94dcb8d1e2002566c68f159a15b23f0c3b50fc21cba6e4c6fd213936ae33a90ac9b533d843d8836086bf468446c435986be22b21abc35906ad36863a2933c9827304c6fe4d9f843a00c26ccd20b1965365e3b090429b1307041884d858e3a0ce2437c43510de2c226c0cd171d820bcc7284d298d7a34a26b7c67d204135a685887ae963311d435e866892871c3c1698b191e9518061708601066d05ae0b590508c0305ac97992f11286180227ecd9309fa3772694c6c30cd1317e6948c5f0312)) (q (ReplayFast.packedGroup 6 0xb6419c41c79d321c4413b416398064e72097c12d14ca16a4537412d8b5e16d452d40919f6a03ac14040058b1a16840488207000a28d4529800314a629ec53c811b134a232446188591e8200bc0e38a5f108204b2002c207012200142d092230ba61d843d5812d0e16152c39082d90aee058c184833700f6027a096d223025e04b49758075004a13bc76f80c9002109de3468ad0848b09149d3818d03163152122d1431c69081e048800504ee1684911812f025a4bac03a802509de2c7406481fd8ba600420e3c5a30b7a309452240b58ce63752048c091000a174c05a40c18006295a05ac7ab0f0216842c68a91040e02d42e4813d10822f1481283a71526071c6408c94816b1c846db82e1204a0eac32c8f5119021842048c0050f3e40a40488a3514f6294c33986fd04ee283c1c8901b14e1024600285a10ec2024427380c112b902462d08761000a16342e9879f205202442bb80b501831c0c6cc40b581221d8405a83d70e3a09dc39288e30e8a089c1a982e105c61d241d188f126f2026c04a85711a1a2e6c2db85b526fe219451f40b58e3a36843e787ea8123024413b87611c4e256c76f858b085e1a3c57788d911aa21f43d885ff147229245318a75139a2d52048c2770122256c1a9809f12ea0e8c69c8e13128618dc1ec8dcf09f6337a04fcbfd00224bdc5a78bdb17c5024638e87611dbe162c5e9844911c600449438339052a033a039c32b160e0ec2002c5a10b1a1884002809f0ba60f4c1418cc500e61e040018a5708ba232c43e8243152227c2039c6210506174c2d0858d00e602d4122870b0c4216843b0858d012207f476f409185061a3c1378091079e2a5205ac68f04de331409692eb080e02d42778b1d0f06030404843d3a44614d4210863d23ee22ca147cd3f030e062c6954245848a48320fec6e9048a0c22080ce131286210c72a409f8b421d8400287410e6a0c2403a807b171e1e7c2e983d324462574080844303fa1dbc04f41fd8e6a1cec16d857703fa1cd48d59315067104062d08761000a1d0439a8b8f1d06001422385a10ec21d0439a8b8f0f3e174c0808df30aea027e080876107a6488c943833907620a540ee828f118e027c8558912888f16843b087410e6a0c2403a8b8f0ba6488c39d85772356033400843d38e7a058a060c5b1108a28ba048c091147d02d645083d3113d02465248a47147a0b2c5154005800a16843b0809109ce16ec25c88090b9210840608bc50af21e5405a84e70b16111c244457990ba173458140c18b4221042d085bb074e0e8c0608db68a8b393442244b9800a1eaa1e7c8d5079e1ec422ecadd0dfa1bdc52a440791ae23541e9c8790f6217fc53f8a570e12298a141ca79146a29ec52982cb14bd09be3878e8a84b31c5c57941fd9dbe13b4743413b827607f46288d9c83fb061c0c68c62827738ec7104091800a18842c685d30f561e04048813b000629545168a5314ae092437b866f15ba0d744368aab119504ee3d585a116ca04ec0fe40918f56174c2d0858d01220964436896d1f0615dc2bc8283184e09bc3a880c707a61084353840085071d843ca879106e6453c2fe86f284b31eac124ca910f561e04103c00313e2286c529893914ad02463d585d30b420e9c04883a283fb42ac1d240b5a696043c2fe8870816702cc05a802500ea0504008413b9b6e1eaa060c21f0ec215e40bc826f158a1a0c058878d0d5227a4302820704c50246390902505c20eac5488db70cb23d440bc826f03fa466405882cd036501ce5408a8314ca28ec1658a588037073c42540058c4216843b0858d0ba61d0439a879f0492110c00292c312ba0f947b583e924aa006c039817b012a12ac355845d205101ce2218f8305ce01ca00dc36f1a5d00162d08249088602442e9879f0e6a1d043b0800501821dbc58e86f10e4a1fdc25284a70d562b6408985711736258c00d40c18e820a0a002c0910ba61e7c2d0824908861d3439a87410ec212e41d283a31c861dbc4638b1d04b204ec03780c105ee08241d882cd080e001408944b987021e7c81485a10e6a1d04310858d06ba27a458e84b912c202ea25cc54511aa25dc3d884b8934f269c51a45458d3a1e247f58e1515f61b3c2a28a6292ef236446a887d0f6246746b98a7a8fef1cd43a087f6800b258c00249578dfa1eb23fbc42121a91dbe3b08405005a05ec04a8e868493174c39a87410b42092427392c308424af458187f68ae330846858ed91dba002c76d42498492174c3cf86210b1a40a43b790e10ae22cdc4d645718fe615c457747f78ec22f4c6f9457192ee15c23b7c7410b420a0e3fb896c8493174c39a87410b4209241f2825913d234ba12cc95702020e8a124c0910ba61e7c39a87410b421d8481482490aee27a41418df284930e043a686210b421d842c6876f074a0e8c721810105ee37cc12c824909da13bc2ba8669006204ec56c8b11166e384a588c8910532436256cc29b07611dbe3f98aef11aa15c43d889771f861dbc1e7497792ee2c4453d49e98aee34ea4d6cb450fe637c47ab897791aa1ec41e785ff95ba17fc4b2c6fd140d1dbe832876e8fe71a3c34d8a44812302442d087610ba61d0439a89772682196c3b0858b09ce00449a780750d0602d22b8c8d50f621db41e7c3cf147102462d08761012215c42bc84490aea25946f9461d93d6) (ReplayFast.packedGroup 6 0x1dd42e987790bd240a43d2877d04ea0f6451a8a2d146228dc7ab84e10e1e1be446b88d50c92218480782d122f605bc053837d0f6a28ba13ac56309b229a45278a6b0e1e4b4c46c88d7108e216443c905f04ea282c52d8db1061a18845208e6721b9158e26c8a6913ba29ac33782b70e1e34c43118a6689b316bc26c84330d1e3d5c88188d5201e223c7f88a4d09ba3dfa286d07725a513665298a79093b1c3c42b430da6be087c3ae84a71c62494c186837d23d6311a22ec50d1ae23baa1fec4cf09b21c8c1fe92c284f3298451b8a551cfa291a124d06305361d9a078c78925a616dc52340bb81da436a05ad1510c2900162f48004814b19b45944005800a16640528a6d149e39cc2cc8a4f0b1a29bc05a8a1f070e02ec8c440b5816a02ee4618f412032299a05ac899231227741c8905f1415029605287810182163405280b50ba61e843cf8248816b029447987810b1a174c3d0879f1e0a1bdc0018a3d14a616b4336845d1f92232c26e84e31092293441980f101760fa457a40a5800a16340528a8314ae138405a8567144d02d652b8a830b1a174c05a8a7f0f561c3c13c8a4906bf16ac75042798cf610e435190b7111a405c05b80bb13ca1a741af87ae816b1ea453d868f016a3dec52440b58f5216bc53d876309c2127453a905711aa403c8bd80b504f202ea05ac439016909e682b88d5201e1594322865511b2200c38a8fbf113a1a3c15982431eea09e43938619134638847158703157d127653d8439093a29d45318ac911aa403c46c88030e2e3efc44e868f2206191432a88a30566090c7ba87270c421864715870321f9127605d80b58d022232052c0050b1a40a4052856309c2127405a4563800a40a405285990b1a12743d58563136213848968f4511aa10822b1c67b0872223405d869d0b5e303224ec7a90b5e3d1489188d50e2a38dc53840a58b1a029450d82839f4a159a052c58d093a295405285af0dee1c3c8968f550db6158c141867b08721a8c44690170176276433a8892893b122452687a914a61c6c52885af091229343db905702de235480787b10da217fc1c0896e89131c5c27185a720ce3efc37f88c3140e226482f89d8850728f473c83930722276482f8a06816b16bc2b3912d1449029e2a088af1c69029652c8a5514a61bdc56e88c31e8216bc567407f827e119200dc621003500162c6800507aa01fc3c085a126ae16fc06087a10f3e15e42e488cb108e000c72c849c80ff00142d093570506163400285a120524d5c1ea807f0ba6029423c80b514c629fc52b8a49014e1fea052c0a514c629fc52b8a7b0ff6216c45e93990e1102962bc85c911863d04465884704de029422184a50d163faa03fc005091201fa22ac78320ae1c5c52e40a58fe61e247f58b590e2e177a03fc7a90ba61c942c685a120521d849ab83d5014a11ec2218455094e12948908577277a256c3558ad900f201fc5da8e2707b64c545a78e131caa37445d7863717fa07cc5ed9152814b1fcc57788d911aa211c3d8849d0bfa28e452480a514f517f62bc925a893b28b452980a514790a0e2dd8282891300149ab85a10166122424e826f000a0f542c685fd14c629fc52b87fb0b6a4c1442a45fd891212742e985a10b1a02d43d545df945e029451f45c98ed211745b8449d891200149ab85a107aa296451d849d0166299224eca810df22a0c2c689670ff512263d4800526ae16840ed83d50b1a174c81484891472298c53d8cc50d1e1c5c3b085b50f0e2364423880310fa02945248443094e129405b86590d5629d405d82430566234479c89e50c3218ec24e8e9e891300142e9902926ae16840ed85a10ec216342e491210aee4ef44ad807f12da25d471383810912230c04f8f412082297a2e4c5a10ec20b8438e87ea8af319b43398a348aeb0e4450145718b5e299a25cc4150a9e423402e4489a33a269a22ad35708863b7c01688d30661101e3528b38879f2c8463983b31a090bb65c985a9170d0a0e39192c281673e7c95e400581661e8400240b3800a168405987a9205216ec2c682ed14ae28e41418a49079e29fc51388410d8e284a1e7d2af11b210c434d85b709ce19e41e789fd095a14b21e7c849017a0f3c24642838ec2110c3518b8308f229d41f4828323b90bb6176840708aa28dc51585b71cf237541c883d72156280a22ac673134a230c7a086fd255e40745214421a55e291a203c2ed0dfa110c3518407146e28cc3878695203a237c33583d71f5a285a203cf6b02de110c37e87610ce63e4c38789a511863d043d786730dfa40744fb85db13be226c51086790a590bb65168a550ce61bdc7ec40b38b4200142c690290ba61ea413780b514ae29fc531854109be28e43ab85b5234a2f3c7958f1511ae0bb422a8a13186242ac96f80b2816b1ea405a8421080e111c46a87b1134a3ff2223c5b5255e28fa203c6fd04de101c51b8a2f1456150473c87e11c69101e37e8673134a446c20344218f5211e41f48421088e16d451744478dfa19cc2da901d14b910862108a37145e465c431900c884326944618f4120ae469453940b5945a293452a85b50169101e51f871722d90f662d78a3087af19d433989d487a746d48c4919d167d0a7e14f9174879f0fa439185328507188433c85df0d9902ce9a080b285034a2c46142598f0e462c8d28258840f))) (q (q (ReplayFast.packedGroup 6 0x13e38b87c4809b188c7404043841a1a6201dd13f113a2e92010c6810239007e0338065034a007c01d87a5126d007e0298065009a013c034892f003e23d41d483ab050624fc34e870f1fd62364401802111c20e6416282ab10be42f459085bd1201008600f88f505c2010c01d8937043e0df485e82cf00ce0144027806908d61dfc1ad8aba803f0d740358383070a23bc470803b126e010c385877f0042007c026804f02f607f2035c04300a60134027806b127e1e5c639406b86ba24bc029878102520cfc1d8804300ce0194010801f009a013c034806b02e205ec3bc8de31c16351a094c35d0086019c010801f02f60d940948cbc8087014c010801f1f2e00ec49b8567008624bc103846d073e1e6c01d89370d0e23d41c08053127e0ec410d891f0e2a1a5440d89170ffe24041f689110aa214ba236c053007624dc1cd83a907332384032804d009e01a414182c505562722103c043125e0144027871d06a2081a021c04f009a004402980430f2e24fa021c03b126e0d941cc88f5009e013400885a30086469446c88d511ba1df43fe887d1ec2209c23588e102221e9c49343658e4a019c032804d009e01a403588ed06b60d14625405380ce01940d280530042007c026804f1a85014e01d8937009a013c2dc80d500a6249c1b2846d0f463b2a1b2d0bd059f00ec2cd893680a700ec49b836500ca019c0d286af009a013c03488e1059e0adc41b403b80a6249c257803b127e3d5c46a87b10aa623d439e89088aa7154c0298927095e00ec49f8f5711aa1ec490f88ef00ca019c0d2804d009e01a47e188e1059e0adc4e4455380a600ec3b287ab124e12bc49f8f5711aa1ec490f88ef0aa61c2c85e857d2575154e0298927095e00ec49f8f5711aa1ec490f88ef00ca019c0d2876500a2008400f804d009e343400887ab02f60dcc1a88d84895f00ec49f85a30b5e16d42db8917122224042a98d590bc63dba029c053009a12bc8598901009e16e4008899f217a008400f817b007624fc2db84af00a60144026804f2142247c1418715017a0fbc2ea8cc306da0fb45d089110642413a257c5b90b4600ec49f804d095e42f45c185bb1202244448f90410b8e1ea449745c791ae21841f6900d121112be48f8567007624fc38a84af122217042dd8901122e445448444af809a12bc1f68b831201159e029804d009e26a2257c5090b4600ec49f89170b9e40cc47d8f010f66236c82b891e807700ec3d0892680771e7c49786f7123e1c4431180690d5e01ac31e868d0cda0194028804f095e0a0c16682b30076474474b879111de0cfc10344af8f3e24bc37b891f0c46463c470868d00a20134354821b160e0a9c15483ad1cd20e1c47a43f99ed605e40bb84430b8e1d8435186790cd22234250822907f2159c4c484ae8c1b1a043064485890a3c9a447c38513c11d663ac8af090db0acc1414439887221b243bc70b0fb21bca10ec689043a19a2436c6890cd10d0e380834290c72644513885d87220e1c500448b8b6e1a6c05e848a8bab11ec0678af68ba317542e846d78d1e19c415b8211227e0e1436b889d16f1216e6df81911abd215670d8c051af110fe21f8025044202ac58c484583e207d435a48439bee324c0c28db49013083432447f79aea060c70c47e1a67a482c08046118022488c30841118d1e044480047df88662b323dbc41502ae1eea2d6c9b114de16b4525448383ea2b92240c67d197111fe23f8ca51da21204766447f8906327c23f8ca08907120c5df45298a5231623b9c5950ee5195e2af836d0cad1ebe5a68b4916762b8438a83ee855b0e3c1568a1286370c6c29b45b980ce01940d244fb8b72430427d8120891329645268489149d1d4e2a887528f5b13e42a4478da0da16123bcc7df1a550d9e2d483668033170c00c4775870e233c84e44b5896a0d241de476f8b6a4a7c4054553809e431a29ed3570a7a154c29a448b891621247c641119326044239ec3871b91192633882b70ffa21f4324472f8d1a39a235bc17509c216bc58f41ed991e0ed464841118d1e19c41c282110dae0adc89c887707761adc1df81ed082e054c088472784ea17da30ec4e30b522b2a141c28313fe39cc4f8428393d64a641c3828313e6458493a8717208218743d688d711aa27e443c87b119e618cc92e89fb0c421c244f8428393d64a641c3927513e20a0c4fa91f313da19cc73989ff203627da141c9f1000627c494d89eb05064a62002c77d0bca0012389c5b50b6e2aa236dca6914fa2c5c51146d18df61a9e1a2872e8d1710d4566465584de29943898a808c9321dc0db8d56844308846cf46158c2a192432a818718fa13e463d4655999613e4664464998d613e463446158c2a06140c68ddb09f2377230ad3a50326369427c8da28c232e343088c41030a3382308c18d030e30da2e8c5d104e917fe70884a68bbf44d45db909485db177c17645fd8bca09d22efc5af0b6a2dea2e5d1a31a99172634e89528b4319f47d64567928e3e8c01845638b5e223c3d988db1ead136654585ca893b0e0c4c7430d93162a1c55a4275800a1e7400287a7000a167c2cd875d0b1a029c0bf90290eea174c3d2877d04ea28c45348a1f149e29ac4c986c713ba2c0450542758b5e09d40ba8b170ace369c6eb83b509ba4cf46e24275942e286c24e8a24814f00142cf859b0b1a) (ReplayFast.packedGroup 6 0x1676461873d14990a8e0018a4c80772984347826f0546298c2c4803b20022874450861310f236c450442a3856e19c447c88cb10fa0a8c52e43ad94c21e4453183ad14ca3f042c4c62314b90eb637b83ad2252282490f8345119221e46838a5c8a631e945314425a062005a1dec3bd14c610863368a1d070e293437e901b14b90ef650e87f913b6264c51786850b3e1b5a19ac5eb04e90bf615f821b15590a968f687b883a307443fa82a484771e9c11d8a5284e74eac07a423b84760e6c12fc5e9092108ee3ce8a590ef21e9411d424d85c246ac1d491e5137601ec7a793110666441419a423b8d1e202452a8a070cde339438783450df618a48e840d38bd23db2057c17904ed020e04180af23e6167c3fc87a5089a40a405380d3142229ac523842111aa403c7b0823b144a0e0c866423b8b3e1e948778e8904e5034e053916f0b462b3c46a8f61201e235c43c8809047612441c085df0d8e034a11dca0b140a2e5450040af8106093421e85a30b3e1fe43d2844d2052029c357875d0e0e45bc24881e30bba1674055825704ba3f9c057862109de16243a4816f0e1a1a3c3c188d51ec2235c43c8491070245bc226880904be08ec37c870905fa0d8c50486df21e5097e50883f514490936041844d014e173a11dd16f089a280450e8f4b0a822022041c59f01061242078c24d2471020e041839b07021fe43d2844d20521a3c3ab80a701e2235c46a88791ec2177c0698b170ca6293c5058a6b04be0b4c59840d39402289451086fb1a0d020e21e859f0b0613bc91486870d5e1e943bb86f1044211340538875015e07640188083077a08ec72f80bb0bde1fe476190230aba40a499080d3084a2cdc0b18b0518ca20a4122442581a605bc098864f0d1e20240788b3711b61f940cb8425077245dc75344259a12307c76b88291da907660e1824b03b24ca211dc43d0b3e160c81187a50d0e1674237872704ae1094645863d04750ef62cf8687077a10f44448e5f0b060e6c2fa90590a610ef62cf849107360e040cf87f90f4a113481480a7077a3d5c9698a6b0b56291a1dec8d511ba3d8441383bd0bbf177c8668a01068a28922efca0b068a29aa057c0ab04ae00c435c86ac814f029c68c80ad015622342ef8d19015602bc1cd80ad0eba49441d8817f24a60a0c159884325de2d722efc8e90b7a2f248eb85de911b167c248488995ae1dfa053c0a70ff2280a053ca3b0d1e1abc44487a5145a1c0451b86a70a7e45bc2f680a6911328ec44487a5146d222650b86c7145907b60f68c6e8ad345ec2b484331459220e0fe884483ef07dc70e487785b21c2c0ac9363269d2116391917e901328b42cf8273101221144ec846b140d21162cf86850dae286a404ca55068a1bec31488188c930d1428642738b3e45bc67282730b3e1a144e784910d1e45bc1c089d9101219c43fe887d0c923fa46ab820b096206dc7e5823f014234649168ce3108a2bb41d49054908b19c41518a5090131a3c1398381101109ce46c92d314a9084e2a8872683ab456457a80bd096e084c0ea827280771a3c01d47f98bd211aa3f8c3e926be4d5c73b88a48fb33bc452741c78cda1bdc58683ed110e22240e387b1114242741d982a28dab0b4c1c186d5114d1cc62f08a9087d71bfc339839122d10e761ce8a590f42170c2a88a5507d6286c5288a910e57294c14182b313061a3634683871cd10fae2a88a55073a29643d08a530b8620cc14183eb0c53188c52843eb94a61a4c1598a55178a1e741c08b6114ad0e762a88a550a7e18a41ce83eb116a3d043f843eb8e1e3d2c7428a070ef2295a1ceca550e1e14fc50d87230ff2281c4208a4f0fb2295c3ae810d0fe2235c46e88790e561cc4369833f197a0e041ce89d904220faa3f8d01914a11f6638786f71d0a22dc45a8a9b1ec21ec47a088bf0ac21e1a314c55114aa1c3c29f86210fe23fac31488d911ae235446e8a570ffa21f443c8f61104e3d2c503877914361f643d38a528fb3241c08887d88c53154452a86f70c421fc4387853f0d4e18a43ec8a068fe31a5452847d9a4ba27623e2c2352139050608782e11ee60f941cc814100ea43c23dac41508323c7a3d1c6610cba03b47b2479b8aa202a60af80a88f230e6c5d3445188a243823bcc5390bd3174c1fcc5e90bda1794393412b9f7604aa00fc01f07f11da600f88768ba3007c2e8443f803e10fa393c01f0e4d001600f80048443007c11040a7803e029a13ac01f04e917f600f85fc8ea3007c5e94635803e18d21abc01f06ad0b0600f82c08d53007c65d443b803e10ea11cc01f0471128600f84a0802f007c00b4699803e40ea2e3c01f12e916e600f8ec686eb007c1ba4567803e25ca2a9c01f12e10f8e00f83e28a5f007c4b64501803e25aa082c01f0209134e00f8894895f007c4b4446d803e14021cfc01f0f690e6600f896086cb007c26942d7803e257a167c01f0fb109de00f875084db007c993420d803e2562103c01f12a907f600f894e8353007c4a64171803e252a094c01f128d047600f89448103007c4634031803e00c2035c01f010101a637b866d0ed2232443c88cb10fa222c2fc868d0c460b5c44187110546341c03488450d66055c2178e8f11021fc413681a903a101a6346862304ee43d4359406797ee063c5ee4065831631d2029c68f19f101466c8818f1991)) (q (ReplayFast.packedGroup 6 0x212424383e903b51656156854d0b6e15141e08691089a1abc381859514ea032c0e8871513ca23644008683111629b43f881da8b2b15342c4c241134915361e083f507ba15341564545855a0fd42c483c107ba15342ca854514c516561ee82ad07820fd42a684310d22074446c88d510921ec424389a524391536348866f1506296437e89a50a6216542a688cb0c42279c42385d715bd16262db85b314c915167f18a7487eb17a41fa45318cde15144d243f587ea1e7c259c7811e090fd61e083dd089a12cc85d8e7307e912ce1ee82ad07821a442268e7314ae16fc91486f70a9a27649dc8a07072218a460543f594ae355452843e18196278a1e0c25f02231ddc3be811086c7032c4ec411187021e9415683dd07820ef43b284310d22032c0e889e311aa1fe47308f6114222894169836302de29cc38a911914c24aac40d811087830e04156869107ba19bc1e083bd03a2236446b888b10fa20345aa86b305720aec311862b03420f843fc8a0d05f71c3c37d834505a635b436383f518120bea1f0c0cb13bd0f0615683dd077a1a4433780cb03a2236443e86b30c46277c7308a20871f27740658a6e855b0ab452491ff071e292c1e0838f055a292452587f907c228121c7c2ad14921e041de42ad8cde0e3c52382ad0966292c298869315220a0a298c53107ba0e3c52386f70a9a275c33784b314961acc44f87b11e9a0e041c38b99143114c61c78a470c46290a259c6f70d1e1c3c06581d108423fdc4eb88d9140a28641cb821f1645111e2ca8a3c871f1e7c1c78a4a847f08fc44e42ad888e16fc22384b30b46292c1568d64896716ec51f44478b460f74520864b1496111c2e18a3e888f164c813906b10e61ecc37f8847119a28143a383d5215622644eb43dd89660f740018a3c8843090490f43dd89660e3c1ee42ad91aa1ec415643dd896629248ff84b314920f7450283bd07c31c3c06581d113ae235c40688791b6218843839243036e0f8450c85e91cc10f762598a49077a12cc52487f9078308444eb438f84820ab64d28a3c8483230c11fcf4103a1083e5248fdd14e907d63e88a1a83a31a3c0e881f51c2a0e520facf5703ea1a3c80c8feb14421b3c36c85711ede3dac2c6816f168e166c53a41f5a0324abc52141d18d1e406470a8a5d0d1e3fac386878920324b4c3b1857114e6139c17087ea83433ad448e411194d61e9453640cb87821a3c3c080cb103e177c7a08feb1c2a14c432a40cb8782032c0888a6303421c5452e41a18782074452641118d1e3854210821102221a3c70a88d50f62236444587fd0ce20adc38b85b500a6105c1c9921f077e0eec47b81a1034607d41a5880f107e18bc823411191aa3d8446c887d10061ff406583c10842188410882b7126a29fc08882ad144e083c11f8703196508fe3b180a8841f0b8438e83391cae073c1d48897050507461c9895681971e9438382110d1e0f041378feb11b221f449687fd11aa3d840888a25084219c415b8a610b6a014c20b888b1252188411686af1fce19fc3bc81b714220e3c1df83bb0196090411f81a1034607d4141820b041e0f7412681d10ffe3f7452343c18842188410882b7045a1a3c35784470b12406446c88d511ba1ff4445887d1ec2209c75a8fe9022212c42ce83c10bd628943bc8fe70cfe1c1c50881b7257a0e3c065824d050517ae15b821108421884223858920322374413868f11b221f47f484b10b3a1e941e0ca7f14921c0c3a9833f0782067c2e082128b3b1a3c2c4901911b221f47f4888b1d6a237441388d50f621ff421086250c4e111c31082110ce20adc3b28393203622647bb88f707761bd42c681a103460cfc9bd8753089a291c7b782c88b1310843108211056e1a3c53985890b3a29d41c985c10bbe0efc1dd819f067e084c3a984b10dea15322efc68f1042207c3d88f4121c6447a2cec2110f4a29ca2c4ca43088f111c141853ba55e3f1442f4447888e108431082b7255e237441387a5055a1c0c3a942ad845a0cfc1a882ad0775111e108867114e6111c53f8393225e2952223c67f0e0e08445398715125a19c415b822d0d5e4abc2db88d911aa237402987fd10fa3d8441384b3022228dc51291f30c260932210c671056e14ec44e8f41255e19c415b853b113a3d0444f87b11a623d5c80c86cf0e2e447c52e8a4314ea2f242b84211884208441c085888423111c310870f0ce20adc3478fe7036e16747f588d90ffa21f412082111d3516762238623056e1de43248a0c8b13097c223c6af0f021c943d544218e1e19c415b8d30877b1e74814405d89f201721cac03b054508662778030807700ec52f87a7072a0ef4531803b14be1e043d4826f0842086452d812f0bbd108650e8a631f4a0e1c01d8a5f077a0e543d48a610dee09bc37082d314120b443c082830d3a0854748878511be05bc45a925d177a1884754872d14ba1ba419f908110950e565318a1d13b60e546d543bd94c628bc01d8a5f143a0e543398dab070e276c52e871520360fac37b8a090c6629821cac69514b900ee1de8a09143a00ec141842114c60e0c1ca87a504dd00ee1de8a09143a00ec530853107060b4c3c0866d0dfe167448a91091e8205bc223812f075b17a41d0403b8b1200ec50486fb068a206201dc3bd0e4a0eb401d89da8bbf448c52645b9a44a16e22cfcb631499) (q (ReplayFast.packedGroup 6 0x9d47e34495892a025402f85348bf31d8c2a9822b0061179e692859b869a0d3c035454d808e00d486b400f8822003a038c10f00e247e2285c39925750d662fc86950e2a0d64440445388a6064428585f50bc230ba285c4530322040c0c780470bda059c0b0816900f617845f28c331862307c5ee8c2b09f2164c60a81f101ca4cba229c5ed02b605840b48bdf17e62fd441e84f90fb621ac40e85e117ee2e742a685f517e21054229862917da142c8eb8bee8b27425c8e792f7051219f4573458f8e46476c19b4567a04a241443d450398d6065469944b7a4721ccc67a431b8de20c6a244cf09032a32d223fc17f07be02547b6811702f50ece1958f6684ef33ec6778271187d003610f800d23e100b605583e2801b2be4077821f0ec6023c5619253118247a497790d101b606949ad81690bda17d46768b9904ee05f403f849107fe44d4292802d15f2023c0be807f174e1a24926800d1df611746578d131dee13e45754277838609da016ced708fe32c2006c3b319fa00b400642779b3609dc7ef44838bce17f21afc35f0b662cdc5b6435f966e2d4a176ca31147628ac3458a3483cf07c40f38e5a85bf2bec17642779f0609dc2bb922882c74e745898c350316058a165c85b1d650a360bf91a31ee500b608d833f05e200544728fb102fe00b437882df0acd09062448a5684771b74541421d97b22fac0c48c0080ff0094015872300fd034e19a858280a70a5498a403d8196277200aca07002a282c01e85910b1e284c324864b00a6285201ec015141613843258a15007a28142d5843506be159450887b30f52236c0e88a0e814f0054505803d140a192c50a80a71426034c8098a0f0f5228441af8a0681a7029c5098015043a282a053ca07007a281400a8a0b0c9628547c288d5201e029c2c685ab086a13842b6816f21de27440658648814f192c50a8015007a28145058f8511aa403c3f7823a807b17a43258a15007a283c0538a0101a6284c065916f13a1034e00a8a0b12ca034c10ec591140d034e01e8a0f0c9628541208adc814f034c01e8a0f002a282c3258a1503a223547b087b1014e28443d291951425029e3258a1503a223543d880cb13a21c940538a1313221f12069c0151416192c50a80d3142618cc24840d3807a283c337864b142a00545058593011b07447f09166807b1e9c50987a91422281c3258a150e1e00543018a0a802b0a342f48015007a17a47b684ef0b7a48a41d084430ec21a8c5c1809500620234501821d0a05023601e8479011a281c2f48f6f1412034c146844d05964d5c3108ab081a700f437280d2851b284c2cd803d1c7e1b943d38a0f074205bc221864b142a032c0e889d111aa39843bf828d1ec228041c08b1b05050236508808d0f4a284a046c483096e0056507864b142a00f47b78a091c2e23543d884430ec216f450389a514061324046801524a60fc2241ca110f52166c509864b142a283c2cc8a070b12280a01ec483140600f450981db0c91120e01e8a130c962854241803d0f4e284a241ca0f00a7032c04189d0807b014c50491f3007a120c25bc7a91421120e3258a15140a1c3c7498a03134a281a029ca05007a281c3258a150b621ea45088c250a82235c430890d141900f63258a15140a1a6c4758a0f03b619b450191f30b32282438b85b11ff2235c46a885910c221e43d8860d14221bdc0d38add140e3b0c26f87090a82117c806880b20e21a043298505007a1f5c24184b70766014a329c3d509fe11bc2f785dd1a4118363258a15141e28140ed8a0323e628242d887170cda1a6c50386fd24e621743258a1523e628242d8869b0cda1c5c50386fd24e60e047fc88d50f622b742cc8ec311ae218446c888b02e228342d283ed121a188427c860d0e06475c38e87c11a3913ce2798f388c971e040018a068c931e9c507435b86b6414410082608c7b28e40ed8a7a8c670e0458b462f850621b441a462b8e164cf465e41e1819a1a8c7b240d78c56035c0f0462b992203745eb462982a21eb2313ca890eb114f638d853c861f1b141874181830221c200bc397002d02be08e80ae8c4b085c3c645fb81ca343a205c40b0f6917ae33287a28bc71bc43a843358bc60cd2172c2e50056043c19e45678442159a2efc5b11d55175e374887e8b3b0114608405780ae37f22cacc2b17b206545f543f98d121d7c45c92530b8a0fe49da44978d72220a167c2cf0ed236240fe4285850a3ed2086c7230219123e24b87670f46123a0b2c1650bf515863b085850dd2495a06dc0772389001e22b80db000e44cc42682b9098d15360b78fbd09f2121a152c2b9056e0a92038c0ef00e115160ad924e8a63054401a841523a911a65b492088847108c23493310e85121e2b08a4e87eb0fd4243818b031a2fac9298c4e890f34349298c2a87eb38846a08c01032a494c63a43dd850a20b21e0ccb7055b0ab40c98191189d0ab663181951a590a0614088f8813302642c542118b2227620edc3c107ea076c156869107ba19bc1088a8314fe074446c887d27321aca108c3dd090e14c410881d111b2235443e87b1014a2694310925d0842281a108c1d111aa1ec44d2821113b114c624381db0b122952243c3f514b2076c1fa86af055a461429841db87820ab41ee85450a9a16dc2ca8a57202a293c0ed905714a1076e218869111b2) (ReplayFast.packedGroup 6 0x235c43c8b17071e21044ed87090c46277a0e9c1a10ff203544ec41a183a606843d3803b144506860e98381002a1bec1a2868f25a61a9c286881911b2235c20c82bb0572188c445880d1442068417d41d38eee03543d385e90f4a39841c087770ef6278438792d311ae21e44e883451b62143431082b31fce074c14141f9870a1c3c7f588d51ec244e446c8803055647640c28ec481ab032c3d3803b01aa032c32841d984323db206ac0cb0f4e29c42f480d50a720054382828281ab032c11687a70f4a184c5d387770ef603543108ba70ef61ddc30987a70f4a3f9c0e9cfcb235608941d48ba7049a4af40bb81d303fe0a720e9c07525e62b0206ac22d044a093495e87ff14be248c5224081873212b42c1402b81aa249471284f919cd00960158025080a02020e3c76305c20df432e86610cce3d9425541739062042404786e91f3a418403a801703a504ce00c87aa822b1bc41718115095d035649284f709fe33a204ec0e907be337201dc5e900321c943d5803b0702124201dc0190e4a1eac06a87f900760272085d019171500ee00c87250f5620942f480d50ff2294c1ae884113c200ec37c870f0b6a1dbc8618787068e0b5449088d711aa237443088791ec2209c806845f0e1244dc206818302de05cc1df83a1056a04cc52240d580321c943d588250e1e283c1c186fb068a0b4c54b86d5116a06dc5d98db0819b1c8c1f2409d86ba223c36d403f870e1bdc3ad86431f1e4c8a00cc7810006001c50d80190b862a44141878100061e843ce879f14ae294c3ba86f7096500663c08003000e1e843ce879f072a027406a810b003229fc53d8a6d2792188c2d48445019a292200cc0070f02000c04e80d5021605fc1ca87a10f3a1e7c00c854b038e0ebc01f41c7870e1c845968113039e071c633861d148e29144618d44838f29ac53481c7148100661c3872107460054375888700320a0c1d78dc702ea29ac5348b0d165a290200cc6ff05a61c641b38018821716fc548803e81ab1e040018a50819b001c0bf87a10bd21e742e28a911bba0a0c85d82b307f240da04ec0070f0248c201fc7a10f3e1e043958f04803329a453582b30d19001e003833f10f626843d0879d11e61c841d585e90ebe1e0401f809d0b7e1e6400c8a9124462a649a7834d12c646b41818d4b019a000c4d78b0b0b662c3a066c33f077226aa04ec79d0bd20eac003833f007e21ec4d082e10e421d7c06a8793013a0c0c4b186852351027617080bf021e03348dd809d21d6432c63f83a681ab0eac3908007067e268443d879d0bd200fc5488db7019b466c03d8f5c807f21ec4d088330b862af409f9223064a40946db8bc5240a159c4b186591a3607e41318312803316fc2e3400780320eac89480070bc217d43d085e90f3e40946db865903ae48b49ad8ced0e163f4200cc0070bc21e843ce879f0e6240946db8bc50cb2036c9d69387074e159c4d0887b00e206ca003c0d50756001c066803f0f4217a43cf8d051522006410f872105c221ec81289630cb2042c8d681f923362af47ae410b99da34140878263011e346c018879903b100661148007800e46ac1d5803f1c0603343c983ab000e08941538fe50bb200fc3d0875f00323cd40fd816d021e042c1d941fb819a0eac2e1803f02b20c32085c09d18fd006601f85c31ac5001e2ee85d9019a00fc1d587a10bd2035470185bf0b860c348cd815900fa050c8d68d1b193a3afc75d8ebd1a0239d420a84f9182e115c08580071d723adc1e3801881ab033401f83ab1c0637040c28c9c819b00fc1d580d503f617142e1889121d203320fdc34d1b6d035654891ab106600fc2e28d6b21b503366e093971c0500fe06a879f25e60b84479803f019a436c8d4403f81aa1e7417083ab007e02fa060c4f9247500fe06a879f0f42030482983ab007e1e4c7f285bf0b860b843908f5103f63d72060c03f01aa2e641c082c705521e843c0800314a61e743cf878101823c143978a50858f170c3cf88f305c20eac10f837f0c9e4bcc86d869f037221b441b41b98f42442a01fc0d504521e7c1d58f370cc219643d08a911b6e0b8439085e919da00fc3cc81d9015d00fe17292f325e205f48f2808f067a06e496b803e845303545e2879d074d035611480d5058e0d3654888f321d10c0e16d897c858f08a418182db07561e84163897d07561c2c3d0879f1e6e0d3432c9328858f2a4489482c684530c0c06a83ab0e161e3c2e185bf0452172a186cc9d03123582163c2c70c5e20da114c78f0e761c2c3af84050b7e170c2e285dd0b460eac89487a10bd21e743cf822501360dc4114912b058e00c422783cb02b22f5441b8afd151a0c3426c906f0c4d172e2e58fb886070eac06a868512c60c0c3c785c302261cea181c963270a3ee4181887a8d0b2a441d5928310661c2c3c785bf0b9503561d582db06fe46a4894870b0f421d7c06a88f322550356163813b01aa0bd43178e748cff06440c98c568ce332940c78d668cdf0b1c3178b208ca738246e181871dad192e6e18bc71dad0b3620a8b8082d705ac2fb4205840a0b3228dc51b108919265e18d8d1e0606248f58cc68c6727849288a448c531f249a942dd83162f9a0dfc2dd037d13c6278858a8c1b1124018454d8d761b04334452d828a1532076c763219e03b429681e0862b0b6c18a837c8bfb))))) (q (q (q (ReplayFast.packedGroup 6 0xdc41b782d713d21d3c1aa83530a16044c0d88019007606b404983a707021d3c0ee8fa123664804077902905061ea459581b310ca2bdc15c41dd85aa09140b184f90f521c9c1b2823903a506c620189890e4d061e01d83a30135060e5f48183030e0b720c1cbf703062fea0aec0dd211104fe174803081f3083495d409b803200ec2f4809b027e218c3a2874f0e9a03e40ae85e101060e548fc841b08b9057601d87390ec21d1407c87a9027e04ac431874f02ba1c9c0ee85e90e9e0d541a981b083bb17a43b0811511c5057601d87390ec21d1407c8405027e218c2be85bb0c9e238c0bd8319012a421207cc03b0f5217a409f87450e721d84095809b10c61d3c3a692ab0742057400a839520521c5c07c85a30a0e06be01d87f30c7a15e423340f98742161c91f872708c203e20aec5e90bc2161c32d860e81ab3bbc77a84571845026e3d4815d0bd21ce43b0874501aa101409f81af11c60f942c0876106aa026c56a88f10762374c563828b1571026e2be85810ec2026a0d8c23906ca394407cc27b03a5026e100817b15aa23c47a8809b1ba62b143418ab9236607740b5823906ca03e20d7c03b03c6218c3b086f103621404257933d241602542f0908482bb00ec39c87610e8a0354100813f10c61d3c3a6815d0aee15cc47191110dce482c18d91d708ba0e520aec0d5027e057456a8dd282bb04fc06a815d0e721d843a28405035e160426981b111c506be2c186f104d248a411082010ec2070c56289050f2a3d420aec2010ec21ce43a2857d0afe1e4c2a388e30cba2b1488840d5827e1ea439c87450e9e1d342f4815d035e16fc06a41af8ec204aa06ac03b0ec20bd42ee85bd0b76178443190291a724cf4277857b035e09ec06a8f9b03a506be01d839510c634e418c831d002a34e41d887610c123914236829b1292157c64389c9035e03540e9824b005a460a0d7c4f9131e3be43588a2282bb00ec2f4813f10c61ea47de85850b0e085c91f82e30032070c00a8395019a07ea09fc5e902ba08043d487390e8a1d3c0b88355174e22ec95d92bd027e1f04276831f063a06bc8d9920126b6100c141902907fe129c59b8286835f1c9c11c836501f2418c6f48af90cdd05763a282e1257604fc81885e909de13b418e8171006212840da413f85c24aec7b3837909da1282099c4170832379a04cc03b175204ec9298099185604fc185915d05d604049118e211bae345c8e687d70f96486c97f4099807604045d49223027e0c2c8ae80990e16114465e815d064e1f845cd887709d20b3c2408132827f3b8470781871b8d026600c813b020216b404c835f027e139c2c581af09e1026644880cf09ce0262185c03b002a264466791c917950b8e1e884ef0c190ab601d8b9a81430b8c185400186ce35f46bf8ba319aa000408083f51a8233b40c68c4f014202ec26684c9071a0f9c6bb40a19afa02846bf8ba30bee0064156838d164e35da156c471245a48e42148fab0d020e242d6400199aa35f415680011afe00642f983251af613e452c85b50b1e2932156c03b1afa35fc5d182ad01d234dc929834d217613e45d68d7b0be20fc21b3c03b1afa35fc5d1836725da434438582ad0ac203a492990bb0bea0e0e5d683f086cf00ec6be8d7f020235049069319031a01d4627801921b617dc8148495099216d42cf4001a1a233546768d7d174611fc20183df24a60894355847b17d617d46bc80011aee4d6c7d5434d9afa35fc1568d2d1a6e121a192cd7f189e06346a085f50be617b46bc8d7b23d235f46278d7f0b2a115c41d884d0f8e10aa189c2d30eaa235c46a88ad0f621902186c5e91bb90bee01d83a685ab195c22d42c7807632c2117c6bf0d8a1f72059c2e107520cda00fc0b3003e08bc8f982b99456076c522401f816608bc00f88410f5208d48f982b50572230c7a0901914850ad62238a2a845f1c8c42091f30b76139c23d85b70d360ad429b8131058e1ea400f82350f1223543d882b90b1a48a47de83fd02de08ba163c03b108247cc31e80150af20e4437f91130f110aee01d8132856b00ec34d85b708f647cc15a801f0c790ad62a8853f108247cc11a878911ae235443c87b1057216340e482b5010600541ce86c705dd0ae683a85750ed90ad60e480a70e1e3d2a117c5f7033e08bc3c4401f803e16dc15380b38bd23dba00fc03b108247cc3d482b51472295c53f86c70e1e469451388d911ae0a7c424887905063d2c00f869d0a7e0a9c059843122d50ad64208014854f00ec524429d8e460cac29b4181888616f40c04287807632bc0068cce84bf49549b5424d98f6143c63b40438cee010a0eec28703ba06a433440478096011c28b4249891e0922114c1a9132e18aa0ffd1e502fa043c232413782be04da0d0c1a114c906062c3858309de06020fdca7d1446263c52941d394a6076c51641a18196276a09bc71d269d044622c8c1d1d9103360ed80cc81ab0d8c52940cd9476032c4ea403b80760ef2041d2ab0b760454066403b8f4a00ec3d38a7907c21e9c3d2803b14f20064343808301aa044424f81db146d044606a80190f4e1e9401d8a79010617a42358a110736074451b8a2511aa04447b081370741035612f839b07021e9401d8a6b162e289201dc5e9092203542f4877b03421fe44e789d30f4e00ec0e981a100321fe41c080d525a6) (ReplayFast.packedGroup 6 0x16d40b7882281e30e1c34e821511be230c367876c81c3022c3c0807301060e1c36d8b1703a2293c46a87b10e79022e01f879f205101ce3d4803f83c6020c1c380f10436091409282791f4a30a4387803f05a6005458b8073148a29044208b89072a28ac8208fe11e9901ce0418387048a09e43878fa5007e0b4c00a8c290f021bdc0f1869b152a45a446b867310f201cc36d843703ea294a039c1e301e20afc3528279010616dc411816f048a1c3c54a88d710f23e9401f82d3002a0e1c6148781024a1bdc10d826b045a42ac92e81cb01160c5c31082fd1d0a1cb48fe918d25ea0d1c8348073002227240e78b250bba038442589c5057a246440387b6824b049413cc0192051049612281e301e2086c04183871f4a30a4387803f05a20b4c00a82790cfa0afc2678d97080e17a4177830b09ea412c056842725aa166c5698635005a04941aa42ef83c603c410d8083070e0914614870f04f2365c37b88df0c7e1a542b8916c84f31e0436d821b0d061ffa122c08300322a041228a7903a223543d8873d14a9091600c8a8103c603c410d8083070e09146cb8b1714d509160f180f101060064540821b070e2c5c5358b89003e09e2078c0192052020c14181e3070e3e944bd82150cda22d446180f10dee46d4455870f0dc20c4c1688015048a0bbc2c881bb24ba072c310808b0e121cb45339223072a0cfc42581cf1a490bbe3ec8082848b0a0c041838701e21c3c748816f0dee3e944558313002a085446191b50b1a22d40f192ab07420e540fa8a3d03c6020c141838712f6085445a80f1118646d42c688ab11ae1bdc7d2870f06260054748816f25560e540fa8673145a4aac1ca85b11efa0ec42eb8a5083eb2a3c38440f181060e1c141897b0ce619b40f18a79146e13541d88b1714d61d8400f83c70b3210f41e28395148e494c52a849d017a0054654925d01e215320f1c01901060e1c0fa89e7162e277400f8395208223543d881e313c21cf44ec41e383ea279c0418387162e277400f83950b6a0b740f187a91dc2278c2ec8edd0a8227620fac0831b5223541c39029162e410480c8395003e299a0f1c3b10d4a020c1c387a920522c5c0f18fa50bd2278c4ee870f007e1d8400f82d3072a00542da917f104605bc33c869908d9078e3d4902901060e1c3748723072a2c5c82085b511aa208c7b087b102de0d844f189dd26463aa41eb408383ea28640f182ef048a00642f487a91452288c0e888d5201e0ef41ca8083143e10d42d58f4914350ef651081e3003228a43d48a230196274c1228421002a07d450c8a8f124507d60f183e10bc217a41e883cb077a07d47b692290742024c4ad847f1d0d07d60f1879f14520f2c1ca81f504890f861e881e30f3e28a412283cb072a0ef439385bd03eb07d450f43d187960e541de81e30f3e28a4122848314361f4450f85bd1eda48a41d085ff09de38021e5c1e30f3e28a45108715048a1ea45118421002a21041e58a1e877b078c3cf8a29099e288c12284c9142e162450d41e383c6288c1d18a2483c7006451483bd0bd20f4450f8f6d17060e840f184ef012a2b5401843d1944a1c3c1e5c2450c06286a1dec245144a286400c8a290e1e0f2c1de8a1e8797289400c8a290e1e286454a88d50f6209141e58a17134a286a1e5d231078e28648f983950f5228942da8ff911ae218450d8541121a28821e3c5990cf61a8c0c043bf8a82202c26f89810a090ef688a8a1a87171bac46a838b1f2241747af43b3843e1a0c31d8fdb242d08464ee8211050d08ee11d8a58875f37846a7818919090eae35782ba842b085434e878482672cbc099840b1e590e9e12e90e906fd0e961d48282864b0c9452c43a38d5e1c9415d408b8e16306c950808a873b17841cdc39b1b1e361c6c9439b87363ccc2888f208737361c8a443119b1625046c14065832a019212ec2252255093e12782fa84b7097412d8310871b0b6c212428f851e1fdc6e642198ec208643b443898b7a43fa049c351012500ee01d8cce870b00ec3d5423b807608ea120c03b0481083e01d820e86f300ec31e429f80760a7a1b8c03b13210dbe01d87ae86cf00ec6624355807633fa1a6c03b197d02fe01d80be864f00ec49942c980760b22192c03b0aad0c6e01d8b62863300ec5b7430b807642ea17ac03b138d0ba601d89ca85c700ec49842dd80760e9216bc03b16b50b5601d8a7e859f00ec5a5429b80762daa145c03b14d90a1e01d89e484d300ec53142458076289a110c03b14ad083601d8a7483f700ec51c41dd807629ea0dac03b126906c601d8a82835f00ec5cb418780762d9a095c03b169103e601d8b74813700ec5a8409381361ce43a28187012603e42be8d3a81f31d14049818702561e5c07c412b80761d840498187013606c41b4836b11c613bc276856f0af6177409581af074e095c0558031063a06d20d7c03b096d04ae0ee809302561d1439c8187013606c41b483e50f52168c1c08a2f16861c5c0d78a0283bb04ac3d4803b089a0ae4814863d03a62ffc95741b18e8a024c07c8186825716f4049c7450e721d840c3809b01260da409583e511c60c7c1b6874f0362059c7d092010bda0eac9ad87a907424b0407485870c4a1fa415c81d306be13ea0d8c36d002217a42c3821708920e6406740938ec2061c04d87450e72171c69d84e71c4e)) (q (ReplayFast.packedGroup 6 0x2b62a885fc814f0bcc641406b9a0a0bc40b1405582e21744297404b83de07dc60d40319cba00c2024d1eb15f100260248291064601240538285052200248df832b135d00260568049014e0a14148800900aa012c14a89af01d2056c03585f50bda142477f8f031e120c5c17f8efc815b01240538285052202dc0568ea506463b541dc8f07052a401a056c04905220c8c14880a7009202b4142804b0be6128a056c523083d012605380c5237e01246f780a7018a3ed472d8049052202b473640c5809239b402481490512396c02480c51bdd05262a28290818b012414880ad87720c7c73240a78036029c8d58291018a0cac2a280c5015a0dac3b18049009639c424d80491bde0a4418f8e6502920ee472d41498d8a4cb2062c0a7009205240628e6c829303a446280c6818b0a4419180ad018a26bc3b180eb048e15aa062c04b1dfd02b605380ad09263d4c02580491ce20cac14840ad814e031407480ac818b029c0248149018a0dec14a871f1bde39ac1db8e5a82930a440538f53038e0c7c0758c12815b46ac0e340a7814e344414840a78092012c05380ad0b9a24f430f891c815b029c14880ad064605248fc83dd135d05262e3801a815b029c22182910226162c2c191f9265609d2053c4430ec20a4402481d302b20ca418f832f0656006c053836d015a161c2a2825f04e9029e7328fb10292029a0e9cf6b05220c7c8f5813d1c3e493c1b68c12839701cc8da41a78dfe069c93981c18e2a29ca0dbccad04ee0bc46518e6304e239ea0a4ccf105e239aa0a2c149028a34220c0c2031cb905fe1af8217025d05d60398286824b0d7400d411f81de198a078c8f9010503863b18ba724a20bea064c4891af902b638586e5064e162a041c9d90032279c0398083003202b43b986fd019242740708aa3145e1ea438b85b52082137c55288d70a82218428983e9154211e41f68a9c81c301cc0418019015a1dcc37e876b01921914323909d087a25e43898f5f11b2235c401885910c221e44f089db0036275c3d4902d09be3abc4f183d505061dbc2a0870908be456424582af068a141420b80e50a59032600f91f3154d02b6056801913cd02b64618f412082020c00f89da814b0abc15880a50919020e4ee801901050296204907a811b0b7439d82fa8117087c3b18845062a07040fe407380320e4400d80a720be01cc1c989dd0107279c2d7864d13b101ce1c8801b014e417c1c9801b0722029c03989e71082276c38b80830b1a16641eb89d90dfa2b8a041c3910036029c3b183810106081c0458e470575022e1c0839300360e4405382d900e6279c42089db2082235c43c88d50f62216404586fd134a27543d4902d13c60f541df408b87262762041c17102ee33b405781c5023d01ce3858381117501ae6dc80c8807f13f433f8502805b00b46d28c7d032638e2016cd511aa5006e00c801b005a0b5404181b1007e0e542da91a511ae235443c8f6101161a54035801b010600b416a81b1007e0e542da808b00e60a9c8d288d710f21c3c04681dd099e029410d8407057e365c310828b1b622c5c5af8014814b006c04681dd0d4a020c016803f072a19e416a81b10b6a022c03982a7055a2c5c2f48181051501ce8d288d710c201ca046c01b005a0e8c16a408b80360832035c28303f222a4143801500d64972039c3ed00df4034110406b8c421c24110403f803606c4041803f003e0a2c58b82ad24ba0dc201fc621003600b439182d503621c3c04182bb0d92083480c88d710f236c400a870b05b221041458b1707020ab48738ecf24d60d3c3328308805b006c04180190bd21ea40d881dd005a0de401f806b072a3dbc2e0830b051605fc0ba85af1bb901ae00d80190362074446c887d06ce090c14186ab0d1e1ad415480cb050e01ac0378761079101be0fd830b0d2e0a2a01fc7a9003600b41bc8019036207740658287010617a4310803f072a4974035c083003600640d8801506e2263c110403f8c423dbc145925d06e22c5a016c01b003206c43d481dd03a2235c40680cb050e020c3818221005a188492e8987002a0dc40db82d3131e1c0417c8395067e1d4a016c01b003206c43d481dd01960a1c04181d111b2200c46a8f61007e0a0c10d82210d1200b4369820d00d61adc145406b803206c48f987ff00d60e5201fc8a90fce00fc00a402d803600640d887a903ba032c14386890106086c016828b23e61ffc1ca820d00d7248c153402d803206c43d481dd01960a1c0e888d511ae23642f4806b005a0a9a035ceb10d124ed492880ad0dde2c5c1c0837106ae439a016c22109c23d8480785ab086a15b4016864713360054106884b007f073c4bf402d8eb60d64106401b84f201bc0418073003600542db838a803700b401f81e324ba25fc00d8a70805b01bc34d808308f600fc0f183870cda02340e888130b1a236446a820b111621f43d8873d213a1b3c0e986890c7642ac92e81cb0c72294418b86211096186c5c880a5039e487415484b109ae098c056802d0aaa01aa037c08300e6022c0378a4503a223543d8873d147901be041808b00e60e1c037801508420b4c37f8f950e2a29c2037c03f0e3a022c03981e301060e1c38582d901c20f942de83950e2e01bc141897b01e23a442bc858d02de48fa037c76122fe13b422182d90d564b5412d821900de) (q (ReplayFast.packedGroup 6 0xac414185a323162364424821f048e0b841bf80131a7a0a1412f85e10bba16ec1b38f67000a05e400b822d10aa116c5748837082e016c0488089043a317c903408988ae467c5158a33145e02242ef40918dc6491202dcf51066e0cf497980b10365004e00c82e1043e0dfc8f290050026168c2e88091075640a42f0824705620a0c8c588db0fca02dc02d85cf077a043c185845a80b70a0c2d182e1043e0dfc8f2816f1ece0e043b187230b820cf41728131027a067402d80bd0dea29041538771145502de15882e1043e0dfc3b182d30216173c0be872305c9024600983ab05c2087c1bf91bb0ba21d8c123811708ee0242009c2e1043e0dfc80280191ece005c00993ad26b602dc04a840307be493c2a280e102d226cc097800507ce022a05bc01301b6005c9d682e1043e0dfc8f2801502de3d9c1c080190ec60eac0029029048e0ac414180b726b22bdc0be82f300e203b2009c2e1043e0dfc8f28019002e00540b78f6707021d8c00983ab000a40a412382b105062bdc000810f1a3605f417980ed86f616b452082a71cde28aa000cd0d00ca0002009c2e1043e0dfc80280191ece005c3b19253012a05f408783ab000a40a412380ed0bee18043918e11025a045c32f809106aa004c616830b03f628bc5189165146d024632f82470ec6494c10f844b01220e84131860705f1045e10f876306c20b9c1d3410991b2235444587b1180e083a047c1db05da28ba045d2eb061614841204057a41e0b7c2f481c3043e47c43b1824705be087c1c38057057e1814303808b072604740d4876306e61bcc10f83871062346c9298017174e3dfc196808f06b20c2c00a81b70505023e2e7800d079d022e1c98017043e1d8c97982e11ece0c841898d9b06fa47941e6843a802f087c1cb83ab03f20e1c08488e51f86023c10f83971f721c2c3b1933d01160c8408b8017051904260fc8397075607b43b1821f070e494c7e18fb905be051c12391250bd204240b98831110a0c0408e84af077e0cb400141f98756091c7e18763050a08bc1c985b9043e0e5c7dc8fc30ec6479411441ed872e17840ccc00d236603d40b088e4828f0c7c91188e480c708047e7401d843e1d8c2b2842f06c20a9a001c5dd06e2000c1418bab097a0abc2ec814715b6066471689c300c600746378dfb017a24a4849419995b617640a385dd06e2000c14185a3055e09e48c588d50f62236442488030d3a06640fc81ed1bfe0c5c09941f986e2000c141892905c623f40b880bd07a2191c322891904fa186424641ed9756006c0f681f906da27241dc8c4a83f320dc1dc891a83db01b40f641998bba096c10c81f8803b2b6c2ec81470bba0dc400182830b460abc13c918b11b61f945d584bd0ba638b4622801d00c60f6c0cc83d504e20d742de8deb1bda1ca416443db9756063c63d872907b618c21eac19907aa02f43878a4687bb475c2008079020d0f5e09981ed05c623f4039893a83db12f43de884f176207b405e84c487ab12f44e183ef11fa424a1e8cc99194e0ee400e43cd8c0a10121e5c193032a34aa1e4cd4919f50d8e1b18a588543032c143408d974e1d8c39184e7088637d404640038542000a08fc11f00050ece35783b2845f08bc00142b98d5e0ae21e3c40700050f163579386840b1abc10242ed8d5e0bb21dfc54d00050ef62fc800281db03b400143858d5e0e120f0c1e100050e8e1e28002874336cc00143798d5e0de21cacaad00050a7e14f800287271684001410b8216000a1c8c4750005027e357809e871b1204001438b98e2000a1c3ca8500050dee660800286eb392c00143719c5e000a187c30f00050dae694800286cf365c00143619ade000a160c2c100050296052800286bb1f8c00143598996000a1abc6af26b90d565be8002869f11e4001433f9d5e000a18ac6af23090c4e7738002861342cc00142fda05a000a17ccbc100050bce2a9800285e312a400142ef9706000a173c5db00050b7e90c800285a71f0c00142c390d2000a15fc83900050af635791ac857742dc00142b1a0d2000a157c7a900050ab6364800285531b0c00142858d7e000a13bc6bd0005097e35d800284b71a8c00142478cfa000a122c67b0005086633c8002842b1abc356420b8586000a103c6cb0005080e26a800283fb133c00141f98d9a000a09fc2e7027d07de17080be83eb356c6de818f192d07be2d5886e83c70b642f340d389de034a085c689021500162f6800483bb01cc2e441d380e6406a045c397011506ee1cb838c804b1d840124115822a178a0b8c0732645058e0048e4882930dd421e87630cd1049613585d4821700a421f40a58cf62c62001ca530216029400181dd0dfa01cc82081bb2381042e08580a5000607746ae8b7a814b042c52f80a50032042c00d835d05be1d8400181dd0dfa01cc82088d711aa21843d8911f134a1db43b58149146a163433592510c66417c53883cd1d8624341f684f907523452052c283024a042c52f8003187a23543d881dd134a02944bc8a34814b006408582df148a02f40018c3d11aa1ec40ee89a509be1bf45228717187a235c430804711ba209c46c884910061a740ee892100e6145493986470c8a4564052878a8293020c0ee410b800607746ae801f00e61bf40dd876d11863d0408540c5956e17da05bc10f249a0cca035c06b18e5) (ReplayFast.packedGroup 6 0x22e00d82fb000217a43cd85f680e301b400d833507e6433c2c3801500b63fec124865900e20df4045831f05f6310c12a8089079233ac1dc86528117092432c8335219e161c00d8bf905f602267f9830a80e30b8400d406d8bd2006c7e1807100da0abc01ec019034209e41b187170542180c01e407997f22d3c15b821080db17a403685f700f2040412483ab055101e62f4806d0bee006c8d583ab03fa2242036c5e900e201e4036407f975a0e42036c0710036494c646806d17f20c2c5d683ab072101b6036936a80f3006c7e1870b026e2fe415782111b6e032c192407180363f0c00c92c10b0e34dc10b90cf00f201d4393855b019a0aba036d1ab153d01ae0a8846880d31d8c00d406580760a3a031c2e106fe016e330866704ba08942f584a4809b0194627818d1a8101261b68af880630abc000401780d60052009d04b08de173a001c379084228ea000c003002600041d48019002e01340b782830b5a40a400a803105aa29ac523807300b500c68c588d50f621a74387806300620a9c01b802315660fac8ad86470c8a0122018c70f2316236c3f288d5201e235c43c869d017a0fbc0ce8155068a267420c8069051601cc1c28ab307d607743238645006101a621a939503de1a842a484e5211d018e34e86d080b722c452a404d85c2087c1be8003002600041d48019002e0a0c13c804d00af1c3c0e0404d84f216b48c588dd104e235480788d710f2236442480150bd20eac1c0804d05c60a2c16a81b5054e3edc57a86fb1e960d146b48db1096a12c4204853f0776067c0d181f30f7a17dc42785cf098e14249c987be809b462c46a87b10d3a00541c0823522d2456c1f586470c8a01245358a47222a2952024d18b11ba209c46b88791e960d146d883bb08320b1c018c1f32316236442488030d3a02f4245848d04fa17ec30c88508007006413c80030bd24aac00083a900260d7c12c88d710f2195400b801500620b541348f4b0a820882018c00107520a0c0098017002a0064170821f00060df41c085e92556195413c835f04b2235c43c88d50f62012405e88d91092200c34e83ab0aba08d48b4915b07d6191c322915904fa122c24680e5039e1024263884d1056165c0188a3713de28ba018c21f0ec6042c21e80a51d52095c27684ef006101265238a3f1e96150451e403780e60a9a001c00326b6067c000836d02de0ea414183ab048e004c00c87630bd209e42f985e10bea48a40068285041605249c192ef07ce2bfc1af8655185a0fbc5154003802e4bac0008013075243a41b68017002a0eac12382e1043e17a40018285040e0e4c69e811d02d600dc035400380020ea4141801904f21a742f4817902ee004c874836d02de005c00a83ab048e087c132805705be197c13b825f12c63f1c1ee835f08aa236c3f2804900064bcc1908063020e17dc30587c080072f8456d800302624dac0cb806d07ad000e001806a8093050c1ad919b098500de195824a80471084153401d878a0032009c21f009a0eac00985e1043e1d8c1b08013085e091c23b82d30ba217042d1801d00020ea400c830b0abe05bc14182790caa462c82488d5051629ac3d881ca803b000418f80130bb2005c7c5821f0ec60d8422082d304b617442e085a308f60ea400c828304f2462c46a900f0f62008c1858fab0482007401583b51a05008e00083a90506004c2d18279231623543d8900f043e1d8c16985c108f60b8403e919b06fa0e0400ec30b07a609a414583190039004e00083a9043e1d8c1d5824705a607f42f48013004600dc03c81e1018900de00c83ab03fa004c393825b043e1d8c16982e10002008c0af832f065617a412382c100ae0afc8a2830b005a494c1ca824b0c0a495417940238bd20004011800506162fe2011c5e906163192009c2e100020ea41d5821f0ec60b4c2f481fd04b60e341238023023e17cc0098395070e0b0c8a2830b007e056c195832f006e18149a7403780fe092c4a84013802e00041d483ab043e1d8c1b082d30be6096c123802326b600642f48441071a082c97780130e4607fc185803e802717a43b182d304b60c2c7d5803f025e022a002c36d0ec6494c0244001843e3d9c1c082e106fe006400b8015002605e4000805b05060a7c2568399000a168c2c1858d00d22a040d88a77062a1bec1a28037236901a62d187570b6a16dc7ef82b9011a1aac5308269121e242c0348a5c80b709ac067804d87560d9a002c015053e001454081b114ee0c5437d8345180e00de388917c800b001416a820d0df60d1402640058d1e19b40d3400185c2087c1bf80131ece00640029029006e17cc2ec8001003e4caa01bc01920520eac15882830d3a004c10f83671ece001400b801505c20dfc0b7805b089a0e8c17e922523e610f4101825304ae429c12f8b3708aa236c3f280710bc212f401b81311f160c143278197033a050c66881eb07ee0ee402280bd1d7623f42604037897a04cc42a8ae9106e0ebc59284c703e600dc42787bd0286049c0a640719fbe17dc37493ad01b601c4133405b803240a41d582b105061a74009821f06ce0b841bf8179002e005402d8125054e291c515870f07d5016e00c902907560ac4141869d0026087c1b38017002a0b841bf816f0b4616ec8c5865511b61f9402d8131033a02f415383eb1455016e00c90290756)))) (q (q (ReplayFast.packedGroup 6 0x3d40fa85fb0066055c0a586710e9a3652019c457082a037c9a987cd10a6131c01982a480b3331c0c78d8c808b00b40048069005203bc8c68fa119a600d433884f9107a1f6c435851d0bea01140c78cc7199a26fc392801b075600041c59368808b20f43ed886b09f203fc62c8d8d082a26fc2ce8725003607d41d58001061d00d6620818f19b5003e014806924a6002407481a508a6036c2c991e7238600b400785e919a60a440cf85f5008a014406e81f1006a363466d8d93082a03fc060405199fa3a9c75184f908ae01aa01ac1f1006901166848ed1136e192c27c806a806b037401980351a46347c22b82cd0c5100d606e8087006600d4116815d0146105427c81bc806b0b7417d836905d60bdc29684190822105479886071e21003e014800900d2494c07481a508a6021c01691e72386334c06d859305223a341658d7503e2040c2f685931d1a0374689853f1df63814051800f265e08cc7748ef30c120922016c0290be601140148069001200d401685e9055e3ccc0288fbd061609e491c847119c648b4065821108720c5c16389b9024101460148069001200d461880451e56037c2f48f3308ae4d4c3e688530f9200a40348009006a30c479580df0066036c9ad8051097e11ec2008163024215148e191e7237e3c1c6c881451daa0a542c981e70f790146204840f1e4604d478a40458bea00a2016c029008a00b42fa8f2a808b00a40048069005a17a41d58f33006a30c404380df08ae12ec9a98f150f9a214c2638059081211ec18b8f22806b036c9ad826d24a6056c028402d8be600a2004c029005a00242f98dda801300b4034802900ee00242fa8dd901b2037c636925317f500260448045005200b401a800900ca05848c680f700e22fec6ec806110a60eac769830c80cb01940448029005a00d40048ce100da41f42a788670fa601c40ad81671a6a37145dc81f102460bac4e08dbd049e3732038c02d005203d40d28dbd01d207c40f28dc51b5e0c7419183c080db00b46708065008a002401485f507563764036815b02ce34d46e280fd0e52377c1568dbd03e24cba036c02d005201142fa8dd907560c3406d935b034a09b40748bfb18da115c13c8221010a0a048cf4065805a019403c8077011201c42a08029005a00d4911924700da34d407d89b4811300b40a8814b19c2488c69a4079805a00a406881a502c2019203bc02d005210542fa8dd880e300b4038806d00cb0194670406d805a01a401481612446470c07a81f5078207c40364071805200b401a800900d21eec408806519c2488c8e192ed07820bac1a5806d966a3712032c4f906190116014802d006a002403487250be617d4157830d1bb6376420a80651b7a03943588ddf0e821cd43a68dc502ae07c483e84f924ae338201ac035006633848c68bfa801301140048c6c80cb00b401485f51bb217cc6ed830d0e4a03d40a1815b02c234d467084f90971012e295804a805b00a406d935b005a056c2a2873f01ea09b42f4801900ca006c8d582e102fe0a0c05f8fbd065616b443293b3061631ac6dd82711b59019600c85e900524d6c06d802d0e7e151403480638e160b640bf88410a56129c2d6404b80320eac18485ac805b00a42f6804b005a00a406d935b00c603a400c817f00a6078a031c04b00bf00fc00c817f10820c2c2d6832500360aec2d78fc3071d012e00d803d009600048d5805f032a00a415783c505060acc693405f80520abc1e2828305663172025c2fb00760f2c630403d80360b848d5802d0052036c07491e7018e025c1be82fb00021c740298338805b00b40fb801a805b00a41e091e701d206940b4858f0666470c00c806905b232f460d804b1f6606b48d582990dd20b740168119188604a4292402d9dbe0272014c0690052184401e82750e4e185401684b10032017c185823b0b0e085c7de842f14a228f488c8a4c80bf00f413a80190e4e12c4014802d0c22185409d92c10992293c1638435064a122c141805b8752006a01ec0290bca00b42f78011027600f400d82e102be184408d91ab00b602a4000855b191632341d582fb085a0b141b8837c80b7006c2a88fbd09d6000418582fb24920df411583e2807b057c385851b065e4d3a014c05b007a043401e805b24461c9c29a805f092610740148afe807b016c911801b007a018c03286ed24a601b40b285ef0bca11c45fc8585061501b639b873a80c73f0c8e5403d80b6488c39382750202092415490cf0b0e00f402d92230e4e09d40808bf9219e09242c386890615016e00d807100da0cd47de805b17f2040412490cf0cb202242f7853509260aa4624807880b701b402d8551000201da02dc06d00e2433c258808b00c6016c124836b0cd60eac38d82790a661a3c372831f0ea6188411f86b28117017c24980290a4d01c60368213000201c439380778a360b8429182fb00b60df2038c06d04260004929810107560194385884105b61c9c28c85e517f20c2c23880e719c60e44067807118920dd2038c607092d019617d806480db494c036801b00e201dc0808183011614bc147808d169e2be411b82110bd22fe2046cc49051203ac0e3408b8202006c17d80010bd217dc157874b0c76027a03bc07100da006c045852f24920264194831f002a0df432e86610526087c7b2803b003201dc09781cd1329) (ReplayFast.packedGroup 6 0x26137878711b2212414d869b0172298421882f505d2235c43081af223224ac486841503d2150c31840078006168c13c85bb055e09bc002878711ae21e443088590bb2174c2f085dd0012026c16b900d0e12001c30b81868013000c2dd826904f2000c2d185dd0bc2174c2ec85bb055e09bc3c388d710b2218443c869b0442001e2a087fb005e117c384880b1c663ca43688413068e038c29640038bd200442fa80090006004400382af048a3f7c1d1905909de075c000817a800f006c008800921a22b0c9ad922907ce00e400283df000606e40bc813f0942001c15785f300624eb417d803b007e0ddc13d814f145a020461680d504e63b8c06b847303e20d7c28484e7053a32243df400780120014914801126b621041fd91f907ce2b0c86883df000606e40cf85f300c6001c1b68ba7001612141ce8a3e801700240b78b37185a28b41b784fb0569001e0648b3700163c1a001c01b001205dc0038011000647e41d58005004a3f7c37485f5002e024c0eb81bb00bd00960ed80cd06f228ec210804d03320052001c84123e60064002801503b6000a008c0110043007c13c40118022006a00bc599004100462f48009000a004404090e8802300642f48025006600440148035004a004498c8025002248a400d8179004e1aa400b4027804e024c1d54035804a00cc00880270e4e09d401a922900220eac049801b015e00dc4c281bf06ae2c849b78c73007a08dc0ba403780224bac00b403584ea00943b0836d07560c9c1a681150762024c38e8e4704360ce42c082971589009e0128033037200943b08011004e080c6f482a904ee081c3ee8b21006a0c9c1a6836d0e1637945bf4035807a31cc11b801b006205d2013c025002206e400287270bd20abc9149347004e31cc024803d003600c41af865504f200dc0ba8a950eae1a6c01a8529046e08c411e88d9170a06243248b9f08fa330a024c01b006232aa013c02900210096012805b00124cac00c919b000a1c9c0128075021e1d840138d9b1bd223c467b833b042a0daa013c0092656006439383b1001202ec195919b06da38f40a3835f00a20a0a012c0050012193c995872704ea48a400d80af004e081c0124027803200141af8009233601d403e864f02b21fb47ef8113035a0c0c6c08014804b00641af89ae800b009400283aa804b009c1d682ef004a01d487882190445009e1d682ef012a16f42f4922903b10096177834f03fa00142de85e9249e3dbc96485f6800b16f400480050e16009c98c85590886017405685bd0ec2466c38e8e4705b20d449318999004a13b419c80a10bde17fc47f829503bd00162f48049004e1564221805d015a006c8cd81790b7a48a47b685ff0dd2024c1578061018603ac7298327000a00ec4368cd6809317bc013c05d0b7a09d439382171eda024c378895b0092009c90682090471009e02e82750b7a085c9148027015e006a013c05d04ea16f410b8ad5004e01ec024805d04ea3db42de809312b61ba437884430e4e034c26484d1245202b40e2810526fa0c0c72e915100a60cda031c23b07360a8a024c05d04ea3db42de809312b61ba437886e50f3e1c9c2648e51042e37a42219229055e0e24056801b25d602bc031816d0102050415e8065035a47d41938049007609ec1b14065a6fa02d2031c4d10472239c0c040619c220cc202ec01b0b7a01842a8848324520172030c5bd0012110c2fa85ed012648a47b68f6f060e1ba44ad8e870166100a02fc01b0e3a395c0598327003901762f88169249e17fa026c01b0196108400a83970105012e3e78338807f340c0888a2c807b4e6c582818b031a2f4201acc0f09b500ce0268d0c80530db400d400b9afe3c0c77e8eff02960f0c28782fe801300b4004800f032201a401485f30bd200642fa83ab0e4a00cc92980e90a8a470c69b817f034a114c1c1853d061633646c58d8f0016360a019c02d075600a42fa85e90be600240078191032601a401a803f18a6315420a80330a1226f438d931b24ae30d2019c019006500d601680190bd2003c01a801502fe09e47de85af08420a2a01ac029001e01a42fa80190bd2018a016c00f00d200b438582af006a17a400c82d9007a05fc420804a807b003c01680350bd2017a01ac019005203a40d281690a8a01a4929802d0012003c0c88033108214d42f485f500fe0c2c9ab831107b240a2019c029001e17b40bf402d855e00240078191032600a40168545007900b600d80db275a000417d803b189a492464d9223039a30ec0538014801f00a4004802d001e488c0ad80f526b6036c1368033006a006c02e91ab05060aac018805880bb0acc1d2405981060a1a01ac0351829014657c803b195d00ce2f48f09005217d40079223005a002468b8f03107a1f5c3e5801b102e30ac17080ef19ee0dfa007c00f00a23a546bf80690782494c6158291005a00a48e191e70bd2345c7608bcd00ba07c43e9853100650146004800f00d20f049298c2b005a00a407a81611a2e17a45e6883d0fae1f2c40b80338bea3c0a007c02d001201a401480db001e0e04019925301d2470c2c981a508a600d411b8175008b2be400d40358bd217d40284033806600a2007c029001e00ce2f68291005a0024014803f0bea01140338059082a037c22b93530f921f3442987d5098e20f41d5803502c2)) (q (ReplayFast.packedGroup 5 0x1d5c1538ff911ae04240e7822106860b44481401f803206c456485a711aa403c00f801903621d8c92881fb100a1f7a00ec01b0032004c0d880170506003c01081d105162354807801d054e16ac00fc2a7086a08842708eac803b0084145876324a207ec1108805155d005e00d800f000200343b1801504f210840e882b311b2235446e8803201e209c60c82e10e3a005c32386450a3e1fac26e9159031a0614153856d000a0a2a00bc015001a09e421082b303a2237441383bb068230640a988d910fa212440182e3036a06ac121841701c6005c14581d526f6158c110401783a22364424880305660b8c34980050006007c01185a304d2456405e871709e5003e0078013802a108413c400f80320a840d8400d80760e0400d801900e60034002800300aa15fc1bc8027042a3fca006c381001e006c000827900e609a400b8025043e0064145800d004e00a400e8689015609842ee85e900361d8c8f88d1b002605f4303822712c61c74025401d83f600743ef4029800209441d94027a75e006a006c00f0036000413c807304d20e0400b80250bd2009c0068251174e0eca013c72701e6169c00d821f07021d8c11090610846372c01581fb076e0ed434484631d3a340c09c827f0409009600d800104f217642f9874f0e96000c14585a7182609444c34017803601cc2f48381002e492490a8005000615fc1bc85dd0e65005e1c0800f0036000413c807304d201142f4821f00321d8c1708ba71ece0df415e816f004a1d140498353267a0a2c00b81a90fbe1ccc0fd40258036087c1c0800f00020b841be8045174e0af48cd871d0081003e1c0801b075617a401d8279004201cc14581d111aa403c00785c1054e088410f9395003b05bc8f8400f84f2074446a900f00420a2c11084e1003a0a9c2d584350ada05bc007401d8442154413c820d00420a2c00d8715174e007442b819b03f5005e1b28239011d004629d82a70502291a005c9d90a7628f2004ca5501e20882003c009000e0abc16a40078012088400185bb000e0c6c00185a304f216ec157826f000a00243c388d710c2236442484df0ede011c1a38349054e21e43848861201a10342a0869b121a246409580b90f7620bc316400984f2000c2dd82af04de17642f085dd0b4600143b0801900e61e1c46b88d510c221e43d8800902e203c47a6866b000228b45178a1709be150422f900d0e12205409883e90c4205bc457818f049a0f1c31b898d15b230e2004c2af0392001e13c80030b760abc13785a30f0e23543d8800700e60f4a003c0030b4609e42dd82af04de00143c388d91116001c1678a6101f20a6c00485a5035d) (q (ReplayFast.packedGroup 4 0x41458003054e00640d8870f002e0a1c58488d91006002442f8282801300041458003054e0884000801903621c3c584801b11aa403c0074003801a000c0b7802d00020a2c00d80190362005c14385c10ba209a4004865d044a0a0c61e88d9041a010c00581fa8013000400c81b10e1e0a2c2d787870002006c3b1800d05a607ec145800302de00b42e0826909c600640d885af11aa403c1858ff08007000c00a8001003206c400d8017050e0bec3828bba800700041458003000209a4006801903621c3c2d780170f0e013c46b88d50b1a218480786a1086607ec17883e900dd000e3858001003206c4387828b0b5e006c3b1800d0f0e2354807839f05a60c2c2b44001801a006c018800d055e09e40418001000604b4140800104f2000c096826f0f0e23543d88a6114d61f44004400380e6000a005c49905e1000e00682af0006168c002801d045a000400d8279001a09bc0038787087a235419f87b105064784005401d80b2005e00d800d0061004e00682ae80030034157801b002609e400080590cea008453586f703a6299a009c279001a0abc02b801b001a0abc000805904f216bc301828114a9003e4029394801b003413c801b0196417c02c400d80360054006800f0002005c1418013003a09a400f828b0126001410680190362) (ReplayFast.packedGroup 1 0x400c81b1000a0a9c2db80130006006c00b8287001a00440048006800b00140014009887a0cfc14140038002000c00982d48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34022 : (runProg 6 (evenMask 217) (s34022,get4 s34022 0) p34022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h31 h32 h64 h78 h79 h91 h96 h106 h112 h114 h115 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s34022 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R (R Z4785 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1816 u115 115),(R Z6784 u31 31),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u114 Z2599 114),Z7434,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3756,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,(R (R Z4902 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1984,Z6944,Z1984,Z1984⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7643 u31 31),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4008 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨Z2157,(R Z7119 u31 31),Z2157,Z2157⟩,⟨(R u57 Z2956 57),(R Z7783 u31 31),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4312,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1500,Z5795,Z1500,Z1500⟩,⟨Z2339,(R Z7263 u31 31),Z2339,Z2339⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4821 u14 14) u78 78) u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R Z6839 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,(R Z7458 u31 31),Z2666,Z2666⟩⟩,⟨⟨Z228,Z3828,Z228,Z228⟩,⟨Z1178,(R Z5133 u115 115),Z1178,Z1178⟩,⟨Z2022,Z6986,Z2022,Z2022⟩,⟨(R u117 Z2834 117),Z7674,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4033 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1374 91),(R Z5527 u115 115),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2223,Z7164,Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7823,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4522,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1548 u96 96),Z6145,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7301,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R Z4851 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u117 Z1909 117),Z6898,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),(R Z7503 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z311,Z3868,Z311,Z311⟩,⟨Z1221,Z5170,Z1221,Z1221⟩,⟨Z2053,Z7018,Z2053,Z2053⟩,⟨(R u128 Z2896 128),(R Z7702 u31 31),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4122,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1405 32),(R Z5670 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2245,(R Z7193 u31 31),Z2245,Z2245⟩,(R u128 Z3089 128)⟩,⟨⟨Z895,(R Z4698 u115 115),Z895,Z895⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6481,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u112 Z2432 112),(R Z7344 u31 31),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,(R (R Z4873 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1951,Z6922,Z1951,Z1951⟩,⟨(R u117 Z2745 117),(R Z7579 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3980 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5256,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2089 57),Z7065,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2929 57),(R Z7738 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4198,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1469 u31 31),Z5729,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2299,(R Z7239 u31 31),Z2299,Z2299⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z970,(R (R Z4764 u14 14) u78 78),Z970,Z970⟩,⟨(R u114 Z1741 114),Z6740,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z7402 u31 31),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3559,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z4790 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),Z6812,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2605 114),Z7440,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3787,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1163,Z5064,Z1163,Z1163⟩,⟨Z2000,Z6961,Z2000,Z2000⟩,⟨(R u117 Z2789 117),Z7647,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,(R Z5335 u115 115),Z1329,Z1329⟩,⟨Z2189,Z7125,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7791 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4401 u115 115),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1505,Z5814,Z1505,Z1505⟩,⟨Z2346,Z7275,Z2346,Z2346⟩,(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z4825 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z6850 u31 31),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2674,Z7468,Z2674,Z2674⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,Z5139,Z1182,Z1182⟩,⟨Z2026,(R Z6992 u31 31),Z2026,Z2026⟩,⟨(R u117 Z2847 117),(R Z7688 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4037 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1379 91),Z5551,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,Z7177,Z2228,Z2228⟩,⟨Z3072,Z7833,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z823 1),(R Z4554 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u91 Z1590 91),(R Z6260 u31 31),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u15 Z2414 15),Z7305,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1107,(R (R Z4857 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u117 Z1917 117),Z6905,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z7510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3876,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1231,Z5188,Z1231,Z1231⟩,⟨(R u112 Z2058 112),Z7028,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u128 Z2903 128),Z7708,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4143,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1413 32),(R Z5700 u115 115),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2264 u48 48),Z7198,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3094⟩,⟨⟨(R u114 Z905 114),Z4722,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u65 Z1692 65),Z6553,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z7356,Z2439,Z2439⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R (R Z4879 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1963,Z6927,Z1963,Z1963⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7593,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3984 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5265,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z7077,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7745,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4210,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1474,Z5748,Z1474,Z1474⟩,⟨Z2319,Z7246,Z2319,Z2319⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z980 4),(R (R Z4768 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z6749,Z1765,Z1765⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7417,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R (R Z4796 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),Z6823,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7445,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1167,Z5072,Z1167,Z1167⟩,⟨Z2008,Z6972,Z2008,Z2008⟩,⟨(R u53 Z2809 53),(R Z7655 u31 31),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4016 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R Z5378 u106 106),Z1337,Z1337⟩,⟨Z2207,Z7133,Z2207,Z2207⟩,⟨(R u57 Z3001 57),Z7805,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4418,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1513 32),Z5833,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2354,Z7284,Z2354,Z2354⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1084,(R (R Z4841 u14 14) u78 78),Z1084,Z1084⟩,⟨(R u53 Z1874 53),Z6875,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2692 u50 50),Z7477,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R Z276 u78 78),Z3841,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1190 32),Z5147,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,(R Z7003 u31 31),Z2030,Z2030⟩,⟨Z2878,Z7693,Z2878,Z2878⟩⟩,⟨⟨Z493,(R (R Z4041 u14 14) u78 78),Z493,Z493⟩,⟨(R u91 Z1387 91),(R Z5579 u115 115),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,Z7182,Z2235,Z2235⟩,⟨(R Z3077 u64 64),Z7840,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4582 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6425,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2418,Z7332,Z2418,Z2418⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3694,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R (R (R Z4863 u14 14) u78 78) u106 106) u115 115),Z1114,Z1114⟩,⟨Z1928,Z6910,Z1928,Z1928⟩,⟨(R u53 Z2731 53),(R Z7536 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1235,Z5200,Z1235,Z1235⟩,⟨(R u112 Z2065 112),Z7038,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2917 57),Z7720,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4158,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1424 91),(R Z5715 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2274 112),Z7212,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3098⟩,⟨⟨(R Z938 u27 27),(R (R Z4752 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1703 65),Z6714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2481 112),(R Z7364 u31 31),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R (R Z4894 u14 14) u78 78) u115 115),Z1135,Z1135⟩,⟨Z1972,Z6935,Z1972,Z1972⟩,⟨(R u53 Z2757 53),Z7615,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3993 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z5281,Z1300,Z1300⟩,⟨(R Z2131 u106 106),Z7104,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z7755,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4242,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1481,(R Z5783 u106 106),Z1481,Z1481⟩,⟨Z2323,Z7252,Z2323,Z2323⟩,Z3183⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z6758,Z1788,Z1788⟩,⟨(R u112 Z2498 112),Z7421,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R (R Z4815 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),Z6831,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z7450,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3809,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,(R Z5110 u115 115),Z1174,Z1174⟩,⟨Z2014,Z6980,Z2014,Z2014⟩,⟨(R u53 Z2819 53),Z7661,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,(R (R (R Z4029 u14 14) u78 78) u115 115),Z436,Z436⟩,⟨(R u91 Z1368 91),Z5394,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2217,(R Z7143 u31 31),Z2217,Z2217⟩,⟨(R u57 Z3013 57),Z7812,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4502,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨Z1533,Z5869,Z1533,Z1533⟩,⟨(R u112 Z2376 112),Z7296,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3263⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z4847 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z6886,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u114 Z2706 114),Z7483,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u15 Z290 15),Z3860,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1200 32),Z5164,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2042,(R Z7007 u31 31),Z2042,Z2042⟩,⟨(R Z2885 u64 64),(R Z7698 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4045 u14 14) u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1391 91),(R Z5658 u115 115),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z7189,Z2239,Z2239⟩,(R u128 Z3085 128)⟩,⟨⟨(R Z887 u50 50),Z4637,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u32 Z1623 32),(R Z6457 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2422 u48 48),Z7338,(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1120,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1120,Z1120⟩,⟨Z1942,Z6914,Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z7568,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5233,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2073 112),Z7049,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2922 57),(R Z7733 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4182,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1436,Z5721,Z1436,Z1436⟩,⟨(R u112 Z2287 112),(R Z7229 u31 31),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u91 Z945 91),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1734,(R Z6722 u31 31),Z1734,Z1734⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7385,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3743,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1153 u31 31),(R (R Z4898 u14 14) u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1976,Z6940,Z1976,Z1976⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7637,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4002 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,Z5288,Z1310,Z1310⟩,⟨Z2149,Z7112,Z2149,Z2149⟩,⟨(R u57 Z2949 57),Z7761,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z645,(R Z4274 u106 106),Z645,Z645⟩,⟨Z1496,(R Z5791 u115 115),Z1496,Z1496⟩,⟨Z2330,(R Z7259 u31 31),Z2330,Z2330⟩,(R u128 Z3198 128)⟩,⟨⟨(R u68 Z1002 68),(R (R Z4780 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,Z6764,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7428,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R (R Z4787 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1817 u115 115),Z6790,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u114 Z2600 114),(R Z7435 u31 31),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1160,(R (R Z4903 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1986,Z6949,Z1986,Z1986⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7644,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z5311,Z1325,Z1325⟩,⟨Z2159,Z7120,Z2159,Z2159⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z7784 u31 31),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4374,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1501 32),(R Z5810 u115 115),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2342,Z7268,Z2342,Z2342⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R (R Z4822 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),Z6843,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R Z7459 u31 31),Z2671,Z2671⟩⟩,⟨⟨(R Z249 u14 14),Z3829,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1179,Z5134,Z1179,Z1179⟩,⟨Z2023,Z6988,Z2023,Z2023⟩,⟨(R u117 Z2835 117),Z7675,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z464,(R (R Z4034 u14 14) u78 78),Z464,Z464⟩,⟨(R u91 Z1375 91),Z5533,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,Z7167,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7824,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4524,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6200 u31 31),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2401,Z7302,Z2401,Z2401⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨Z1100,(R (R (R Z4854 u14 14) u78 78) u115 115),Z1100,Z1100⟩,⟨(R u117 Z1911 117),Z6901,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2723 53),Z7506,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z317,Z3873,Z317,Z317⟩,⟨Z1224,Z5171,Z1224,Z1224⟩,⟨(R Z2054 u48 48),Z7019,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u128 Z2899 128),(R Z7703 u31 31),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,⟨(R u32 Z1406 32),(R Z5671 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2246,Z7195,Z2246,Z2246⟩,(R u128 Z3090 128)⟩,⟨⟨(R u114 Z897 114),(R Z4702 u115 115),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u1 Z1663 1),Z6509,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2433 112),Z7349,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3722,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1125,(R (R Z4874 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1954,(R Z6923 u31 31),Z1954,Z1954⟩,⟨(R u117 Z2749 117),Z7584,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3981 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5259,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),Z7071,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z7742,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4199,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1470 u31 31),Z5730,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2313,Z7243,Z2313,Z2313⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z973 4),(R (R Z4765 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u114 Z1744 114),Z6742,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u112 Z2491 112),Z7406,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4791 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u4 Z1827 4),Z6818,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2606 114),Z7441,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1164,Z5065,Z1164,Z1164⟩,⟨Z2001,Z6964,Z2001,Z2001⟩,⟨Z2806,Z7648,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4013 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,(R Z5363 u106 106),Z1330,Z1330⟩,⟨Z2194,(R Z7128 u31 31),Z2194,Z2194⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7797,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4403 u115 115),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1507,(R Z5828 u115 115),Z1507,Z1507⟩,⟨Z2347,Z7279,Z2347,Z2347⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3627,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z4838 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z6853 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,Z7471,Z2683,Z2683⟩⟩,⟨⟨Z264,Z3835,Z264,Z264⟩,⟨(R u32 Z1184 32),Z5140,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2027,Z6995,Z2027,Z2027⟩,⟨(R u117 Z2848 117),Z7689,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4038 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1384 91),(R Z5554 u115 115),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z7178,Z2230,Z2230⟩,⟨(R Z3073 u64 64),Z7834,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4570 u106 106) u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u91 Z1592 91),Z6301,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2415,Z7317,Z2415,Z2415⟩,(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R (R Z4858 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1919,Z6906,Z1919,Z1919⟩,⟨(R u53 Z2727 53),Z7512,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z330,Z3877,Z330,Z330⟩,⟨(R Z1232 u96 96),Z5190,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2059,Z7031,Z2059,Z2059⟩,⟨(R u128 Z2905 128),Z7712,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4146,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),Z5705,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2266,Z7199,Z2266,Z2266⟩,(R u128 Z3095 128)⟩,⟨⟨(R u114 Z908 114),Z4723,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1694 65),(R Z6577 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z7357,Z2441,Z2441⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R (R Z4880 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1966,Z6928,Z1966,Z1966⟩,⟨Z2753,Z7594,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3985 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5268 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z7078,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7749,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4214 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,Z5750,Z1475,Z1475⟩,⟨Z2320,(R Z7248 u31 31),Z2320,Z2320⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z982 4),(R (R Z4770 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1776,(R Z6755 u31 31),Z1776,Z1776⟩,⟨(R u112 Z2495 112),Z7418,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1036 53),(R (R Z4797 u14 14) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1834 4),Z6825,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7447,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,Z5103,Z1169,Z1169⟩,⟨Z2010,(R Z6973 u31 31),Z2010,Z2010⟩,⟨(R u53 Z2810 53),(R Z7656 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4017 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5379 u106 106),Z1338,Z1338⟩,⟨Z2210,Z7134,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z7806,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4474 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1515 32),Z5834,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2356,Z7287,Z2356,Z2356⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R (R (R Z4844 u14 14) u78 78) u115 115),Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z6878,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2703 114),Z7479,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3854,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1191 32),Z5157,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,(R Z7004 u31 31),Z2033,Z2033⟩,⟨(R Z2880 u64 64),Z7694,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4042 u14 14) u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1388 91),Z5582,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2236,Z7184,Z2236,Z2236⟩,⟨(R Z3078 u64 64),Z7843,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4586 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1617 32),Z6453,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u15 Z2419 15),Z7333,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1116,Z1116⟩,⟨Z1935,Z6911,Z1935,Z1935⟩,⟨(R u53 Z2732 53),(R Z7537 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5207,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2067 112),Z7042,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2918 57),Z7723,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4170 u115 115),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1429 91),(R Z5716 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2276,Z7220,Z2276,Z2276⟩,Z3102⟩,⟨⟨Z940,(R (R Z4754 u14 14) u78 78),Z940,Z940⟩,⟨(R Z1706 u113 113),Z6716,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u128 (R u112 Z2483 112) 128),(R Z7365 u31 31),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1150 u31 31),(R (R (R Z4895 u14 14) u78 78) u115 115),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1973,Z6936,Z1973,Z1973⟩,⟨(R u53 Z2761 53),Z7633,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3994 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z5282,Z1302,Z1302⟩,⟨Z2137,Z7107,Z2137,Z2137⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7756,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4246,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1485,(R Z5784 u106 106),Z1485,Z1485⟩,⟨Z2325,Z7253,Z2325,Z2325⟩,(R Z3184 u64 64)⟩,⟨⟨(R u4 Z989 4),(R (R Z4775 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z6759,Z1789,Z1789⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7423,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),Z6833,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,(R Z7455 u31 31),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1175,Z5113,Z1175,Z1175⟩,⟨Z2016,Z6982,Z2016,Z2016⟩,⟨(R u53 Z2820 53),Z7663,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,(R (R (R Z4030 u14 14) u78 78) u115 115),Z440,Z440⟩,⟨(R u91 Z1370 91),Z5415,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2219,Z7146,Z2219,Z2219⟩,⟨(R u121 Z3028 121),Z7818,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4506,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨Z1535,(R Z6065 u31 31),Z1535,Z1535⟩,⟨(R u112 Z2377 112),Z7297,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,(R (R Z4848 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u117 Z1903 117),Z6891,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2707 114),Z7486,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u15 Z296 15),Z3861,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1202 32),(R Z5167 u115 115),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2046,Z7009,Z2046,Z2046⟩,⟨(R u128 Z2890 128),(R Z7699 u31 31),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z523,(R (R Z4046 u14 14) u78 78),Z523,Z523⟩,⟨(R u91 Z1392 91),Z5661,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2240,Z7190,Z2240,Z2240⟩,Z3086⟩,⟨⟨(R Z888 u50 50),Z4639,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6459 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u112 Z2428 112),Z7339,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3713,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1121,(R (R Z4868 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1945,Z6917,Z1945,Z1945⟩,⟨(R u117 Z2740 117),Z7575,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3885,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5247,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,Z7050,Z2079,Z2079⟩,⟨(R u57 Z2926 57),(R Z7735 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4186,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1446 u96 96),Z5723,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2292 u106 106),Z7235,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u91 Z948 91),(R (R Z4759 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1735 u50 50),Z6725,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2487 112),Z7389,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3746,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1154 u31 31),(R (R Z4899 u14 14) u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1977,Z6941,Z1977,Z1977⟩,⟨(R u117 Z2782 117),Z7639,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R (R Z4004 u14 14) u78 78),Z387,Z387⟩,⟨Z1311,Z5289,Z1311,Z1311⟩,⟨Z2151,Z7114,Z2151,Z2151⟩,⟨(R u57 Z2950 57),Z7763,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4294 u115 115),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1497,Z5792,Z1497,Z1497⟩,⟨Z2332,(R Z7260 u31 31),Z2332,Z2332⟩,(R u128 Z3199 128)⟩,⟨⟨(R u68 Z1004 68),(R (R Z4781 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,Z6776,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7429,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3543,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R (R Z4788 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,Z6800,Z1818,Z1818⟩,⟨(R u114 Z2601 114),Z7438,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,Z5059,Z1161,Z1161⟩,⟨Z1995,(R Z6950 u31 31),Z1995,Z1995⟩,⟨(R u117 Z2787 117),Z7645,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1326,Z5328,Z1326,Z1326⟩,⟨Z2160,Z7123,Z2160,Z2160⟩,⟨(R u121 Z2976 121),(R Z7787 u31 31),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4379,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1502 32),Z5812,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2344,Z7269,Z2344,Z2344⟩,(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z4823 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),Z6844,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,Z7463,Z2672,Z2672⟩⟩,⟨⟨(R Z250 u14 14),Z3830,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1180,Z5135,Z1180,Z1180⟩,⟨Z2024,Z6989,Z2024,Z2024⟩,⟨(R u117 Z2836 117),Z7679,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z469,(R (R Z4035 u14 14) u78 78),Z469,Z469⟩,⟨(R u91 Z1376 91),Z5534,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,Z7173,Z2225,Z2225⟩,⟨Z3052,Z7825,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4551,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6224,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2412,Z7303,Z2412,Z2412⟩,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3672,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1102,(R (R Z4855 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u117 Z1913 117),Z6902,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z7508,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z323,Z3874,Z323,Z323⟩,⟨(R Z1229 u96 96),(R Z5183 u115 115),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u48 48),Z7023,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u128 Z2900 128),Z7706,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),(R Z5682 u115 115),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2256,Z7196,Z2256,Z2256⟩,(R u128 Z3091 128)⟩,⟨⟨(R u114 Z899 114),Z4714,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1680,Z6517,Z1680,Z1680⟩,⟨(R u112 Z2435 112),Z7350,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,(R (R Z4875 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1957,Z6925,Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z7585,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3982 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5260,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),(R Z7073 u31 31),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),Z7743,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4206,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1471 u31 31),Z5731,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2316,Z7244,Z2316,Z2316⟩,Z3158⟩,⟨⟨(R u4 Z976 4),(R (R Z4766 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u114 Z1750 114),Z6745,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7407,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4794 u14 14) u78 78) u115 115),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),Z6819,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7442,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3791,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z5070,Z1165,Z1165⟩,⟨Z2003,Z6965,Z2003,Z2003⟩,⟨(R u53 Z2807 53),Z7649,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4014 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,Z5372,Z1335,Z1335⟩,⟨Z2196,Z7129,Z2196,Z2196⟩,⟨Z2999,Z7800,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z714 15),Z4406,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1509,(R Z5829 u115 115),Z1509,Z1509⟩,⟨Z2348,Z7280,Z2348,Z2348⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z6860,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2689 u50 50),Z7474,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z270,Z3837,Z270,Z270⟩,⟨Z1186,Z5145,Z1186,Z1186⟩,⟨Z2028,Z6997,Z2028,Z2028⟩,⟨(R Z2857 u115 115),Z7691,(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4039 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1385 91),Z5557,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2232,(R Z7179 u31 31),Z2232,Z2232⟩,⟨(R Z3074 u64 64),Z7835,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4574 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,(R Z6316 u31 31),Z1594,Z1594⟩,⟨(R u15 Z2416 15),Z7328,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1110,Z1110⟩,⟨Z1924,Z6907,Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R Z7513 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3878,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1233 u96 96),Z5194,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2061 112),Z7034,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2908,Z7715,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),(R Z4150 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1422 91),Z5707,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2267 u48 48),Z7200,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u128 Z3096 128)⟩,⟨⟨Z911,Z4730,Z911,Z911⟩,⟨(R u65 Z1698 65),(R Z6592 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z7359,Z2444,Z2444⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1130,(R (R Z4881 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1968,Z6929,Z1968,Z1968⟩,⟨(R u53 Z2755 53),(R Z7602 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3986 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,(R Z5274 u106 106),Z1291,Z1291⟩,⟨(R u121 Z2126 121),Z7079,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z7751,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z595,(R Z4234 u115 115),Z595,Z595⟩,⟨Z1476,(R Z5760 u106 106),Z1476,Z1476⟩,⟨Z2321,Z7250,Z2321,Z2321⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z984 4),(R (R Z4772 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z6756,Z1782,Z1782⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7419,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R (R Z4798 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),Z6826,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7448,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1172,Z5104,Z1172,Z1172⟩,⟨Z2012,Z6976,Z2012,Z2012⟩,⟨(R u53 Z2817 53),(R Z7657 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4018 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5389,Z1339,Z1339⟩,⟨Z2212,(R Z7138 u31 31),Z2212,Z2212⟩,⟨(R u57 Z3010 57),Z7809,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4494 u115 115),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1518,Z5835,Z1518,Z1518⟩,⟨Z2365,Z7290,Z2365,Z2365⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z4845 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z6884,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u114 Z2704 114),Z7480,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3858,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1196 32),Z5161,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2034,(R Z7005 u31 31),Z2034,Z2034⟩,⟨(R Z2881 u64 64),Z7695,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4043 u14 14) u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1389 91),Z5584,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2237,Z7185,Z2237,Z2237⟩,(R u128 Z3083 128)⟩,⟨⟨(R Z859 u113 113),Z4592,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u32 Z1618 32),Z6455,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u15 Z2420 15),(R Z7334 u31 31),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3707,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1117,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1117,Z1117⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z7540,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),Z5227,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2070 112),(R Z7044 u31 31),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2920 57),Z7724,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4174,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1430 91),Z5717,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2278,Z7224,Z2278,Z2278⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z941 u27 27),(R (R Z4756 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z7366 u31 31),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),(R (R (R Z4896 u14 14) u78 78) u115 115),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1974,(R Z6937 u31 31),Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z7634 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3996 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,Z5284,Z1305,Z1305⟩,⟨Z2140,Z7108,Z2140,Z2140⟩,⟨Z2946,Z7759,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z615 15),Z4258,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1487,(R Z5786 u106 106),Z1487,Z1487⟩,⟨Z2326,Z7254,Z2326,Z2326⟩,(R u128 Z3196 128)⟩,⟨⟨(R u4 Z990 4),(R (R Z4776 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,Z6760,Z1790,Z1790⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7424,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R (R Z4817 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z6835,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R Z7456 u31 31),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1176,Z5127,Z1176,Z1176⟩,⟨Z2018,(R Z6983 u31 31),Z2018,Z2018⟩,⟨(R u53 Z2821 53),Z7664,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z450,(R (R (R Z4031 u14 14) u78 78) u115 115),Z450,Z450⟩,⟨(R u91 Z1372 91),Z5523,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2220,Z7155,Z2220,Z2220⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7819,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4514 u106 106),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1544,Z6077,Z1544,Z1544⟩,⟨Z2382,(R Z7298 u31 31),Z2382,Z2382⟩,(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1096,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1096,Z1096⟩,⟨(R u117 Z1905 117),(R Z6892 u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2717 u115 115),Z7501,(R Z2717 u115 115),(R Z2717 u115 115)⟩⟩,⟨⟨(R u15 Z301 15),Z3863,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1205,Z5168,Z1205,Z1205⟩,⟨(R Z2051 u48 48),Z7010,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u128 Z2893 128),(R Z7700 u31 31),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4047 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1393 91),(R Z5668 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2241,Z7191,Z2241,Z2241⟩,Z3087⟩,⟨⟨(R Z890 u50 50),Z4648,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6469,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u112 Z2429 112),Z7340,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3716,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1122,(R (R (R Z4871 u14 14) u78 78) u115 115),Z1122,Z1122⟩,⟨Z1948,Z6920,Z1948,Z1948⟩,⟨(R u117 Z2741 117),Z7576,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3886,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5250,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z7053,Z2083,Z2083⟩,⟨(R u57 Z2927 57),(R Z7736 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4188,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z5724,Z1447,Z1447⟩,⟨Z2295,Z7236,Z2295,Z2295⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u91 Z954 91),(R (R Z4760 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1736 u50 50),Z6728,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7392,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3749,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1155 u31 31),(R (R Z4900 u14 14) u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1978,Z6942,Z1978,Z1978⟩,⟨(R u117 Z2783 117),Z7640,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4005 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5308,Z1313,Z1313⟩,⟨Z2152,Z7115,Z2152,Z2152⟩,⟨(R u57 Z2952 57),(R Z7773 u31 31),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4298,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1498,Z5793,Z1498,Z1498⟩,⟨Z2334,(R Z7261 u31 31),Z2334,Z2334⟩,(R u128 Z3200 128)⟩,⟨⟨(R u68 Z1006 68),(R (R Z4782 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1814 u115 115),Z6781,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u114 Z2597 114),Z7431,(R u114 Z2597 114),(R u114 Z2597 114)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),Z6803,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2602 114),Z7439,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,Z5061,Z1162,Z1162⟩,⟨Z1998,Z6953,Z1998,Z1998⟩,⟨(R u117 Z2788 117),Z7646,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z5332,Z1328,Z1328⟩,⟨Z2161,Z7124,Z2161,Z2161⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7788 u31 31),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4382 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 Z1504 32),Z5813,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2345,Z7274,Z2345,Z2345⟩,(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R (R Z4824 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),Z6845,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z7464,Z2673,Z2673⟩⟩,⟨⟨Z251,Z3832,Z251,Z251⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨Z2025,Z6990,Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z7682,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4036 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),Z5540,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2226,Z7176,Z2226,Z2226⟩,⟨Z3061,Z7827,Z3061,Z3061⟩⟩,⟨⟨(R u1 Z814 1),Z4552,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6245,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2413,Z7304,Z2413,Z2413⟩,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3675,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,(R (R Z4856 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z6904,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z7509,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3875,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1230 u96 96),(R Z5185 u115 115),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2056 u48 48),Z7024,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u128 Z2902 128),Z7707,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4142,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1412 32),Z5686,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2258,Z7197,Z2258,Z2258⟩,Z3092⟩,⟨⟨(R u114 Z903 114),Z4721,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1689 65),Z6519,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,(R Z7353 u31 31),Z2438,Z2438⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R (R (R Z4878 u14 14) u78 78) u115 115),Z1127,Z1127⟩,⟨Z1961,Z6926,Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z7586,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3983 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5263 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z7074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),Z7744,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4209,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1473 u31 31),(R Z5745 u115 115),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2318,Z7245,Z2318,Z2318⟩,Z3175⟩,⟨⟨(R u4 Z978 4),(R (R Z4767 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),Z6748,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u112 Z2493 112),Z7412,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1030 53),(R (R Z4795 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1831 4),Z6821,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7444 u31 31),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3797,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1166,Z5071,Z1166,Z1166⟩,⟨Z2007,Z6971,Z2007,Z2007⟩,⟨(R u53 Z2808 53),Z7650,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4015 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5373 u106 106),Z1336,Z1336⟩,⟨Z2198,Z7132,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7803,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4410,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1511 32),(R Z5830 u115 115),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2353,Z7283,Z2353,Z2353⟩,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z4840 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1871,Z6871,Z1871,Z1871⟩,⟨(R Z2690 u50 50),Z7476,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z275 u78 78),Z3839,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1187 32),Z5146,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2029,Z6998,Z2029,Z2029⟩,⟨Z2859,Z7692,Z2859,Z2859⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4040 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1386 91),(R Z5561 u115 115),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2233,Z7181,Z2233,Z2233⟩,⟨(R Z3075 u64 64),Z7837,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4578 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),Z6377,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u15 Z2417 15),Z7329,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1113,Z1113⟩,⟨Z1926,(R Z6908 u31 31),Z1926,Z1926⟩,⟨(R u53 Z2729 53),Z7528,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3879,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1234 u96 96),Z5199,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2064 112),Z7037,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2914 57),Z7719,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4154,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1423 91),(R Z5713 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2268 u48 48),(R Z7206 u31 31),(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u128 Z3097 128)⟩,⟨⟨Z917,(R (R Z4751 u14 14) u78 78),Z917,Z917⟩,⟨(R u65 Z1700 65),Z6677,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u79 79),(R Z7362 u31 31),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1132,(R (R Z4882 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1971,Z6934,Z1971,Z1971⟩,⟨(R u53 Z2756 53),Z7606,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3988 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,(R Z5280 u115 115),Z1296,Z1296⟩,⟨(R u121 Z2128 121),Z7103,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),Z7754,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,Z4238,Z599,Z599⟩,⟨Z1479,(R Z5766 u106 106),Z1479,Z1479⟩,⟨Z2322,Z7251,Z2322,Z2322⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z986 4),(R (R Z4773 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,Z6757,Z1787,Z1787⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7420,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1039 53),(R (R Z4814 u14 14) u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1837 4),(R Z6830 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2619,Z7449,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1173,Z5107,Z1173,Z1173⟩,⟨Z2013,Z6979,Z2013,Z2013⟩,⟨(R u53 Z2818 53),(R Z7658 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4020 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z5392 u115 115),Z1340,Z1340⟩,⟨Z2215,(R Z7142 u31 31),Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z7810,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4498,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨Z1531,(R Z5866 u115 115),Z1531,Z1531⟩,⟨(R (R Z2370 u14 14) u48 48),Z7295,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z4846 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u53 Z1888 53),Z6885,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u114 Z2705 114),Z7481,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨(R u32 Z1197 32),Z5163,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2040,(R Z7006 u31 31),Z2040,Z2040⟩,⟨(R Z2883 u64 64),(R Z7697 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4044 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1390 91),Z5654,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2238,Z7186,Z2238,Z2238⟩,(R u128 Z3084 128)⟩,⟨⟨Z864,Z4620,Z864,Z864⟩,⟨(R u32 Z1620 32),Z6456,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u15 Z2421 15),Z7337,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3708,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1119,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1119,Z1119⟩,⟨Z1939,Z6913,Z1939,Z1939⟩,⟨(R u53 Z2736 53),Z7567,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1256 u27 27),(R Z5230 u115 115),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u112 Z2071 112),Z7048,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2921 57),Z7727,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4178,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1435,(R Z5720 u115 115),Z1435,Z1435⟩,⟨(R u112 Z2285 112),Z7228,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z942 u27 27),(R (R Z4757 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1717,Z6721,Z1717,Z1717⟩,⟨(R u112 Z2485 112),(R Z7367 u31 31),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1152,(R (R (R Z4897 u14 14) u78 78) u115 115),Z1152,Z1152⟩,⟨Z1975,Z6939,Z1975,Z1975⟩,⟨(R u53 Z2763 53),Z7635,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4001 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1308,(R Z5287 u115 115),Z1308,Z1308⟩,⟨Z2147,(R Z7109 u31 31),Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z7760,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,Z4266,Z644,Z644⟩,⟨Z1495,(R Z5788 u106 106),Z1495,Z1495⟩,⟨Z2328,(R Z7257 u31 31),Z2328,Z2328⟩,(R u128 Z3197 128)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4779 u14 14) u78 78) u115 115),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,Z6761,Z1796,Z1796⟩,⟨(R u112 Z2502 112),(R Z7425 u31 31),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R (R Z4818 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z6836,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R Z7457 u31 31),Z2639,Z2639⟩⟩,⟨⟨Z225,Z3827,Z225,Z225⟩,⟨Z1177,Z5130,Z1177,Z1177⟩,⟨Z2021,Z6985,Z2021,Z2021⟩,⟨(R u53 Z2822 53),Z7670,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4032 u14 14) u78 78) u115 115),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1373 91),Z5524,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2222,Z7160,Z2222,Z2222⟩,⟨(R u121 Z3037 121),Z7821,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,Z4520,Z758,Z758⟩,⟨(R (R Z1547 u78 78) u96 96),Z6089,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2388 112),Z7300,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R (R Z4850 u14 14) u78 78),Z1097,Z1097⟩,⟨(R u117 Z1907 117),Z6897,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z7502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z304,Z3866,Z304,Z304⟩,⟨Z1212,Z5169,Z1212,Z1212⟩,⟨(R Z2052 u48 48),Z7013,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u128 Z2894 128),(R Z7701 u31 31),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4048 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1394,(R Z5669 u106 106),Z1394,Z1394⟩,⟨Z2242,Z7192,Z2242,Z2242⟩,Z3088⟩,⟨⟨Z892,(R Z4694 u115 115),Z892,Z892⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6471,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u112 Z2430 112),Z7343,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3718,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,(R (R Z4872 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1949,Z6921,Z1949,Z1949⟩,⟨(R u117 Z2744 117),Z7578,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3977 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z5254,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R Z7059 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),(R Z7737 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4190,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1464,(R Z5727 u115 115),Z1464,Z1464⟩,⟨Z2297,Z7238,Z2297,Z2297⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z966 u115 115),(R (R (R Z4763 u14 14) u78 78) u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R Z1738 u50 50),Z6731,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u112 Z2489 112),Z7395,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3754,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,(R (R Z4901 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1982,Z6943,Z1982,Z1982⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7641,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4006 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z5309,Z1316,Z1316⟩,⟨Z2154,Z7118,Z2154,Z2154⟩,⟨(R u57 Z2953 57),(R Z7779 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4306,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1499,Z5794,Z1499,Z1499⟩,⟨Z2336,(R Z7262 u31 31),Z2336,Z2336⟩,Z3209⟩,⟨⟨(R u68 Z1008 68),(R (R Z4783 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1815 u115 115),Z6783,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u114 Z2598 114),Z7432,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34022 ok34022)
