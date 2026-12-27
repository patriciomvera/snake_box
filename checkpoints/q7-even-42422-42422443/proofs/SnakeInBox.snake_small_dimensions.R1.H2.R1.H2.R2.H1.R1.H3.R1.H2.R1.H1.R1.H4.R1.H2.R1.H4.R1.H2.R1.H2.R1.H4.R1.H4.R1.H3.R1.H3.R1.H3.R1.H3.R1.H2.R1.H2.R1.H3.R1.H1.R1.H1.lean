import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39978 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 8191102048734865047574) (lf 155653)) (node (lf 88859811120682653817520134) (lf 13690830855) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1117004865827717196) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 5903624713299868942348) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3350935) (lf 990900780007997466) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 94563637510188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 131956831289446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 990900779068473356) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013756563) (lf 3285391) (lf 7969822192339821985828) (lf 12013756563)) (node (lf 101717107957911) (lf 1008918473160097838) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 1130512368188047382) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 7305703364793423233038) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 156132798840844) (lf 9060384814) (lf 8191327247407931654200) (lf 156132798840844)) (node (lf 12819325111) (lf 136351522422836) (lf 12819325111) (lf 12819325111)) (node (lf 9150593986187843141784) (lf 1022418282294476848) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130775) (lf 990883187419037716) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597575) (lf 3522845) (lf 8191237156723686408214) (lf 1597575)) (node (lf 3825606697) (lf 688133) (lf 3825606697) (lf 3825606697)) (node (lf 5302214723) (lf 125358150811726) (lf 5302214723) (lf 5302214723)) (node (lf 9003074085041039229124) (lf 6789077436038792790028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000834017446539126980612) (lf 3408207) (lf 6494001599448057430048) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 7527109346167288709164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131405532684431) (lf 1022439170599796748) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958059) (lf 7010429358823966933006) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 8560081975002093977638) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 15033172014) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 972862188551864346) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 8191237152325639897102) (lf 974947) (lf 974947))) (node (node (lf 4228079631) (lf 1008905279020367877) (lf 7674737355146901635140) (lf 4228079631)) (node (lf 13624713411) (lf 12214550582) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034767) (lf 1130517868027969592) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905775456473) (lf 7674701299961603538964) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 122887) (lf 3506477) (lf 7969714100451206758426) (lf 122887)) (node (lf 3959808043) (lf 1026943867054456837) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 16107044948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9076870068535266394310) (lf 6493974566855176880140) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 3227993) (lf 8191183119025716002848) (lf 1187857)) (node (lf 12550856883) (lf 1116987273641623596) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298487312) (lf 1130522263255973902) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8389500973) (lf 8191029986742780477454) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 819749699107340332) (lf 8560118009296671146032) (lf 3825410069)) (node (lf 12416622745) (lf 8855274923874838855732) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 1022424878290599968) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 7010438369321756573716) (lf 2056403) (lf 2056403))) (node (node (lf 15100813457) (lf 12214919222) (lf 1044956073788506192) (lf 15100813457)) (node (lf 125907840344261) (lf 113262180548666) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1022431477776384068) (lf 1843297) (lf 1843297)) (node (lf 1007675) (lf 8191327227616722354196) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1187975) (lf 3522869) (lf 8191147086930162090010) (lf 1187975)) (node (lf 11068532859376786292748) (lf 16107044869) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960629901) (lf 15301640282) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404873) (lf 7674638245168773726220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 3391845) (lf 8560181050895361425440) (lf 11879456909)) (node (lf 12148170901) (lf 837768490630152238) (lf 12148170901) (lf 12148170901)) (node (lf 132505178579089) (lf 124809334915092) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927727) (lf 6789122473134578204686) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 1035922481221517356) (lf 990910677089189936) (lf 1269787)) (node (lf 12550824091) (lf 12080283700) (lf 12550824091) (lf 12550824091)) (node (lf 66526963769429) (lf 1044959919126413348) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852433461) (lf 6493974571253223391252) (lf 7852433461) (lf 7852433461))) (node (node (lf 88253503491431971867082756) (lf 1116994970222804999) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 123157785346106) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025179297) (lf 138003475005528) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162371) (lf 6493974572352735019030) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 8191147084731138834454) (lf 548875)) (node (lf 1035920284480454790) (lf 1080977167783411717) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 9150611993433217990732) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 6789068428839538032652) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3260741) (lf 8191291202118238208026) (lf 11476770955)) (node (lf 34637904994319) (lf 6715425585324827770924) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 136355548954736) (lf 114912858300559) (lf 114912858300559)) (node (lf 811083) (lf 8560226075896518934540) (lf 811083) (lf 811083))) (node (node (lf 3556941843) (lf 3391859) (lf 7969849213937586257956) (lf 3556941843)) (node (lf 105015642841255) (lf 123151745450030) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 1130525562327777302) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 8560081961807954444302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214813711) (lf 136348502523950) (lf 8191237178713918963774) (lf 2214813711)) (node (lf 1564833) (lf 8264979114614571089974) (lf 1564833) (lf 1564833)) (node (lf 12765696389844702937114) (lf 1130511270421233712) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577650871) (lf 7231916391796985692180) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8191291199919214952470) (lf 1335443)) (node (lf 11879653543) (lf 117653784674309) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 138552290541646) (lf 13893214411) (lf 13893214411)) (node (lf 9003074083391570215076) (lf 5903651734897633214476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 774698310208405636) (lf 3260753) (lf 8191102054232423186464) (lf 774698310208405636)) (node (lf 16174686381) (lf 102266124582956) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 1130485979371716622) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056363) (lf 8191020979543525720078) (lf 2056363) (lf 2056363))) (node (node (lf 118209782145171) (lf 3539325) (lf 7231979452087373643814) (lf 118209782145171)) (node (lf 66524279119897) (lf 16107044910) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215151126) (lf 1022439171539320858) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811059) (lf 8560181040999756775438) (lf 811059) (lf 811059))) (node (node (lf 6375530511) (lf 1135006070465789957) (lf 8191291225207982391364) (lf 6375530511)) (node (lf 8338874188302428700867) (lf 9298194941127789690934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338127) (lf 120958628094008) (lf 6510338127) (lf 6510338127)) (node (lf 136905641238713) (lf 8560145015501272629268) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1171591) (lf 3457327) (lf 7010501423015074758682) (lf 1171591)) (node (lf 12550774955) (lf 1035953267547095140) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 1080981565830021206) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 7969714092754625363980) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 3359067) (lf 7674701306558673305632) (lf 5435957263)) (node (lf 12550824083) (lf 1080958476085837868) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 1044959917650018318) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177933) (lf 6493947546356924235790) (lf 16175177933) (lf 16175177933))) (node (node (lf 5973155865) (lf 918828887084204039) (lf 8191210149419573297200) (lf 5973155865)) (node (lf 16711622825) (lf 918833286070501428) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 138003474546720) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 8559964871516177481748) (lf 1728691) (lf 1728691))) (node (node (lf 2885984291) (lf 102260219002885) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 12482936890) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338129) (lf 1130531062973005892) (lf 6510338129) (lf 6510338129)) (node (lf 1711436586065756268) (lf 8560289130689348747284) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1187973) (lf 3178809) (lf 990893083426488346) (lf 1187973)) (node (lf 97318390292621) (lf 16643981317) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 16643981402) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 7010591487311040937996) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14027202705) (lf 3539301) (lf 8560226086891635212320) (lf 14027202705)) (node (lf 101716973625493) (lf 1080962874132037678) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 1130531059751780372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 7969714093854136991758) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107389979) (lf 1116987273641295877) (lf 7674701319752812838968) (lf 6107389979)) (node (lf 1532077) (lf 1035926877187555380) (lf 1532077) (lf 1532077)) (node (lf 103972048137830297449857048) (lf 1022421580158320678) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549861) (lf 7969714097152671875092) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905692598437) (lf 12483354682) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 9298239979323086733370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890896033) (lf 1044959923018727518) (lf 123709890896033) (lf 123709890896033)) (node (lf 3416479) (lf 7305631311597431685142) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 990893083158052886) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 13825531982) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 136353133035596) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280612) (lf 7674512144379207122956) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624270987) (lf 3227975) (lf 999920073890840602) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 810742496966901804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606508239) (lf 1022401787203895308) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958125) (lf 1044956069225103372) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190675) (lf 3539315) (lf 990899681167441956) (lf 99516071190675)) (node (lf 135802505322663) (lf 117653784674350) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 1022407285701640218) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8892402629997261095088) (lf 7305766415188206534670) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4228128791) (lf 1089582) (lf 990906279982137406) (lf 4228128791)) (node (lf 1515697) (lf 112162400469046) (lf 1515697) (lf 1515697)) (node (lf 138553499295948) (lf 124809335144496) (lf 138553499295948) (lf 138553499295948)) (node (lf 8121147481) (lf 8560081965106489327636) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 106501) (lf 3309861) (lf 999920073622405142) (lf 106501)) (node (lf 12416524453) (lf 123151745499141) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 737364) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798886) (lf 6789095450437302304780) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891648401540) (lf 3473749) (lf 7674638256163890004000) (lf 918828891648401540)) (node (lf 1080961228892078224) (lf 9150503889449974857772) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712209) (lf 1130491476929937422) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 6124994650483552600078) (lf 7584194661) (lf 7584194661))) (node (node (lf 963870386017198214) (lf 3309953) (lf 990896382766727206) (lf 963870386017198214)) (node (lf 11511308765289616048152) (lf 819754093865517108) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441748167) (lf 1022407286104293408) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 990910674807488526) (lf 2056437) (lf 2056437))) (node (node (lf 10551960982613844508694) (lf 12080701492) (lf 990906280519008326) (lf 10551960982613844508694)) (node (lf 55530505150531) (lf 138550679928886) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376054863) (lf 1044959920468590648) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933496) (lf 990900779605344276) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 598023) (lf 3244337) (lf 7010510430214329516058) (lf 598023)) (node (lf 837764100167843978) (lf 15301640197) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301381) (lf 126458199326806) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642343) (lf 7010501415318493364236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3490139) (lf 8560145022098342395936) (lf 3288604689)) (node (lf 31339638464533) (lf 8855464070661142249516) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 1022407285298987028) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906676909) (lf 7674539167076483022862) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877015) (lf 94563637493765) (lf 990899681972748336) (lf 14563877015)) (node (lf 11585104751532957909034) (lf 927840484922605620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8191327264458147414166) (lf 1022413883442593828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 6789095454835348815892) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476983971) (lf 1026922976333217797) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1026922976333479994) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332287299617) (lf 1022439174492110918) (lf 53332287299617) (lf 53332287299617)) (node (lf 8389599345) (lf 6789095455934860443670) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1253521) (lf 3309881) (lf 7674701303260138422298) (lf 1253521)) (node (lf 97318390243469) (lf 16912449541) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 131956428636256) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835899561) (lf 7305766414088694906892) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812127763) (lf 3457383) (lf 1044956070567280672) (lf 1812127763)) (node (lf 34638441930803) (lf 918836583665713198) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609772716176) (lf 1130491477466808342) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856716849) (lf 6125057700878335901710) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12483518602) (lf 11543814188) (lf 8560145035292481929272) (lf 12483518602)) (node (lf 2072749) (lf 8855446060660679245876) (lf 2072749) (lf 2072749)) (node (lf 136903762043081) (lf 1130512369261789222) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 6493992585651732906004) (lf 2023543) (lf 2023543))) (node (node (lf 8412526037914533249156) (lf 1008918473160097797) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8265069198701746569292) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764448) (lf 6124958620587021942796) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 8191075027137100775446) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 990896381692985366) (lf 1597573)) (node (lf 7046766631) (lf 125351037140997) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 13825114190) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132901) (lf 8559955859918876213260) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5167489035) (lf 3440973) (lf 6493992592248802672672) (lf 5167489035)) (node (lf 62125695672361) (lf 7527091331768779194412) (lf 62125695672361) (lf 62125695672361)) (node (lf 113813078204559) (lf 1022424876948422668) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941675) (lf 5903624714399380570126) (lf 1941675) (lf 1941675))) (node (node (lf 98966046916740) (lf 3187075) (lf 8560289139485441769508) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 136347495645230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 1130504671874973722) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 8191210130727875624974) (lf 974965) (lf 974965))) (node (node (lf 6375858209) (lf 918833285130780677) (lf 8191327250706466537534) (lf 6375858209)) (node (lf 104465954111648) (lf 1008906378532257846) (lf 104465954111648) (lf 104465954111648)) (node (lf 16913244364) (lf 1044959919931719728) (lf 16913244364) (lf 16913244364)) (node (lf 8121032761) (lf 8191183112428646236180) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1155205) (lf 3375405) (lf 6789122479731647971354) (lf 1155205)) (node (lf 15637881001) (lf 737285) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 15301640276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407277777063) (lf 990876589812301836) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 79174434898054) (lf 3408215) (lf 7010591498306157215776) (lf 79174434898054)) (node (lf 3959873587) (lf 94564040474668) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1130504671069667342) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 94566925844524) (lf 999920074696146982) (lf 2214797335)) (node (lf 12416639129) (lf 837768492375031860) (lf 12416639129) (lf 12416639129)) (node (lf 122610110881943) (lf 1022418281220735008) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 5682272796012252938260) (lf 2056439) (lf 2056439))) (node (node (lf 270361) (lf 1035927978913873974) (lf 8560289158177139441734) (lf 270361)) (node (lf 97926090784102505085681668) (lf 8412634134196832010298) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15034212566) (lf 1130522266477199422) (lf 15034212566) (lf 15034212566)) (node (lf 1121530463204868280) (lf 990906277163565076) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 598041) (lf 3391797) (lf 7231916395095520575514) (lf 598041)) (node (lf 59926403915789) (lf 15435874309) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 138552827412566) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205353373736) (lf 7010510422517748121612) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10805715087) (lf 3408225) (lf 8191237162221244547104) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 131952938975276) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085556937) (lf 1022421578950361108) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 8559982882616152113166) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416458905) (lf 1008900880973791237) (lf 8191246178216592326704) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1008905279020630068) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 1022424878559035428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 990876590349172756) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528894275619) (lf 1080966172666970117) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393167559) (lf 12482986042) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025212121) (lf 124809335406672) (lf 123710025212121) (lf 123710025212121)) (node (lf 211114555015280) (lf 990876590483390486) (lf 211114555015280) (lf 211114555015280)))) (node (node (node (lf 1646745) (lf 3440955) (lf 8560145018799807512602) (lf 1646745)) (node (lf 11611185293) (lf 810742494416715820) (lf 11611185293) (lf 11611185293)) (node (lf 43435743043599) (lf 9298240002412830916708) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063144) (lf 8191210129628363997196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3391851) (lf 6789194542823244169252) (lf 14161191059)) (node (lf 31339772698647) (lf 1026922976333217838) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933443) (lf 1022418280549646358) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 990883187016384526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214813709) (lf 100064618266670) (lf 990900782021263416) (lf 2214813709)) (node (lf 34638576148527) (lf 125356405981236) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454570696) (lf 138003474595878) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798679) (lf 8191093040436098662420) (lf 7986798679) (lf 7986798679))) (node (node (lf 56628003266595) (lf 1117004865827602437) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028807) (lf 13690896460) (lf 7047028807) (lf 7047028807)) (node (lf 1859683) (lf 990869992742436876) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 8191093041535610290198) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 7010555464011580047382) (lf 548869)) (node (lf 127005875314855) (lf 13691314252) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094345) (lf 13690945612) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 6051198665889813790732) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3547567) (lf 8191246166121964421146) (lf 1812045835)) (node (lf 26941189349391) (lf 94564040163372) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 136354877866086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893027) (lf 8191246158425383026700) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 3457393) (lf 990893084097576996) (lf 14161240211)) (node (lf 105015777091735) (lf 1117004865827602478) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 1022435872735952918) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 7674638246268285353998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 156132396138508) (lf 117656804573230) (lf 999920075904106552) (lf 156132396138508)) (node (lf 12819316918) (lf 138550545711156) (lf 12819316918) (lf 12819316918)) (node (lf 1117015867454455960) (lf 1130504673351368752) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130743) (lf 8191102047635353419796) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204363) (lf 3408159) (lf 990900779739562006) (lf 1204363)) (node (lf 7046832169) (lf 1089620) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 126457662455886) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229092) (lf 7010438364923710062604) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112709673787531) (lf 3457359) (lf 6789149504627947126816) (lf 112709673787531)) (node (lf 11879686313) (lf 837764094731173932) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 1044959917515800588) (lf 131406606491791) (lf 131406606491791)) (node (lf 1859787) (lf 7305577264003856629774) (lf 1859787) (lf 1859787))) (node (node (lf 100615582834835) (lf 3441021) (lf 7674674288259443916838) (lf 100615582834835)) (node (lf 31339772813353) (lf 15301640238) (lf 31339772813353) (lf 31339772813353)) (node (lf 65427317907479) (lf 1130522264061280282) (lf 65427317907479) (lf 65427317907479)) (node (lf 974931) (lf 8560172033800502018062) (lf 974931) (lf 974931))) (node (node (lf 6375563279) (lf 1026919677798285317) (lf 990900782826569796) (lf 6375563279)) (node (lf 14161584323) (lf 9298167919530025418806) (lf 14161584323) (lf 14161584323)) (node (lf 6510338139) (lf 1022435875017654328) (lf 6510338139) (lf 6510338139)) (node (lf 136905775456441) (lf 7969849205141493235732) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 188423) (lf 3522861) (lf 990879889286758426) (lf 188423)) (node (lf 3959775267) (lf 1135030259721961477) (lf 3959775267) (lf 3959775267)) (node (lf 12249124497688531337228) (lf 16643981396) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9076870068535266394278) (lf 6789122472035066576908) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140973581) (lf 3277145) (lf 8560118000500578123808) (lf 1140973581)) (node (lf 12282388643) (lf 11543412780) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298454544) (lf 138003474399246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315497005) (lf 8559964868217642598414) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 837764092583575557) (lf 7674701315354766327856) (lf 5972893717)) (node (lf 16711622837) (lf 102266661453876) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 1022431475360464928) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 7969669061156398088212) (lf 2056371) (lf 2056371))) (node (node (lf 123156108083344) (lf 918836583665713157) (lf 8560289163674697580624) (lf 123156108083344)) (node (lf 918844288368394372) (lf 1008908577555513402) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018385) (lf 138003474841668) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072827) (lf 8560262109091584475156) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253511) (lf 3408183) (lf 8560081968405024210970) (lf 1253511)) (node (lf 11068532857727317475340) (lf 16107217008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 15435874394) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404841) (lf 990888684440387596) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940557) (lf 3424613) (lf 7969930276531855818784) (lf 14026940557)) (node (lf 12416622757) (lf 98962086723630) (lf 12416622757) (lf 12416622757)) (node (lf 132506252353737) (lf 138003474448404) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449731119) (lf 7010483402019495477262) (lf 7449731119) (lf 7449731119))) (node (node (lf 483355) (lf 1035922479140667399) (lf 999920075367235632) (lf 483355)) (node (lf 12550758555) (lf 117659824472116) (lf 12550758555) (lf 12550758555)) (node (lf 66526426865689) (lf 1022413883576811558) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980582645) (lf 6789122476433113088020) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274378863047984037892) (lf 1135009369000722437) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 8855464078357723643962) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 1044959922616074328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195139) (lf 6789122477532624715798) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 8560081966206000955414) (lf 286739)) (node (lf 8486322021408760414342) (lf 1135020364117164037) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 125358016593996) (lf 14564270279) (lf 14564270279)) (node (lf 59930430971973) (lf 7010429357724455305228) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 13624254603) (lf 3342661) (lf 8560226083593100328986) (lf 13624254603)) (node (lf 34637770711055) (lf 7527082324569524437036) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 138554572243056) (lf 122609573945543) (lf 122609573945543)) (node (lf 811051) (lf 990910674673270796) (lf 811051) (lf 811051))) (node (node (lf 3556974613) (lf 3424627) (lf 990896382632509476) (lf 3556974613)) (node (lf 105015642841239) (lf 125351037141038) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308436063486623812) (lf 1044959918186889238) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132506789224625) (lf 7010591488410552565774) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4228128795) (lf 138546786975749) (lf 990900782423916606) (lf 4228128795)) (node (lf 12819308721) (lf 102266795671606) (lf 12819308721) (lf 12819308721)) (node (lf 12765696388194831515674) (lf 1130512369932877872) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1117028512710705334) (lf 7674638249566820237332) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1597587) (lf 3195173) (lf 8560226081394077073430) (lf 1597587)) (node (lf 12416524455) (lf 14362001413) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1080981565829988436) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 6051225687487578062860) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3342673) (lf 7010555469509138186272) (lf 918813498284261508)) (node (lf 132503030833297) (lf 918828887621337132) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297806) (lf 1022401787338113038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1663147) (lf 8559955861018387841038) (lf 1663147) (lf 1663147))) (node (node (lf 819738705199775878) (lf 3383707) (lf 7305766428382346068006) (lf 819738705199775878)) (node (lf 11511025036863824265240) (lf 16643981358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511405016791359471638) (lf 1130525562596212762) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 679987) (lf 990906276760911886) (lf 679987) (lf 679987))) (node (node (lf 6375858199) (lf 12080021509) (lf 999920076709412932) (lf 6375858199)) (node (lf 1613893) (lf 126456051843126) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 138003474743352) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905641107641) (lf 990899680093700116) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1237127) (lf 3506479) (lf 990882088310046746) (lf 1237127)) (node (lf 11611234443) (lf 1080989262411497479) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 14362034262) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454243941) (lf 990879888347234316) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 3391835) (lf 7969849211738563002400) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 1116987273641672748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178595533) (lf 675621314609987604) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177901) (lf 6789095451536813932558) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268893333) (lf 918828891043889196) (lf 8560145030894435418160) (lf 10268893333)) (node (lf 16711622809) (lf 8265060178308352278580) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 1130525562998865952) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 5903651739295679725588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11208532131) (lf 102260621656069) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 963872580879171642) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332689952801) (lf 1022431477910601798) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980549853) (lf 5903651740395191353366) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1253509) (lf 3211577) (lf 8191183115727181119514) (lf 1253509)) (node (lf 11611234469) (lf 16644087928) (lf 11611234469) (lf 11611234469)) (node (lf 8707854107422429315212) (lf 16912449626) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 990893082486964236) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 990910676015448096) (lf 7674638256168252850316)) (node (lf 12148056213) (lf 1135006070465789998) (lf 12148056213) (lf 12148056213)) (node (lf 8855378520966094717072) (lf 1022401787874983958) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 990879888481452046) (lf 1974385) (lf 1974385))) (node (node (lf 102264984453258) (lf 1116987274514333740) (lf 7969849224932702535736) (lf 102264984453258)) (node (lf 2072763) (lf 1080962874132348980) (lf 2072763) (lf 2072763)) (node (lf 123709622509769) (lf 1130507971215212582) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549813) (lf 990879888884105236) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229502117) (lf 927853682484691020) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 131953878499386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709622460577) (lf 1130531064717836382) (lf 123709622460577) (lf 123709622460577)) (node (lf 3449251) (lf 7674566193072293806102) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 8191183113528157863958) (lf 1138821)) (node (lf 2751782949) (lf 117653516222469) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 138552156323916) (lf 15638012101) (lf 15638012101)) (node (lf 107598382910851810972958756) (lf 7969660049559096819724) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 11476885643) (lf 3260743) (lf 1044956070164627482) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 8486313016404165951532) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 1022405085738827788) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941731) (lf 8560289126291302236172) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 3252619) (lf 990906278237306916) (lf 810731505810817156)) (node (lf 135802505322647) (lf 14362001454) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308434414017740820) (lf 1022408385213284378) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919390896) (lf 7674701296663068655630) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6375612439) (lf 1105966) (lf 8191291221909447508030) (lf 6375612439)) (node (lf 1515681) (lf 927841584434233398) (lf 1515681) (lf 1515681)) (node (lf 15034196172) (lf 138003474677808) (lf 15034196172) (lf 15034196172)) (node (lf 8121147449) (lf 7010591491709087449108) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 172037) (lf 3162407) (lf 8560289131788860375062) (lf 172037)) (node (lf 15637749925) (lf 125351037190149) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 1080987063388209236) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 108202919607636519910162470) (lf 7010456379322219577356) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1171471) (lf 3490133) (lf 990888685782564896) (lf 1171471)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1022407284896333838) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389533805) (lf 6493929531958414721038) (lf 8389533805) (lf 8389533805))) (node (node (lf 963870385950048390) (lf 3342721) (lf 8191210143922015158310) (lf 963870385950048390)) (node (lf 12416639157) (lf 819754094268170292) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 1022408385615937568) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 8191327224318187470862) (lf 2007267) (lf 2007267))) (node (node (lf 10551960982613844508686) (lf 837769590141796357) (lf 990910678565584966) (lf 10551960982613844508686)) (node (lf 55530505183301) (lf 7600977394952135344186) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162959) (lf 1022431477373730878) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531563521802424) (lf 8191246162823429537812) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 598021) (lf 3260721) (lf 990883187821690906) (lf 598021)) (node (lf 1417261) (lf 15301910628) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 9298239994716249522262) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500754985) (lf 990882087370522636) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436088337) (lf 3539291) (lf 7305793446681575456800) (lf 5436088337)) (node (lf 11363716797751741530148) (lf 125355869110316) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132506252353743) (lf 1022408384810631188) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484301) (lf 7969687072256372719630) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780629) (lf 94563637493767) (lf 8191237171017337569328) (lf 10805780629)) (node (lf 11585104751532957909018) (lf 8855364995867386429492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002144061571222) (lf 1022418281489170468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 7010456383720266088468) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013854883) (lf 1026922978548154426) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1080966172667232314) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288929) (lf 1044959921408114758) (lf 6510288929) (lf 6510288929)) (node (lf 8389599329) (lf 7010456384819777716246) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1384593) (lf 3326265) (lf 7969849208440028119066) (lf 1384593)) (node (lf 11879686285) (lf 16912523388) (lf 11879686285) (lf 11879686285)) (node (lf 52232238784583) (lf 136354475212896) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905372803273) (lf 7674701295563557027852) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 3539303) (lf 8560289137286418513952) (lf 10134659219)) (node (lf 34638441930791) (lf 102260219002926) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 7010501416418004992014) (lf 7584194609) (lf 7584194609))) (node (node (lf 102264984453258) (lf 11543085063) (lf 7969876246530466807864) (lf 102264984453258)) (node (lf 16980025517) (lf 9298167918430513791028) (lf 16980025517) (lf 16980025517)) (node (lf 136903762043033) (lf 1130517866820010022) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 7010501419716539875348) (lf 8121147495) (lf 8121147495))) (node (node (lf 8412526040113556504708) (lf 1026932871938015239) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 8855365009061525962828) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714698912) (lf 6493893502061884063756) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3383707) (lf 8560009908611962896406) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 8191210135125922136086) (lf 1138823)) (node (lf 3288670245) (lf 131948912214021) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 134705812644037) (lf 5682272791614206427148) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3020038157) (lf 3457357) (lf 7010501426313609642016) (lf 3020038157)) (node (lf 11215841098488869093392) (lf 819749696221659180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609439694991) (lf 1022435872064864268) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958115) (lf 6051198666989325418510) (lf 1958115) (lf 1958115))) (node (node (lf 98966248267908) (lf 3219847) (lf 6789194543922755797030) (lf 98966248267908)) (node (lf 9076626847213796245654) (lf 737326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 1022421579353014298) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 8560145012202737745934) (lf 958563) (lf 958563))) (node (node (lf 1812127759) (lf 918833289090400308) (lf 8560262132181328658494) (lf 1812127759)) (node (lf 1597507) (lf 12214501430) (lf 1597507) (lf 1597507)) (node (lf 138553499295948) (lf 1022421581366280248) (lf 138553499295948) (lf 138553499295948)) (node (lf 8120901689) (lf 8560117993903508357140) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1220741) (lf 3391789) (lf 7010483408616565243930) (lf 1220741)) (node (lf 1400875) (lf 1089626) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 15435874388) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 135805324288199) (lf 8191048000041778364428) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 927820697673220230) (lf 3424599) (lf 7231952427191074488352) (lf 927820697673220230)) (node (lf 12282405043) (lf 1008900880974118956) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298487368) (lf 1130507969604599822) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7315693645) (lf 7674521152677973508110) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 810742494416699397) (lf 8560289140584953397286) (lf 3825410071)) (node (lf 16711622839) (lf 837768492777685044) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 1130504672277626912) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 270353) (lf 1135007170716205110) (lf 990910679236673616) (lf 270353)) (node (lf 97926681079912863791333380) (lf 8855355991966666555450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15034212558) (lf 138003474792510) (lf 15034212558) (lf 15034212558)) (node (lf 2056315) (lf 8191291198819703324692) (lf 2056315) (lf 2056315)))) (node (node (node (lf 598057) (lf 3424565) (lf 7674638252865355120666) (lf 598057)) (node (lf 11068262641749675245580) (lf 15436128358) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 1026943867054456922) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404901) (lf 990883186882166796) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456911) (lf 3490145) (lf 8560172043696106668064) (lf 11879456911)) (node (lf 11363716797751741415444) (lf 136350985551916) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 132505178579145) (lf 1022431474555158548) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211023) (lf 6051252710184853962766) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563942553) (lf 1026915279751708677) (lf 8560181059691454447664) (lf 14563942553)) (node (lf 12819325107) (lf 1026919677798547508) (lf 12819325107) (lf 12819325107)) (node (lf 1777753) (lf 1022431475628900388) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 8191048004439824875540) (lf 8389566517) (lf 8389566517))) (node (node (lf 29140078370853) (lf 1080966174076698682) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 8412724206189379584058) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025212113) (lf 138003474939984) (lf 123710025212113) (lf 123710025212113)) (node (lf 211114555015264) (lf 8191048005539336503318) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 1646761) (lf 3473723) (lf 7674728324857902694426) (lf 1646761)) (node (lf 15906218149) (lf 819749693805674540) (lf 15906218149) (lf 15906218149)) (node (lf 52232104501263) (lf 131956697071716) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855486620552901755048) (lf 8560145011103226118156) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403111059) (lf 3457387) (lf 7010555471708161441828) (lf 10403111059)) (node (lf 34638307581975) (lf 1116994970222805038) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 1130504671606538262) (lf 5704933395) (lf 5704933395)) (node (lf 7583965233) (lf 8191102044336818536462) (lf 7583965233) (lf 7583965233))) (node (node (lf 1812111373) (lf 102258474074117) (lf 990906279579484216) (lf 1812111373)) (node (lf 4228341815) (lf 126455917625396) (lf 4228341815) (lf 4228341815)) (node (lf 1008925627905540248) (lf 1022439172344627238) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798647) (lf 8560027921910960783380) (lf 7986798647) (lf 7986798647))) (node (node (lf 56628540203047) (lf 1135019264605519877) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 117661435084876) (lf 5436416069) (lf 5436416069)) (node (lf 827491) (lf 8190993956846249820172) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 7010510428015306260502) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 7674638250666331865110) (lf 155659)) (node (lf 127005875298467) (lf 113255335444485) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159881) (lf 8855446073854818779212) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 6124985642184786214924) (lf 1859779) (lf 1859779))) (node (node (lf 9597722763) (lf 3195205) (lf 7969930273233320935450) (lf 9597722763)) (node (lf 34637904994343) (lf 1116987273641312300) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 138553901154406) (lf 114912858300615) (lf 114912858300615)) (node (lf 893003) (lf 990906276626694156) (lf 893003) (lf 893003))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 8191183121224739258404) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 13690830894) (lf 101717107859607) (lf 101717107859607)) (node (lf 117661905731730) (lf 138003474464790) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507057856721) (lf 990888684574605326) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 156132798791692) (lf 125353251864622) (lf 1044956072177893432) (lf 156132798791692)) (node (lf 1564857) (lf 7527109351664846848054) (lf 1564857) (lf 1564857)) (node (lf 12765696389844703002698) (lf 1130507971886301232) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577781975) (lf 6789194534027151147028) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3490079) (lf 8191246163922941165590) (lf 1335435)) (node (lf 7046897705) (lf 688135) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 131955220676686) (lf 6107521091) (lf 6107521091)) (node (lf 8707908163813707907236) (lf 990874390789013516) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 112711552835723) (lf 3490127) (lf 7010510433512864399392) (lf 112711552835723)) (node (lf 132503030833321) (lf 8264979109117012951084) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 1130484879860072462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859755) (lf 7674512145478718750734) (lf 1859755) (lf 1859755))) (node (node (lf 118207768879251) (lf 3473789) (lf 990893084231794726) (lf 118207768879251)) (node (lf 31339772813337) (lf 15435874350) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 124809334964250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007699) (lf 990900779202691086) (lf 1007699) (lf 1007699))) (node (node (lf 6375858203) (lf 1080962874132037637) (lf 8191246189211708604484) (lf 6375858203)) (node (lf 13624729795) (lf 123157516910646) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001999) (lf 120958627897400) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905775325369) (lf 990896381558767636) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 319495) (lf 3408175) (lf 8191075029336124031002) (lf 319495)) (node (lf 3959775243) (lf 15033475168) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 16912449620) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076843046387410583718) (lf 7010483400919983849484) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731791) (lf 3293529) (lf 7231979448788838760480) (lf 2214731791)) (node (lf 12282388627) (lf 963864884297777196) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461164236816) (lf 1022439170734014478) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177957) (lf 5903651735997144842254) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825475609) (lf 837764097616855084) (lf 7969849220534656024624) (lf 3825475609)) (node (lf 136901614280873) (lf 7600977391653600460852) (lf 136901614280873) (lf 136901614280873)) (node (lf 118211661586583) (lf 1022435873407041568) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 990874391325884436) (lf 1859795) (lf 1859795))) (node (node (lf 1335331) (lf 918836587491065914) (lf 999920078051590232) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1080966172667183162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 1022439174357893188) (lf 6510338137) (lf 6510338137)) (node (lf 2056379) (lf 999920073488187412) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3424567) (lf 7010591495007622332442) (lf 1384583)) (node (lf 11068532859376786243596) (lf 16107044871) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8117504253868195217548) (lf 1135039055815114842) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915977) (lf 8191147079233580695564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879587985) (lf 3457381) (lf 990906277968871456) (lf 11879587985)) (node (lf 12416622741) (lf 1008905279020367918) (lf 12416622741) (lf 12416622741)) (node (lf 132506252353681) (lf 1022439171136667668) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 7231844330904412749838) (lf 16175194343) (lf 16175194343))) (node (node (lf 745499) (lf 1080958477495304236) (lf 1044956071641022512) (lf 745499)) (node (lf 9224227823600260169882) (lf 1008905279020679220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103971162662587912732344344) (lf 1130500274633703462) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712114405) (lf 7010483405318030360596) (lf 16712114405) (lf 16712114405))) (node (node (lf 88255274414891845003001860) (lf 12482723845) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 125356808634426) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961617) (lf 138003609256030) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227907) (lf 7010483406417541988374) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 7010591492808599076886) (lf 548883)) (node (lf 1035927981128999046) (lf 13825064965) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012103) (lf 126457528238156) (lf 15638012103) (lf 15638012103)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403045515) (lf 3162439) (lf 990910675612794906) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 7600869300864496861228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 138555109113976) (lf 131405666967751) (lf 131405666967751)) (node (lf 614443) (lf 8191327223218675843084) (lf 614443) (lf 614443))) (node (node (lf 5704458261) (lf 3473779) (lf 8191210142822503530532) (lf 5704458261)) (node (lf 100617327796375) (lf 138546787287086) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544182333624451366932) (lf 1022405086678351898) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085498367919587536) (lf 990893082621181966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6375612443) (lf 138547525812270) (lf 8191246185913173721150) (lf 6375612443)) (node (lf 12819308705) (lf 7600977392753112088630) (lf 12819308705) (lf 12819308705)) (node (lf 104576584825607806998102042) (lf 1022431476434206768) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2039929) (lf 990888684977258516) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3227941) (lf 990910675344359446) (lf 1597603)) (node (lf 15637749927) (lf 14362386518) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 14362001492) (lf 13758980235) (lf 13758980235)) (node (lf 57731273252903) (lf 6125012663782550487052) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7231916398394055458848) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 918828888023990316) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 1130488178395004942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023323630321834) (lf 5682272792713718054926) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963853893275631750) (lf 3244417) (lf 7674701309857208188966) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 16912449582) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038389123694614) (lf 1044959918455324698) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 8191291195521168441358) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375858191) (lf 12080685108) (lf 1044956072983199812) (lf 6375858191)) (node (lf 42336097181763) (lf 131953610063926) (lf 42336097181763) (lf 42336097181763)) (node (lf 6376087639) (lf 1022439173552586808) (lf 6376087639) (lf 6376087639)) (node (lf 136904835801273) (lf 8191237155624174780436) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1368199) (lf 3522863) (lf 8191093043734633545754) (lf 1368199)) (node (lf 12550758563) (lf 1117018059967332357) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 8191075021639542636556) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3440987) (lf 990896382364074016) (lf 3288473613)) (node (lf 1482805) (lf 11543461932) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1022401787740766228) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980484325) (lf 7010456380421731205134) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780631) (lf 927836086473162759) (lf 7305793455477668479024) (lf 10805780631)) (node (lf 9150418326558640242840) (lf 8486421107193269551156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116066455) (lf 1044959918857977888) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 6125012668180596998164) (lf 2007157) (lf 2007157))) (node (node (lf 11476967587) (lf 102263641817146) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 117660227125306) (lf 1630279) (lf 1630279)) (node (lf 6510338081) (lf 124809335324742) (lf 6510338081) (lf 6510338081)) (node (lf 16980484317) (lf 6125012669280108625942) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1384581) (lf 3227961) (lf 7231979445490303877146) (lf 1384581)) (node (lf 11611234445) (lf 16643981319) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898083468) (lf 125359358771296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388457) (lf 8191183108030599725068) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1204243) (lf 3408231) (lf 8191327234213792120864) (lf 1204243)) (node (lf 9002839869819446395028) (lf 12080021550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609906966672) (lf 1130488178931875862) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 8191075022739054264334) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403070090) (lf 1135001672419213317) (lf 990896383974686776) (lf 10403070090)) (node (lf 1482925) (lf 12080332852) (lf 1482925) (lf 1482925)) (node (lf 136904298930391) (lf 1022424878693253158) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443547829) (lf 8191075026037589147668) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641602578041397330052) (lf 112155823800325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093574) (lf 136351925076026) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1013431976714764496) (lf 5682236762817187397644) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3482023) (lf 7969714098252183502870) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 7674701301061115166742) (lf 1204357)) (node (lf 3288670247) (lf 6040485893) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1080977167783460942) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 990873291277369356) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624369291) (lf 3342663) (lf 8560289133987883630618) (lf 13624369291)) (node (lf 1450033) (lf 8855247897879028072492) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 1022407284762116108) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056429) (lf 5534689832924518449166) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 3424633) (lf 990910676283883556) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 123151745499182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308436063486509076) (lf 1022413882771505178) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1085498367650955440) (lf 7969849201842958352398) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4228128783) (lf 819754091852234757) (lf 8560226103384309628990) (lf 4228128783)) (node (lf 1450145) (lf 113261912113206) (lf 1450145) (lf 1450145)) (node (lf 16913268957) (lf 1022439173015715888) (lf 16913268957) (lf 16913268957)) (node (lf 66528440164409) (lf 7969822183543728963604) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 303109) (lf 3227943) (lf 6125039693076896153626) (lf 303109)) (node (lf 12416589993) (lf 131948912263173) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 15033172052) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 7674539165976971395084) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5301985295) (lf 3539285) (lf 8191147090228696973344) (lf 5301985295)) (node (lf 3691421747) (lf 927836086876094508) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1130494775464869902) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 6789077437138304417806) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 1105925) (lf 8560145025396877279270) (lf 1253401)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881991) (lf 1022413883174158368) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 999920073085534222) (lf 2007251) (lf 2007251))) (node (node (lf 10551960982613441822734) (lf 837769595174993974) (lf 8191327255104513048646) (lf 10551960982613441822734)) (node (lf 55531042054213) (lf 918836584605384762) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269340878) (lf 1130517868430622782) (lf 123160269340878) (lf 123160269340878)) (node (lf 9187586568371679461560) (lf 8560181044298291658772) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598033) (lf 3309873) (lf 8191102050933888303130) (lf 598033)) (node (lf 24741897609229) (lf 15301927012) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 131955757547606) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 8191093036038052151308) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219409) (lf 3318163) (lf 7674728328156437577760) (lf 5436219409)) (node (lf 11363716797751741530132) (lf 126455380754476) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085573265) (lf 1022413882368851988) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906480301) (lf 990876589946519566) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393365) (lf 94567060373548) (lf 8560172052492199690288) (lf 12416393365)) (node (lf 11585104751532957843482) (lf 113261777895476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076770979996205891734) (lf 1022421580024102948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 7674539170375017906196) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013887651) (lf 1035930177802911802) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 1116994970223067194) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 1130531063107223622) (lf 6510223393) (lf 6510223393)) (node (lf 8389533793) (lf 7674539171474529533974) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1646737) (lf 3359035) (lf 990896381961420826) (lf 1646737)) (node (lf 15906250925) (lf 16912449543) (lf 15906250925) (lf 15906250925)) (node (lf 44535523106831) (lf 138553498501216) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803241) (lf 7969849200743446724620) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3309929) (lf 6789149506826970382372) (lf 10403094675)) (node (lf 34638441930775) (lf 102260621656110) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 8191093037137563779086) (lf 7584161873) (lf 7584161873))) (node (node (lf 102264984453258) (lf 11543830572) (lf 990899682509619256) (lf 102264984453258)) (node (lf 138550948823212) (lf 123157382692916) (lf 138550948823212) (lf 138550948823212)) (node (lf 136904298930377) (lf 1022435873809694758) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147479) (lf 7231862348601457147924) (lf 8121147479) (lf 8121147479))) (node (node (lf 8412526040113757855876) (lf 1035940073541779532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 113263388508236) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976446263456) (lf 7010402336126691033100) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178761) (lf 6125057705276382412822) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 8560145016600784257046) (lf 1204359)) (node (lf 3825541157) (lf 136347495596037) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 13825163342) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644005) (lf 5903633720499123699724) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5167521805) (lf 3490125) (lf 990882088712699936) (lf 5167521805)) (node (lf 91882494582086001678942224) (lf 8264961094718503436332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131406606491847) (lf 120955675107340) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056431) (lf 6124985643284297842702) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 3375485) (lf 990888686185218086) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1026943867054456878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1130507970409906202) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 7305793436785970806798) (lf 958547) (lf 958547))) (node (node (lf 4228079639) (lf 98961684070405) (lf 999920076306759742) (lf 4228079639)) (node (lf 4765294659) (lf 9298122883533751631926) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1130512370469748792) (lf 1826911) (lf 1826911)) (node (lf 66527500640313) (lf 7231979442191768993812) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1351813) (lf 3440941) (lf 7231844337501482516506) (lf 1351813)) (node (lf 3154485291) (lf 737287) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 1117024657037197396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608413863) (lf 8559982881516640485388) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113259362508934) (lf 3473751) (lf 7969822190140798730272) (lf 113259362508934)) (node (lf 12550840499) (lf 1035922479140995116) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 1022425976594284558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693613) (lf 7969669057857863204878) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 810742494416699399) (lf 990893084902883376) (lf 5972893719)) (node (lf 136901614297257) (lf 8264979113515059462196) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311441649815) (lf 1022421579755667488) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635))) (node (node (lf 794657) (lf 12214255621) (lf 8191327260602071187536) (lf 794657)) (node (lf 97926681115941660810297348) (lf 112162668904506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123160269340878) (lf 1130525565012131902) (lf 123160269340878) (lf 123160269340878)) (node (lf 1024123) (lf 8560226080294565445652) (lf 1024123) (lf 1024123)))) (node (node (node (lf 79791760605869320014184452) (lf 3473717) (lf 7969786158045244817434) (lf 79791760605869320014184452)) (node (lf 11068532859376786292772) (lf 15436144742) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 1080987063388209242) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835916005) (lf 7010555458514021908492) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940559) (lf 3514795) (lf 7674737335355692335136) (lf 14026940559)) (node (lf 12416622771) (lf 138550008840236) (lf 12416622771) (lf 12416622771)) (node (lf 132506252353741) (lf 1022435872601735188) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 6125039686479826386958) (lf 7584210991) (lf 7584210991))) (node (node (lf 14564139161) (lf 1026915281966759980) (lf 990906279042613296) (lf 14564139161)) (node (lf 12819325099) (lf 1035926877187506228) (lf 12819325099) (lf 12819325099)) (node (lf 53332287348821) (lf 1022435873675477028) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 8559982885914686996500) (lf 7852564565) (lf 7852564565))) (node (node (lf 55528894308389) (lf 1116994970222804997) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 8855446063959214129210) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212065) (lf 1130525566220091472) (lf 123710025212065) (lf 123710025212065)) (node (lf 211114554949728) (lf 8559982887014198624278) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 7379454317793767374980) (lf 3506491) (lf 990899680496353306) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 837764092583591980) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 136354743648356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 7674728317161321299980) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3506539) (lf 990888686051000356) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 12482723886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 1022421579084578838) (lf 6107619411) (lf 6107619411)) (node (lf 111225344864161882050265136) (lf 7010555459613533536270) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214764557) (lf 102263507337262) (lf 8191291218610912624696) (lf 2214764557)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 1117015867454570648) (lf 1130525563401519142) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986667575) (lf 6789149498030877360148) (lf 7986667575) (lf 7986667575))) (node (node (lf 88858040197222780681601030) (lf 13690830853) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 1008918473160212556) (lf 5973286981) (lf 5973286981)) (node (lf 843875) (lf 8559928838321111941132) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 7674593214670058078230) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286731) (lf 3293453) (lf 990888685111476246) (lf 286731)) (node (lf 819747502366670982) (lf 963883579015348302) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490512069) (lf 123158993305676) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 6493920523659648335884) (lf 1859747) (lf 1859747))) (node (node (lf 10403029131) (lf 3227973) (lf 990906277566218266) (lf 10403029131)) (node (lf 26941189316623) (lf 11543101484) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945547) (lf 9298276037806919712880) (lf 122609573945547) (lf 122609573945547)) (node (lf 892971) (lf 8191291194421656813580) (lf 892971) (lf 892971))) (node (node (lf 1220629) (lf 3359091) (lf 7231979450987862016036) (lf 1220629)) (node (lf 135802102669463) (lf 13825065006) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369477) (lf 1022439171270885398) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856689) (lf 8191147080333092323342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214813719) (lf 126452897726510) (lf 990899682912272446) (lf 2214813719)) (node (lf 1564849) (lf 837769592289312822) (lf 1564849) (lf 1564849)) (node (lf 12765696389844703002650) (lf 1022424879364341808) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781943) (lf 7010555462912068419604) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 3522847) (lf 990906277297782806) (lf 1597579)) (node (lf 11342766245) (lf 1106004) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 136353267253326) (lf 6107521035) (lf 6107521035)) (node (lf 9003056068993060733092) (lf 8191029985643268849676) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552868493) (lf 3244369) (lf 990883188224344096) (lf 112711552868493)) (node (lf 11879686289) (lf 8855274919476792344620) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 1022399588314824718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056395) (lf 990873291411587086) (lf 2056395) (lf 2056395))) (node (node (lf 118209782161559) (lf 3506557) (lf 8560118003799113007142) (lf 118209782161559)) (node (lf 66524279136309) (lf 1135039055815114798) (lf 66524279136309) (lf 66524279136309)) (node (lf 103366625961301253300994070) (lf 138003474497562) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 811091) (lf 8191246159524894654478) (lf 811091) (lf 811091))) (node (node (lf 4228046863) (lf 1116991671687872517) (lf 990906280384790596) (lf 4228046863)) (node (lf 14161600707) (lf 125356540198966) (lf 14161600707) (lf 14161600707)) (node (lf 6510338135) (lf 124809335210040) (lf 6510338135) (lf 6510338135)) (node (lf 136905641238745) (lf 8191210134026410508308) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 581639) (lf 3440943) (lf 8560009910810986151962) (lf 581639)) (node (lf 11611234467) (lf 15033491552) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 1008923970718351446) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3342681) (lf 7305766425083811184672) (lf 3288473615)) (node (lf 12550824099) (lf 117659287601196) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 1130525561790906382) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980517101) (lf 6125012664882062114830) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972959257) (lf 918828887084204037) (lf 990896383437815856) (lf 5972959257)) (node (lf 136901614280857) (lf 918833285667848244) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804653068487) (lf 124809335013408) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 8191029990041315360788) (lf 1859763) (lf 1859763))) (node (node (lf 2617548835) (lf 927843783054671877) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1116994970223018042) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690018337) (lf 1044959921273897028) (lf 53332690018337) (lf 53332690018337)) (node (lf 2072701) (lf 1044956069761974292) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646727) (lf 3522871) (lf 7674674281662374150170) (lf 1646727)) (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (node (lf 8707800064226900869260) (lf 16107044954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915945) (lf 8560081960708442816524) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14027071633) (lf 3506533) (lf 8191291205416773091360) (lf 14027071633)) (node (lf 16443187381) (lf 1035926877187244078) (lf 16443187381) (lf 16443187381)) (node (lf 8855446076609906966728) (lf 1044959918052671508) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 7674566188674247294990) (lf 16175194319) (lf 16175194319))) (node (node (lf 6107389979) (lf 1080958476085460999) (lf 8560289146082511536176) (lf 6107389979)) (node (lf 1532085) (lf 1026919677798596660) (lf 1532085) (lf 1532085)) (node (lf 103972048137830297584074776) (lf 1022418281623388198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114357) (lf 7674566191972782178324) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274414894044227608580) (lf 12483338298) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 126456320278586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961569) (lf 127558584336488) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293443) (lf 7231844335302459260950) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548899) (lf 3162391) (lf 7674674279463350894614) (lf 548899)) (node (lf 1035927981061849222) (lf 13825515598) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 131955086458956) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 7305577262904345001996) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476787339) (lf 3211591) (lf 8191327230915257237530) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 810742496564248620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1022398488668962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 109412288176133264657432618) (lf 999920072951316492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5704687637) (lf 3506547) (lf 8560145024297365651492) (lf 5704687637)) (node (lf 105015642742935) (lf 688174) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486623764) (lf 1130491477735243802) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367919587504) (lf 8191183109130111352846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214780943) (lf 376837) (lf 7969930293024530235454) (lf 2214780943)) (node (lf 12819243169) (lf 918834385179476022) (lf 12819243169) (lf 12819243169)) (node (lf 139103322218701) (lf 1022435874480783408) (lf 139103322218701) (lf 139103322218701)) (node (lf 8121147497) (lf 8191147083631627206676) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8191327228716233981974) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 14362402902) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 138546787336276) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798918) (lf 6493947545257412608012) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891447050372) (lf 3424597) (lf 7305703374689027883040) (lf 918828891447050372)) (node (lf 16174686353) (lf 8486421102795223040044) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 1022405085873045518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 5903633721598635327502) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 3277185) (lf 7969849215037097885734) (lf 7896026202252887867526)) (node (lf 11511308765289750265880) (lf 7527091336166825705524) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610110882003) (lf 1130531060154433562) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 8560226076996030562318) (lf 2023669) (lf 2023669))) (node (node (lf 10551960966120767406094) (lf 12080021511) (lf 8560289157077627813956) (lf 10551960966120767406094)) (node (lf 55530236715075) (lf 136351656640566) (lf 55530236715075) (lf 55530236715075)) (node (lf 6376087631) (lf 1130525564609478712) (lf 6376087631) (lf 6376087631)) (node (lf 1121531563521933528) (lf 8560172037099036901396) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1630343) (lf 3211569) (lf 6494001596149522546714) (lf 1630343)) (node (lf 12550758539) (lf 1135032458745249797) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 125358687682646) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731273498697) (lf 8560009903114404757516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3473755) (lf 8191210140623480274976) (lf 5435957261)) (node (lf 31339638579237) (lf 123156845821996) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 1022405086275698708) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676941) (lf 7231817309306648477710) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 927836090298646572) (lf 7674728336952530599984) (lf 12416393367)) (node (lf 1531963) (lf 112162266251316) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 1022408385884373028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 6493947549655459119124) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013838499) (lf 1008908577555300357) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1008908577555562554) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510288977) (lf 138003474858054) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703836) (lf 6493947550754970746902) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1646725) (lf 3277113) (lf 7305766421785276301338) (lf 1646725)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 126458870415456) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 7231979437793722482700) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3424615) (lf 999920074293493792) (lf 1543675923)) (node (lf 1499191) (lf 12214255662) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906933904) (lf 1022405086409916438) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584210993) (lf 8560009904213916385294) (lf 7584210993) (lf 7584210993))) (node (node (lf 12483518610) (lf 11543085061) (lf 8191210153817619808312) (lf 12483518610)) (node (lf 2072757) (lf 8412724202890844700724) (lf 2072757) (lf 2072757)) (node (lf 123709622509721) (lf 1022425978204897318) (lf 123709622509721) (lf 123709622509721)) (node (lf 1135043461982748852) (lf 8560009907512451268628) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8412490009117514285188) (lf 112156226453509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 138550948364346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8302034753247350751392) (lf 5903597691702104670220) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3514795) (lf 990879889018322966) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 7969849206241004863510) (lf 1335429)) (node (lf 3825541159) (lf 123151745449989) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 1117005965339295822) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132933) (lf 8191020978444014092300) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1155085) (lf 3375437) (lf 6125057710773940551712) (lf 1155085)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439695047) (lf 1130500272888872972) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941707) (lf 5682263785514463297550) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 3449251) (lf 1044956070835716132) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 131948912263214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1022418280818081818) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 990896381156114446) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6375612431) (lf 837768490630152197) (lf 990910678028714046) (lf 6375612431)) (node (lf 12416589985) (lf 100061598613558) (lf 12416589985) (lf 12416589985)) (node (lf 138553499295948) (lf 1130525564072607792) (lf 138553499295948) (lf 138553499295948)) (node (lf 8121032793) (lf 990893083023835156) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 565253) (lf 3260711) (lf 6493974574551758274586) (lf 565253)) (node (lf 15637815465) (lf 136347495645189) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 1117018059967332436) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777095) (lf 7969687071156861091852) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723237347941498886) (lf 3359063) (lf 8560081971703559094304) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 113261241024556) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 1130500273023090702) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194605) (lf 7010438366023221690382) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 94561087356933) (lf 990906278371524646) (lf 1677910037)) (node (lf 12416639145) (lf 7527109350565335220276) (lf 12416639145) (lf 12416639145)) (node (lf 135804653084887) (lf 1130500274231050272) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 8560289127390813863950) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 1026920779524898870) (lf 999920076843630662) (lf 1318945)) (node (lf 55531042086981) (lf 8265060181606887161914) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269340878) (lf 1022435875420307518) (lf 123160269340878) (lf 123160269340878)) (node (lf 1121531562716496056) (lf 7969930269934786052116) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 335897) (lf 3375413) (lf 7010555466210603302938) (lf 335897)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 136353804124246) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454227497) (lf 6494001588452941152268) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731956877) (lf 3375457) (lf 990899680899006496) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 9298239971626505338924) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132505178595473) (lf 1022418280415428628) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999))) (node (node (lf 14563877013) (lf 94564040146949) (lf 990900781484392496) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 963869282075836468) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076798002144061472918) (lf 1130507971080994852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 7969687075554907602964) (lf 8389566565) (lf 8389566565))) (node (node (lf 1351717) (lf 1035930177937129530) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1135009369000984634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738332016672) (lf 1022435876628267088) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 8121098337) (lf 7969687076654419230742) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1384601) (lf 3391803) (lf 8191210137324945391642) (lf 1384601)) (node (lf 130304007577741) (lf 16912539772) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784527) (lf 126459138850916) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150666052579048063176) (lf 990896381021896716) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3359083) (lf 7010510435711887654948) (lf 12013707411)) (node (lf 65425170178103) (lf 1008908577555300398) (lf 65425170178103) (lf 65425170178103)) (node (lf 6107603027) (lf 1130500273559961622) (lf 6107603027) (lf 6107603027)) (node (lf 7584161841) (lf 7010510423617259749390) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214813717) (lf 98959536537605) (lf 8191237175415384080440) (lf 2214813717)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 1130522264866586662) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147447) (lf 990882087907393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1368103) (lf 1080976068271767559) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1117004865827668044) (lf 5973286983) (lf 5973286983)) (node (lf 1013430876934635680) (lf 7674485122781442850828) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 6493992586751244533782) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 7305793441184017317910) (lf 1335431)) (node (lf 7046766629) (lf 138546787287045) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 123159127523406) (lf 6107537483) (lf 6107537483)) (node (lf 128108474179749) (lf 6124994649384040972300) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5167751181) (lf 3359055) (lf 8191093047033168429088) (lf 5167751181)) (node (lf 11216124826914795094032) (lf 100067101294636) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439662223) (lf 138003474382860) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958091) (lf 6493920524759159963662) (lf 1958091) (lf 1958091))) (node (node (lf 5838921751) (lf 3391869) (lf 8191147093527231856678) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 1135030259721961518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 936833391532834842) (lf 47834326425623) (lf 47834326425623)) (node (lf 958515) (lf 7674728318260832927758) (lf 958515) (lf 958515))) (node (node (lf 6375563287) (lf 98962086723589) (lf 8560289153779092930622) (lf 6375563287)) (node (lf 13356277955) (lf 117659958689846) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 1022431476971077688) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643491687329514818043960) (lf 7305766418486741418004) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1613957) (lf 3457325) (lf 7674566195271317061658) (lf 1613957)) (node (lf 3959791659) (lf 1106010) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1135039055815114836) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407143297191) (lf 6125039685380314759180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113259295359110) (lf 3178841) (lf 990893083829141536) (lf 113259295359110)) (node (lf 12148170915) (lf 1080958476085788716) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 1130512367651176462) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389501005) (lf 990874390923231246) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 810742499986800684) (lf 8191183127821809025072) (lf 2214797333)) (node (lf 136901614297241) (lf 8412553066105004310580) (lf 136901614297241) (lf 136901614297241)) (node (lf 135804250415255) (lf 1130507970812559392) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 6789077440436839301140) (lf 2023603) (lf 2023603))) (node (node (lf 15100813465) (lf 12214902838) (lf 999920077514719312) (lf 15100813465)) (node (lf 125907840311491) (lf 927843783860142138) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967029966) (lf 1044959920871243838) (lf 14967029966) (lf 14967029966)) (node (lf 1007707) (lf 990910675210141716) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1106053) (lf 3506485) (lf 990888685379911706) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 1135039055815114757) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 15033172058) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 7231916387398939181068) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 3375461) (lf 990900780410650656) (lf 10805715085)) (node (lf 12148170917) (lf 819754091852234798) (lf 12148170917) (lf 12148170917)) (node (lf 123709085556881) (lf 120956211978260) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927759) (lf 6493974567954688507918) (lf 7449927759) (lf 7449927759))) (node (node (lf 7969822190145161576596) (lf 1026915279751708679) (lf 8191291214212866113584) (lf 7969822190145161576596)) (node (lf 12819325083) (lf 1080962874132299828) (lf 12819325083) (lf 12819325083)) (node (lf 66526426882133) (lf 1022439172210409508) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 6125039689778361270292) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894341157) (lf 1116994971095728186) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 9298167921729048674362) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179345) (lf 1044959922079203408) (lf 123710025179345) (lf 123710025179345)) (node (lf 1729450434685173856) (lf 6125039690877872898070) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 1138699) (lf 3522875) (lf 8191237158922709663770) (lf 1138699)) (node (lf 15906218125) (lf 918828887084220460) (lf 15906218125) (lf 15906218125)) (node (lf 100949364581849158054887438) (lf 138553766936676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150666052579047833768) (lf 990899679556829196) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161207443) (lf 3539307) (lf 8191147092427720228900) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 927853678659469358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107586627) (lf 1130507970141470742) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074449) (lf 7231916388498450808846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 156132798840852) (lf 113258757996590) (lf 990910677626060856) (lf 156132798840852)) (node (lf 4228309039) (lf 131953475846196) (lf 4228309039) (lf 4228309039)) (node (lf 1117012018962432152) (lf 1044959919260631078) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130791) (lf 7010510426915794632724) (lf 16712130791) (lf 16712130791))) (node (node (lf 88859811084653856798556166) (lf 13691297868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1080976068271882316) (lf 7047028805) (lf 7047028805)) (node (lf 811075) (lf 5682263784414951669772) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 990883187553255446) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p39978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c6148c59094a12ac2b980db243d4b2e6da8a770aee4ab2401c91b10054b262b985b89bbb37742ea8d4aa58f056c95ac0e500f94ace39c869d0e624aca6dac7390d3a1cc4339870d082a1eba69dc0e700f9330639c8731256a31fc66087b10cea197c6da92c71a761c2c39c87310f66056c63b92cb06ee0e6269dc7390e621ecc0ad815119e234ec3d8865f0cea1d0c34e871318ee4b2c1c382f525914b1e6da87310e7233043d886730cea4ad434e92c70e260abc95b52c78e621ce43d886730cea4adc07384e509c216446a452bd8756142a6dac1b70e621ce466087b10cbe19cc33a87b3256a31fc3e28c6117ca31dc9638c6d0baa17346da870b07320ddc96592b709ae138461092bd18154b2e3e28be514a61eec3a187390e6215cc0a88157189e30e427a87790eb247f415b82b916f22e9c1b682ed24620c6a6dac7c517ca295452987430e721a743898387255a36d4591815106f24b2618c8ba6a58f2954529869d0aee4adc95684e50e254af621186bf02d248326bbc8ad0a1d330695a92bd047219cc32f87ad06964b1c34e838507220cec3898a55256e139406e8c6d0ba608345918cc11b720a2c6bb52c7a56a1f141c28393067634fc5f28ba706f22c8a6b2ccb51aca0a246b552c59b0a35ac1438cba90c7477443152c38ad21fee02e87fb11854afe95f87f8a583131446092bf9226229a95ec69d25770e4438752b9901a20b6489882ca56f294c52a807ca56b1ce434e87310cd24ace38783910f614ac606e807ca55f057403e41718f8a05be0b8802302dd4ab615782ad00f94aae1aa887f0b194aa618f831701f6053c09652a784360782952c2c9058e49ca43fc87f1106234a45dc9171175229646e88a4a54703a403e52038f82059c90152a1910621fa94fc90511e14a763e082b906f60d4294dc4ed12394a663e081690b46162244fc92b113d4a5e1e8862ea3df1b0c04f91eea52b027c1db8440a5271f14160838106c94a4626584a8a4f310a423148f9882601f2465c8cb11f249e2947c7fb00b921b6489886ca51b08cc33f48a18d1e120447c892111414a2e462887191aa21c2944c4fd0a514a1e31e867c8fe71fcc41c52858d921c3248fc391062d23ee47d868e8fd31fa448f48c992562322928c07500f2070a46dc6e70e191fbe3f788da8afb017492883308af303ec09945578af201e42be45518aae1cf42a852838dce1ab2940c431085e00ba31ac5fd0c6949fe30186e907ca1e143234877885221da93ec22d044e188a93dc6030c0e082293cc5850e4e1a3a47bc7f311ee1a3a93bc7c90d1e247449588f691a31fbc46852759242232a939c42d085600ba938c02b02d949be3028607005d226e482889a91df1adc25a841d013e10fa43bc6d52455213636786ac8fdb18043b486cd0c4511e62fe887710f61fa43f6884511da23ec149863508f21a3a3f8c7f11099211e3188847122e23ba936c23d052e0a328e9d1d30d1d22f64788905117949ae34788cf120a23ea934c24105720d62933c1510255499627a8524a4c710fc464892b112d498637d86f522cd497e06e80bca4bb2324495891c90932414424525b817e02f401180710259496606c80db0731495e0268206a4ab1e0c19d87b4a4a70cbc02e925190de1fee48087faa49f0b143a580ff063149361cf83e8a497013431c8208a49300f411381cb03e1491e0268229040d02a601c82730151491607c80f70e95490e09587890259490615d8318a47f00ec3b3811aa47b1cfc3a4854ea477178c38952398a5e14dc3a552378b9e1bec26152358076055403e52338c0618fc3565231839607ba86ec04f074a10a41f34247809a091c10450d5a18e0fe486850d3a1a60fd41f990d4a1a743741fd90d2a45f1b3c364867aa45b48b487083f321b548b61fc83ff21a5471e0e88250892f125c8e383ed07d6122c1cf8462a38f101c2048462892f125c8e3522b8f8a092435652298dd2489e21486aca44b0134115807c822703d4089522384420caa2a3c0f502aa044a2a0c5470a821d2a910c409091613ba90fc04f081a01f2874c6f70df643a290ec2792431486e1af816aa43300e40545217924223b290ac84f1057246c4155213844e01340e5820a911b2464446521189b201f2907c8771242208a906c7bd240e16241a988c90e3e482e3f99209923a1f22903c7bd10ea21f43f987ef123a23442c385890e3a1a143e4520586fa02d40d951eb8f82107c0b391eb0fe621d4464920386ae1cac2c551eb902e225c8f581808fd7077c3f5520186920d2c03e51ff882e01f28fed1fd0f9224743f98875120e0d44345872ca3fb1a0c343872d06a247ee485891710f147e607981188fd70edc3ae809f0bf6185447187eb23ef20f444c91f5a3b61a3422051f380e215ea47ec89d0d1e1fbc47e51f189ea157429244ed925621d2273c4e700ea13b28f7c4b3083a10fa8edc6c323b5475e2fd875f0d7a475a8f6c10f0a1d47ae2ea843ea3d317ec35d83b70a2a0b4430a51e78c0218828f2c7890e95478e11f8354a3c310443d751df82d20d628eec92110ed476e04f8262a3b30adc1a851d783be18528eac1690482161c3958358a3a7248447c51d185720d5a8e7c7bf09ee16128e6c39f080e1d941e351cb8f7e05a41aa51c9813e06028e3c3a507dd19e6120823f150919de33b807b0cf1) (ReplayFast.packedGroup 6 0x48263de9208a5671d5c35c90978f7a1f227fac01500d6017c095801300d202e40368017040e00f44c889ad14a626fc4b88a5b03be07ec7fa4dbb8c0636ea7facff51de20e240c79096a4bf0aa41248280a42f1e0c19d82c10702331c18c927b0412197c372870d0f6e190429e857b09a60f9a8fdc85d107f241441f51d98846473a71fc17b1a19378681b8f6102f639026eec6e709a612b223cc6e10ef607ec23c4dcf848247626e1d0351c7e05ec7af4dbb8cbe1dfc6604db584ce1ab26d7c6e709a61c4a6d5c65f1b431b9438748a3920a228a6cecfa91cf605f48684d89807600e401f8f9d218a360e0be8e6e9afb1ae43ad87bd13ce264412082b706a2482c43a4d798a621d2a65cc03b007a32e2423c767108d35ce3e0824106f20d426b8c5eb038535ae16988e591ca241442e4d6584ba341647189171079340631892cb06a133fe350871299f7212443d4cf79dc20b4474c4cf5a3f61cb265fc5b30be9211e01d803d057632fa148c6e10ef607ec423829099e31b9c269870c998f0cec1c0831699831b943214cb58f0215b43d747bb86761e0c3d846218c021d943348620879f0f3c01c803d2566192466086a9196a1c2c1408a7312e21ae401d803d0e861cc43dd8cb986860bb23ddc7570bf61eec4d681df1971330e48288e4996b0f3c01c803f2566192466086a708ce29cc5118cb513fd32fe19d82ec996b1d5c35c85fb0f760edc65a860e8ff3244c3fc805c9197130c2c8d2bf00b90f3e66092b3079e1644465869d0e2619246da87430e721cc415482af255a48043d98157197e0bb43e28374997f1d5c35c85fb0f76075c65cc611196b238c48b89230f9132c64718917124532a66588cc7195a15240c38ca89963063c0c48ced0a9234aa4c3d2c7130e1eca652cd4b1a1e32c42a4819b19e1203e48c880e93af15dc03e49b9a53e233a4c3c1592569232e34e87130722232a484c92112121cb2465c04d00961d0c39c831b1382232c67d8cf505e60e1c67f48cb8d4e012434e804f09522844465804d0092261c17c8d7308ea32d24c3cda108ea32e2465c04f009a367417c8d708b2333041e792b30cbe36d439c87310e16232c3d98591194a0cec1c2804d00921f1465f89d7130e26e41bc92c4997f264c02680491aca07ec4e04ca58e721cc490087b28b2336d466092b3079e232c30480e709ca13841e585911bc2370c6a485d3186a0edc603497f87fa15a2465c8cb01ce139406e84d709c216442dd8de51986065c6a448cb8f5a1c2c32f86750c92232c2bb85df09a615b46ab921f009601246528cbf19ee34246548d01050e11ec4bf4cbf8092341465f8d79198d3416652804b0e721d0c026831b1a0a35e46d78d6b1b2d35e62908a2e9a0b012c39c8743009a0c6c6c58d6b1b3932960268049009632d467a8d711afa148423d8a0691971ae42fd88cb0b2218241e5878d194a01f409a857302b605443a187391b8634146c98dab1a9200dc021822101a2360c18d8d79173636161da92529b07088401b820d04120bbc016925307d60fcc6e74d799af2341417c8daa994b1d0c39c87c50096013418d838300961ce43a1804d063636ec6bc8dab05e62702465c7bb0e861d0439c87c509963294025804d009e018c18d857b0ab216744658a3e9ad70be414389789197264c52e89c113d2284437081fb0ef609042118631242e232a652c07d0ae626ec2da85951bc926ee4dd8ba99752167c2d08c1a9753307c2d58c4c9377317c62585a518390f3e959865f0cea33046da869d1bba1c4c4dd83ce973b0a7c197898d90da21421e7c7390e621ecc53b8d57165a0f3c06e807d0ae6056c4c692c90996164463a85cd1a91263692f84cb092616446f243cf8e721cc43d9898d14ee36146ab86091ad64b3c1e7807d09ae2e7414385bb1b2d2e762dd8cc6879f01143a187390f1a04d42b9815b02a2055c18d8d83196232e465b8ca9198e3294068821705f216d4245803317522e7465f83cf24a5360e1438d831a6e365c67b80c50b6a122c17c84cb07963622967c7390e621ecc6c287430f8a4b3c96484d700fa054418d8382a59f355c2b9807d09c2164466182871b2536260228d831a6e36246c58217028a00dc1f992529b0b355c3a087390d4e1a743e2820d061e08240168025005205d496785bb07d236142ac92c8a59f355c26b807d0ae616e41f584ae9b0b16ec6638d09033634aa6b5c7390e621ecc53b8d57196a35ac6be8d8500fa135c6dcc0b5185135ae63a8c6b0b4235ac6144d858ae616d46b5c4cb0b2235e26abc5771977139403e498d8e721cc43d98d571b0a0e640ad80e700fa01240268cbb1ad60a1c4c64d5786ee29dc6ab807d02b60e626abc37701ce0e624ddc9bb06761f145d88bef14af0de459649bba5661eb46ee865f0cea33043048db506860d2c19d8d571b7248049128a57137626340fd83851ad536e634e87130d52038c07384e501ba0a041c292491b0a36e46b58d3f1976174c1438b1e9aaf18240fa8add1706077c1c28d5690cb245c43252cd8ebe242e48b890b0e59216649088589183244c460480b9232202a964cc6b185216ac62c4ddd9b6a377439c873125921eca965d29f10f54b2653b834b2559377695986750e1636d453b92c7259631d46ee82af259201f245ec7790a4a22f43174ddd98d61a9c34e8ddd0b42)) (q (ReplayFast.packedGroup 6 0x478e0b491e2a5fb425c211891d1192473a97dc3e9005604aa974c0fb02554b9e35e8610a5b31fdc42a82a0a5a715442a7850302554ad6324860ea5571d9433d52a7876e183a94bc24106b149b606d80bca4d308f447d44a78d3e129a92dc39f07d548de4668586a437051492952178fc21f9a901c41f239d25863af92b490eb21d44b051fd808e4bfa8f4c04725f9478e3e092aaa3ab0df48ea51df8f7a47f28e8c75f23d1373e02492fa9aaf18049744ca9858a4b4a45ec5fd117932966548ca4998f138c6ab4933883e480a148c5fd052124c63bc9296892f013c24b492b880248da490c7c123bd246e3c092e692331cf490b49178f82373a48ac2c1198d244e3c092d892231f048f1490f806a4a9a486c6dd24d92416025925a92030de493448eb810e486a319c5fd0c650d563e083548c1f17ec307462f8bfa18ba0f1c03503c5079601a81e483c300d40f043bb806e0eea1dcc03707710ef601b83bc814300c405041218086048205bc041016d07fe02281fe8403011410041fd808a07f20f3c03503cd23863e091d087ab011c1ea43d3808e0f4a1ebc04707ad18c62fe86309077248441d48199242206246ec92111c11ff649587fc916f24ac47548a9925622da444c901111120de4808836905f240441748539202214a449c9011151224648088928fcb244c3f248879226221a41ac9131069220e489889090cf220c433486191062182421c8831085209e44188269043220c41048b391ba22ca44ec8dd1139209646e8824903f237440f48fb920a23ea481c9051205238e48b891490b7245c42d48af922e22ba445c91711c52206440888a918f220446348ab910222aa47ac88112652256440889491ab235447a485591aa2152418c8d51061241e46a89308fc7246c3f14885923622123f0c9190fc120ce48c88328e5b244439648ff921e1cb23ffc90d0e591ff6483872c8d1f23fc347405d8ffe01723fbc7fd00b91fd63fb805c8fcf1fd402e40118fce00423f2c7e500211f8e3f1801086a31f041a843598f820d621a9c7c106a50d5e3e083568b131efc2c4458d8f7e16322c2c7bf0b09161e3df85868b171efc2c546118bf61842309c5fb0c2518562fd86148fd71b0c3f552f5809e4bd2979c04925e54b4636592d0a4cf012c9334cc18c06330296bc4cb25ad135e36484d6879f1f0c1e752438096490a925c22924954c0e113925681530384054527d8c0249f2926c04f249915e60258578a463089c91845478076151a089c03b02250826026820884170134105420f809a083a1f5c04f07d50fbe02783ee87d3013c1f443e7809e0f9a1f6c04f07d90836026820c83df00f40f743658f8a0d92057c039015d02ae01c80aa875318141d441198076046208ac03b022902fe02480be8c8f180c32351f9807647e2096c04b025904be025812e8267012c0994131809604c205ec049017902e602480b88177012405d40ad807202b2058c0390161045e01d81168257012c095411b8076046a311c6010c45189e30086268c8b180c32246438c06190a320c6030c8107b601e81ec83eb00f40fa41f1807a07c20f9c03d03e50f1601f83c4878700fc1e143c9807e0f221e3c03f078d0f2e01f83ca8c4b180431246298c0218a23e7c7c30f9d4bb63de92ec8c431b14310527b809a49ea8e6c03f23994c06438832e8fc31f8400852ff81aa4bf61fa88caa5f702e404792f981221ab21d3c3eb0c0a0e9c3a552f78d4a093c126874b0a031404281802ea5eb0e941f452f3812202ea978c7650cd21eba977c6bd03be0972976c7bf18d54bae0278550a5d3181c35281f105014b4615584d0867f0cfc96852e7867e049c18d52e5824e4b52971c7810aa61cd43d947b9a1ae183484e47b78f6e1cbc3dc52e193ae17da96fce771f4a05f486649d78aea275a96ec17702fa38e296dc151029e1eca96cc5730aa94b5e373842909554b562b98550a5a735f401480fb04120c7a954c7831afa0c7c18b92a9024e4b4619e807ca59f3f140be8e8ea5931e0c33a833d0f61482e84f8f6d05a243027facea11f4211d47cf4dbb9f763aa423a8fb29afb012c026831e99733b146f7817b1d3129261db87c893ab3b5c754817b1bf526de8218fef03363baa4c2c01b003a05b23e4cfab20fa05ec73f44d78dce132c38944d18dce135c38942078dce19cc268870c80bf29cc01f862100be005c0368ff51afa1d9c1a18cb9108e0acc39f820706da1ec46dd86490f9221d44ea899111e30de44df4875928224e41bc89448f931ef44b086c113aa08fc1a8887510f624ac482891d11e226dc3e48984936f482c4db8a491a0317f4680520b8f7a1f263ab87c89a031b843bd92c893ab1b043de89d312fa26d44ea85fb0eae07ec370877b0c62482c475496192c2250449c89450bfa1b843bd81fb048234026bec9ad14e626447fa8d7d06fa279a6becff51af94b260fd8630a41321d44959208a4bf050492947f38fe621d290bc7350a661eca6bec03f0c4235f45294ff59fea1d9c15e8cb89feb017c036801700de00640359217040e36ec01e803924be00fc3108ff5137e017c0368017040e25c401e8991135a294c52d81df03f60dfc87b4ff5807e1884037806d0032005c02f806b242e00f401c925f040e36ec7fa52c58d824afe3ad9096a56b17ec46f88570c220b4c32483210f61) (q (ReplayFast.packedGroup 6 0x6d42d98c2b270506d60b28c14836706d456885950bb217742d981b311a2249c56b8c8b11a2249c46992a1119a22ec0b7816517d630f484b8c4119123154343855f0eea472c944819120812b5e3c1833b0f661d343b2941519152b460d9836911a2249c46688af119e330c2ca85d90b660d9c5688ad718a62df427e8b27190e30fc1b38b7d0eaa157c8f64b278f060cec3d987b70e9a1d943248c7903be4b9a568cad106d25042568c3690f060cec9ef8ad0836b06cc2dd85bf0bb250340da8be9280e2c9a0dac8d1124e2d7c61e8beb212e3094a078a6514c2234c41388cf1146212412981b516512d7e3c488d1124e0cec9f387b316be1d94a0ad09728271ae463d5411987a5042568c7b316be1d945689096a81b50346455411a12e503e3608ad8a81b310446889270eb2425c360836915b1502e3b28628a81305a41a9540791a64a8498954058676500e3b187b2a8031dcc485531386fa4c4a9ffc2c3041124861be824112414ff63438356a7f70cd43d944838d0e425a0dac37d048205a421186e3016a12049028483279e06d414980d307ea0854150813926814fe60b4835695a31ae43608ad0a7ef05949fac4f70b0d4fce1db8614a7e3150425453dd8fd2425a9e2c4230dc6120a60ac5870b1213dc2118c14a7870d843a541b38366322a9ced2810d591c661c19076836706cc63346538ada4f9a0d9cbad03662fac1bd82b90a5305a49e141b3a73a1c646448bad27ca4f1462084f70e9e1ef42cc81650b0e233c46688d1253e22bc45d892727ba2ca432981b30a5231520d9c43514ca298428b81b3184a4fbe2648429273d194e594874f0ca632029cfc6e9273d194e68086490f2e19342858c7b07561b3c3b691e683670dfc27b81650b0e233445788cf253e228c2e08423036602d43718481036e06e40dd848309620fd42fa84c50ab6229c28588830ff20e7432983d4a73b4f4c38cc367175a1c6462053938eca4e4a38cc4f716fe1d6c3de8165021e161c46688d1115e4e74493850f0efe4f742ad8718a7db1a242c253e98c9234029e2cc8b18ce4f1497685950bb24fa45d653858eca4e125afc75b0eb22d7a9f5c77f27bd4fa662a84fd0efa05942c388cd11a2249c9ee811f0efa13f40b28587119a22ec94488cf253e4fa4644855f18814fa69ef83430efe1edc64086491a022ca29e2d3c518cd4f9e3c093dea7c71d943d953c5991616542d98bad27c630940b284230b12234c95093c517d54f8e2ca85d927c613dc62046538ca634029f1d2ed175a4e0c46688d1124e4f8c9f2836727b94f963bb8c88a7c71e049ef871927bb4f745bf539d96fe320415a875b27b11c6638c877b1902425c35c8c7b0eca4e72294c11f0abe14a29e3c2b9278d4f862af850aa7bf1d9c1a187b2a7bb0ad43ad890b0d06425a296c11f07a214b29edc14b025507ae0f58622a7b317f43bd890aa7af1f4c64453d586f62faa9e9cc890fa631c2934c6e324d12fce211841f17e54f461bd82b927854f161bd93c4a53b08fc94e53cf816a1b8c14753cd830e062c80b4c3d8e9e1d6461e53cb8ffa24729e4c07b00ee160a9e3c2b5168130ae27e84f71855120621180b50dc612029e2c2b906a54f0e9038352a783054409841b3884602d42c481b3104e234a2dbc4290b6d4efe115820ca77b01cc03b81c2931b263415053bb80e213c29dcc16306a54ede1af816ea05f40bc0c78f3284f709ec35653b5829a04aa9d9c1eb27631b4431453af8d9e0f1a9d6c2b706ad4eae27a850aa7530af43a545918b2212fa9d3c08f017d4e960449218a7271dfc9c953a3924e4e8640f8180a73f0f94252539d8cba1eba9cdc74b27330e8c1e153978ec2242a9cac883114d4af695e84668a4b0edc35d875d09ea142c45888ad198622a430785250c920f3432053938cba19129c8c4fd212e4e3e48e88c9270705942c346458c821914348927d27054e363b1877f0cba1b34984862306e20dbc1a4938b839e07b29c4c10f0a264e1e84b88b3124d4e163bf865d0f5e1ec42ad83490a4a0f3432086450d224e0e92b81cb0c454e061cf83e6a6ff0edc2858439113622c29bec163262d4dde3ab9376a6f71d4427e855f26094de62c79326a6ef1ae49985375804602fa9b9c22d24ad4dc61c287b2a6df074c92b536d81f6490a9b5c3890be922061dc888100b94da636687690f9d4d9e205840d0f5d4d966e784a8a6c71fa445c43c18d9e0f048f3536191a223fa995c6cd26554c161db9304a6bf023405c535d8ec64c249adc4190f654d6620e9276a6af03ec9aac14f02554d4e27a91eca6a313542fa534f80560fa29a6c1c124014d2e11c867aa693238c46653478a4a4d1645d88cca6871a1484b534190aa1fda99fc155022d4cf69988588a677077c4b05339811a02fa99bd245022d4cd63fb8855053d4a9e35d92a6a60b4c1490153338eb2425a998d25d212d4cbe3609096a65b048440787e6a6571da48f353298f0201dc2b987b725561eca993c6d30f9d4c9604680baa647179c3db5321899210a4252531f8ab61eda8e4c1bd23914c76307931b8a1622cc47353198b261f3a98bc241212e4a6c1aa531581ba02f2989c24123954c4645188cea61f13f420f8584a4ef1ef41209276a61b0884929530b845e07d2984c7630f614c1e11b867a85470a9c151807ca60b142c97fc8af1199) (ReplayFast.packedGroup 6 0x2402c83f1059a0b4485c87ad069a15fc17785170a7a04847f240b3860e0c043a5400f801e095c10090cb0012016402a805b07e20f1c1e5802b073e10d486380a107ea2014864886d09be160c3c687ad21720cc416682d12891003e039825700aa016c304861b016610d40508805101220b445581e3038a002c00781c7214a0c342e084df2192513437d84ba861b0804865800907e234f469f88150af63f94299946281670fc41e1839f218e02cc1fa8ee301ba4322059c3f10c120f0c1d1839b005a00ac30d8073012e0a5410090cb001234f469f80b301d6155c7f2945f038e4294a3194690afe14fc3a5830d24ad51a62b687a1025e0c343a554638af6160c29f865d0e960c34105545f84ae0804865800900b2014c028805b07e2078c414882b0fc221ac08a8f65219a04242f2858328a31e343d683312171155e304825700b6155c0f188290012014c02883f1078600ac1cd81150fc203bc7b24557852a025c05980eb00e6080486581c50016003c0e390a5102a177c2ab48158402432c004805900b60fc42bd85830a2e1e343d6865d28de42e4105886905de0cba2abc1a9219d111630f83c687af432422883c284030ff486283f7218e0e7c20090c907e2079e40a83c283cb021c05541d5812605b2004c00921960ff486283f7218e0e7c1f883c30012432c1fe90c5080248ba056c08f0175002602d83f102a205740ab8fe521723d940ea80ad001243241fa83fb0806431c86290d124b60f8431e862b214a0be41e386090c3e426c16881c703ca08044198828801351b400481511fca02b4a28815d00e20fc4a31945f219900260ab81511fca02b4a28846f03aa3d94077815d217201c403b83f1088a431c1f990c528d20f0c1e58c2f005a182484d82d10736079c0048521219e177c2ab866909e10026446800928de18ac1eb41e79c8a016c1f8882903ce433412b85e521561c2c278546f80b2014c028880f0fc204840e382ef28dd002602c805b000e00240f28829111a203c1eb81210c560bbc17c946f84164292a34c445218e0fcc40a90c4a8a34354222c48b088902b60ea83f128ca432405690c507fe0fcc86890c707da51a4038945109de51b62f290cca8a31374a28546982ba01c490a84ea815b0754a3290c902ae3d940ae90b900e20fc49c090d528d213ac375870b185e42ac84d82d1015951a60ea922f28cb0fc41fa83fb218e4e0486241d582ba01c41f8856f03aa519427490c907ea0fec86390c5289f0e7c1e141d5a8d243140ea922fa192205622890cc888b123ca3590ce83ab11142149469218a15cc0a88fe500c601ac03b83f11a7a34fc1fa8403218e4344298853b0a6a0e7c1f290cf288e48bc33f874b0dce4b5c356808f03aa00bc080819f20751116a3490c50a2e05447f281571eca03bc0ae90b900b2016c1f8844521920fd420190c721a20e7c92683c70c7a182430f90a521360be40e382d1024207944188814888b51a4862856f02ba0544038807707e2111422984ef242a435429d839f249a0f1ca2786e50c8651b40e8806300d601dc39b862324ae0b1415d802f049607b2a36c1d10632495aa35c1a91dc551a62b7857302ba01c403b83f107fe0fcc1fd90d1218e4324a34921509dd51a61f284cb0cfd51961f8946728ca518c864546587e20fd41fd9465218d519e1f890d121aa0ffca32c3df07864312a31c4f1242b1c2c1cc40ad87e20f2c1e18609004e48541298257015a391290ac05500b6079c90a82a0a8c3020405b545f88b2117486483fb2189517686785e508a243141f990c7091e3b8ca2e815128b1517677190cf07e2516c2bd54578bca13bc03880dd01d23b8c867945728b714f4a2cc1a91fc9515e2c094558f5a0e62a29c3fb21920ff486585e507e6431c1f885350916514c8f984eea8a70fcc86383f107f6432424583fd219614d41f685e507fe4344a28c65f0aad513e1f88d3d1a7e13bc27486c90d5a1bfc37283e921a951361f8846f1a7a34fc1fa84010806431c86590d1249a0e7c1f386370a6a433c23b8ee3017e024404786ad2897185c1e35449822e3d92a23c61b078d511604280d70175510e3a3873b0635510604480e3015550fe940941aa87b1e0c18b48f9807e23e2006d28f00ba204c44a8121001a0f4a617c61f0795235627e84f5185d130667a8916897712ec02a84c08cb31fdc46a8658a87713f427a8c30a87350e45c08761188550e63a9875516c150de2808552a7131d6c9c454358e92154a92dc40724b550ce13881eea8630df41209205241e0d52a17c7c505824792a16c157023550ae0ad857b00ea070aa14c09f0309509e20e9268a6a715749a9542589ea143aa11c0df016150860a68130a83f036405e541d8dd20814323541b8dd21ab2a0cc08702d9505e046816ca82b035c05841b38366319aa08c19b1dc5503e42d82d4a81b0ad4a03c10f05a94fee15a93d8a7e71d6499752e78d764fca8f6c41f088132a60878512990f232440b4c7982061414013816c97d31e0c5f44c5381f604b261fcca9041200940b64c3d847a4f3a615c2c10e9530562e7843897d31d9c9fd4b2783ae0eac31441b3964e06ca5bec07102292c9e593836b11a64a841b7837117d62d7e5bf8ad9056e08fc9fc4b27a7ee310256bc6e90f0a0f943204ad188321a020dac1df0ebe18420d9c1b30b2a)))) (q (q (ReplayFast.packedGroup 6 0x239a8f0c3cb08264782a26c23303e9512e20983caa8930ad43fe54478cba1ed2a0dd25d0b0d4dbe190855b0f654ae615d874aa4f308fc1a8522f899249e2913c64b0c1d43763c18335248107ae36881ea90cf34040fd88f310ce0bfa86ac66726de191a6e8cd7102a204b493385330616243a6c4c6051b11371633a805f00f936261f886011ba20f1c1f98dc49ae303f407f890e985f039c6b8490f8f4e1e843a5486b8052008c092943690630fac1f390dd283520b6097882981fe03f43a54815810a035c05c480f804a036405c400f82a2003a404c6910d3e119a236c46d0d2e1192400c461089e1ab23ffc15302291f961e383c30d9e489a30ec6990d5611a22abc41709e214c638286ff0d5912b63d681e3094f1b1433e44858bca1c4a224c76d0c510f5e25384ac875f011c0219024875b03a4278431d88b213c218ac0e309dd0c3611b87b6860f10341f6429d8d221a7c23442018c960eea0f1c7ad0cfd071615d943c81db112422d86ac80ff087401a804302764a3a004c31d0e7e0c52002c3f1000a42ac03f80e921920fd41fd90c7218a0e7c1e18005215601fc07490c901b63b8c1fa90c70402432c00481c50bb203b20e2c3f10402432c00290ab00fe03a486483fb218a100c86883f5218e0e7c004944b01c211a486e85350be5002600290ab00fe03a486483f5218e0804865800907e2071429a857a838b0014855807f01d2432406d8ee307ea431c10090cb01db433c076945b28c903b68678005215601fc07490c907f6431406d8ee3080643441fa90c70402432c21484ab0c6e516c92d407f800a42ac10090cb00120fc407690c507fe0fcc1fd90d1218e432411b870b243e00e40e2807f09de4884242945d08d61b54158407f81da01fc86241c581da43141ff90d1000a42ac1fd90c90e16080486583f128da13c2076c0052156002401f80ed21920fd420190c721a208dc90f40eda19a0804865800907e2179422883cb0af6160c27884e90cd2519a029c45501c6009c055400587e20014722805301da431c1f990c507ea432422a80e3052a00241e180210a6223e2076c0051c8a080486581e30a6a14f48678fe5038a03b20f3d29f0ffd03b60028e4500a6002401c80ec83c700147228053052a0804865800907e251542bf41c581ae51aa076d21f04720a541cc405387e2434486a840307fe43248628455289d00161f8800521a2435420183ff219243141cf81e6800b001484d83f100a643146178445073e431c1fa922e80a7001484d8233007a0a5410090cb00120fcc1fd90c72192487c06e8ee328aa0fcc8638201219600241f880530afd02de080874a80ab037424780ba80a7080486585350a7a51648674051839e07c200cc5e50af5004630e81f08017187c3404005801200647b2829d04ae016c005800500323d9405b822d214a071c18382cd03c220c40f181c5218a0fec864805500a6014404180a1075a0ecc00880ed28bd0c1e004811a853b045407a903a83c70714862800b04ae001400c8f65016e08b485281c70012014c028805b100a2004416890f03c60b341d7811701da03d43f08083207507160058257000a00647b280b7045a42940e3800900aa016c1f88115023600ac07a82cd078640ec0f08435010620b418340b7807600241f8807d003a045200cc00b000a095c00483f1219a05ec81d81c5214a071c00c90c51b120c347718081050e02dc90f807d218e00841fa83d6816f0804865800900aa016c1f88239053a42e486482d1289a078495c80b6861b0804865800907e2012404688f9053a43241fa90c7073e511c1e3867106190a762f284510b0619d42784019a19a002c00282950402432c00483f107e60feca2990c72192179414e8ee3091e515c00c921f0a6308e41cc401980320fa432f8582853b001400590cd038a42940e3825700aa014c028805b01020a1c14e890f03c604241d783b30fca0c1e40280a0838b0804865800907e20134116807d003236241f983fb28a6431c86490cf0c7a0fac1f4853d091e51ac7f2407f8402432c1fd946d2191003e29e812c8017435486883ff218a0e7c20190c903ae0804865800907e20f1c1e186cf0c461d942bf85830a7a14d42648fe5219e06a498a8ee2800b075c10090cb00120fc400290d121aa100c1ff90c9218a0e7c1e383c30d9e137c31187650b0500160078f65000a43141fd90c901ba3b8c04083f3218e01cc12b82012196002402a83f100fe0ecc0508805100220b40e2800b01de243c7f282d10a7a42e43d6857e80ff001486283fb21920374771808104ae0154029805100b601fc0f18307105220b407687e1100a0eb4050407f800a43141f990c700e601fa14ec3fb21920fcc86382012196015402d83f1105220ac405884f28c20a7423786eb219a514ca2b430787f6432412b805500b6078c416880501420eb4a2f400f800a43141fd90c901ba003c77141c587e6431c0298051075e1f8403fc1c5038e429431e8208801f002408a80f301ea3f940cd903a800f145c2bd400580e6095c004805b07e2003c03f8005000e02040418ee32076037486483f5218e0e7c1e3860903c620a4415880f10d60c1c1cdc0f502290c1e1f8820121960e7ca23805900b63d941839451061b0fc410090cb001234f469f857f0a6214ec3a58361020205d2183c2012196) (q (ReplayFast.packedGroup 6 0x101c9265231807a48c2aefc18f03263c3aaeec87d11a2162a240c5af09010f0633583c0abb7555432055d990fe0d5aaebd29f0c6157560e58208aba719a43b287baaba3116438955cf8f0e191aae6c4190b054abe11a92aeab9708bc0f655c9882e1c2cae3c2370d01571629f812eab87038c05855c1882a15faadfd2ad0cfd558e2099562801b1e741974003808e1474000c00d000600044098120ab7b1d9431152f981b602ec05692f8ab7718f41f455b981ba124c99255b78d2e12aaadac0e12b0556ce06d935eab63039c0e155af81c611640f255ad82b6070a617c15b185d56ae01083c6ab53124c98a55a783de00b422251ff846e47fa049c09501261ab2ad2c0e9046e1c2c15855a381ce13c2ad0c02d03dd34ee37384290d921ab2431c14d1a750bfe15c82ff10c60d422a6c54d07714ea63e293a8ab3f1b2496b959d81b6373aacdc41d087156663b19378ab2f4afc15a93caab2b1cd439e87b2ab2715443c089190a9d564630286030e8a1cec2a7840907d1306eac88c1b0b5e312aac8c5b10b5a3072147c6dd051d563e1b186acab1b197c3db557faafe118a9d7d3af08d1119623284690d9e2222ac0c2c107025602913c6b1244d562e03c83c6ab130364992558786664902ac2c0df2b07021c90c558186760c628dacf33237a11d48da557f8daa4864236557da51e230c2b343a1878655541d084a4aaf701ec03b857aaaf31b1431140b7820602daabbc1c703f955d607680aaaae700dc1fd928eaae3102c03e556f8926037405d556d8e0a1a02ab5c023017155a62f3815b0b05559e20c956582b65482ab1c61f0cf90ef6011921880af016c02b83bc8a9b15342b2556182ba1eb41a6555f8c7a082aaaec413078d556e20683eaa93707b4a4d81f0aab305743d684190afd555e06f9218aaab0e7c20383c2aaa710442bd555187ea0f4aaa7c23900f9553633486c50e1d552e414812c86170c2c189874aaa93021406b80aaaa8f03cc0965545812a05aaaa1c0f52a15005600a801d00f95506009801b00f954dea9b8114aa7f491408a553d80e201d42c1553b9052545aa9cc1172a6f48fc92255358f021dfc1f55533808e0e7444055318dd2190aa97c21d006a051406991e8aa5b0b942a3552b8112022c35655298a725492945c41502a214e42bd45698ad24a2c19855278c3e0f12222c4130889524e1139492aa4b0544629552381ae4862a90c03901be01f2244c489092a1ab2a8fc3f3073a0f4c1dc951d910a223aa8dc3a3079154663628cf08933126425086aca9f7095c0504265842e53ea12dc25b0d0e0992005c4130015545e0a885390259545602295138fee21c4195551180ea01cc1e3802d03e103fe2a180ff0259543e07d9266aa1b009c05d550b82ae0452a84c49f07cd47ce03a91f2aa0f082401280b8912308e4118862280072244947800307a547fe07491feaa0b082401280baaa0700dc1fe928eaa03184446e88eca9ff023493754fd80960134a2154fb85e60caaa76d4ed1b8e0fec6ef54f9a3f2339aa7bd28f0f3a21bc19854f582ae160aa79c411078d53c60a580f3022953be0fd8cd29ab300dc01a8d58a9db100c1ff8dc0a9d7006c03080aaa9d353a46cc82151afd53a611182191ac5531620594c4a9cf1c2c9a554e591f621ec1ab4d03850e332266ec139027e340c8fc8cdca9c7054c08d54e182fe537e40f887ca9bb03d408c54db88e647a2a6cc4730b2152be3008607295d535e2768856a9ab008c0554d179a2e34441688ccc9a8318346a054d381a24b62a61c73b0e8a180c30285550aa6122c1f44da3a9861e5c3cc8da2a98736c43cd8de29a8b530c6a254d186ae533e346858aa99b1804303823303e1532e97f850ea63b1aec1db931ca99317546ef54c78c0218141e34d5780d201cc07180e91aad35166a185cf1a89531630186050a6a0faaa61c5d30baa375aa60cd6119ce0b446d854bf82aa046aa5ec40f01c6115427854bb8c02180c03380650cf50c76071831ca6834d0414d54b99bbe1bec6cc54b782fa339aa5ad307261152ce07184e8a96319cc38653678e761ccc9b354af846207c2a56c75f0c1a0b4a69ccd391a620b4466754ab84520822a54c47523f9529e3008603294b01e403b867aa9471ccc3e7435391a64a841a954a188461622a4fc0e909dd07ae3b681eaa50f103494347fb8ff61592a4ed3950979488e3fb88712445526e36891e6a933054429e812ea92f054429e840b0afd4a1e116928691130e7c1e343bd8aca0ef42a6c889118515162a2854d0e955256115820aa927072c0f6549181c24862a47c2c10f0e0c62a46c64726e61902a45c6290466479aa44c1570225521e7768ff1034e433aa42c0d926bd520e38487030d595196a329096a9031c541cb87b6a8ff480403e86750f6d51f621484cb273d51ee11881f4a8f305442c154778dca197c38654758f060c62a39d4730f6e15d42bb8717a55a1c5638b86910e2951ce27285df09c648043db54718d92137438649318bfa24c2a37c14d025951b61f28ad728c615643239267045a51ae0149256a8d3047c7f85467829e04c2a32c8b71239518e1f287850a9d517e3c18c2aa453180c914545d8cbe1eea615c7c51855516e1048316a8b3196c372870ca8af1e5c285545591ee20e2a02c7832809514e66188cea8a30e5c3d9544f913a) (ReplayFast.packedGroup 6 0x59c47f858b0d1a1a2467a8356ae4f1b2c1405725924622bc28743bf877e0ea2b48c5fd2d215c8e32681b4ae430c6418b94f12926337c7cb8f77059e1ff2b8fc2b704820d5ab8ec37d262d488e110922291ff0adc3a988cd11a62344457885b2542143c16a83570f2a1a2c47f571b91924fd2b8cc169240e4c4ab8bc4ed27f154161149504a9cb17f4a72571581b202eab47c22905610b0e161968eae27570cb188712a5374a6c488571185be1d2ab87c72b06a15c368559003031e3bf2b85c7eb18b5576e372865b2bb6479ab84c78719815b5626596d52de15c1e1138208ae0b02d474c5703852a135a60fcc5f0b5e307ab80c42324d15bfe04080c301415bf62088582adf710342a856f98e6a1562acfd59f09ad5bdea6b95e8adeb058ca1856f38b3a4fd2b78c6c909965992b77cf172032063c86656ed89965bae2148466add3103c1e556a983ee5aa2b73c72b0a1d5b960499660ac47588ca46567fab9a1064b3f54498eee5122acdc411079523f647e959aadc700fc01e8628adc303646e756df8b424762b6ec64915ad4c1627b9304acdb13d4b3656db83960a02b6cc1290a060412a00c5fd28015b5e4308928a5ef1e2497b56d5aa4612a22a2c04f0a0215140825671923a2324b2084f7124622bc492889b2ce247b28efc2b90eb2477ab69c4052af9597eb2f8356ada3059c2c556cf8dd21902b66c7590f7a13d4b3751df89ea477ab65c6cf08cd5b2630683baad8f05ec72556c5876e566ab61c10f13595b062d68bccad7f0ff4abe56bd8efe1902b5dc55b0a1d5ae60cd8f34a6b31afc3719358ad6f1b8c47d51df8efa477ab5ac04d009e191ab59c6ab05015ac603d8208ad5f16bc8ec56ad883e10fab55c2c106c95aa636c86510ee618c2b53c6cf23cd5a9601980370a255a8e453888707755a860b4964aacdf17f4b3754d580e25352922d24502315a7e459885e8ddb0edc3ae85fb083e1ad4661889b11f64a9c3768438ad3b4a7c498569b8a1243aab4cc6bd0c1d5a5ea2791ecad2b22cc47f56938bfa1b7c47d56918dbe23dab47c2c5005d5a363468354a7c313d49f0568b8d1a0d5ab44c08702e55a1e0b39640a9a3232427694d0ad0b008c08a5683904205fab40c0792cff01dc3404c87ac82321c0c1567dabb25902b3dc81f108159e6464858aacef21e4b3ac58b2ce71a24485567182f6144ab37c7791215596627b86dd04821f0435a96412cb21c84394966aacdb157c287566b8f822334469890b25421a2c1ac5659883e5962b22d0f31dde06a47f9560788525912232c46d080e11920bad60702e9577627b8169083e57748e55669a3ba0d52b31c0272cc5599e2649665885211a2b31c02b02e9598605b8174acbf1ca447d565da2f610dc7354261813e1b0c130565b883a1102b2cd26b2c81595e7c3905702f63972b2ac55f18b1594e85a9037033e3f82b28cfed03523ba2aefceeb1fde06a48775013a02643047f181a91dc1404eaef9013032e3ad2b27cf3b1eda06a474c564d830e4032b25c4f70b5e108c2c656498b5e480ab23c1971d65591626484aaac873e3422fd05f02f6398a226c44d08be1ab2b1ac75d076e58d4b20c4f72c7558fe3c08552ac7b41a485f81791cd558ee20f858aac7354ac05556378ffa237ab1ad4530c2958ce0139218ac630384058562f8d221a7c231562d8da648bab05d6052c160f0a938c02724e158ae0158118915754aca4844bd80ba22ac25e562982ca417ab13d0b31f1a05dc82f56259f2e41a40bd8e6aac47013c1f1802eac4308ac104561fa4d6162ab0ec0e32b054d963258c849b531a8435286ab26c936966d48da50ff9586e3288c76ac3302540438468ac2f45fc7cb850922e9585627b858aac27043c5bf56118abe2d8ab07d4930c5148f691e92670ab1583616395f306c9522ea45867f23cd582eb02807b082607b431156098d6e0982b03c0270a0924263df84f712115816314948b03d9580e36486e708524b5c25295231112119a347c41f0d1e23ec95088cf1265580604380aeabff0aa4afec6cb0e2557ee1bd8b9a97ef2fdc04f8ac0abf30a5438a55f78d721d5c308521189be4842a72c2410dc21f04a7255f5847a4bbaaf9c025005205b299ec41f2679515614b823d28aa0982a80c6b10c965404af555f1a5de57be4218928abdb1edc2f587149977138c65d55eb8c963402af4c2b7277149e615b9278abcf1d7c43d88791986216c308879905a530fe61f820cab7f08dcadf4569829215a26e2c6731b8950fe301943e8003010c000400387ee000a2a6c3fd0a9954ce1f99532a1ab1cfc86a52f78f8a4bda1d3c04f074d47563e091d4801b052400653ab8eb24eaa435c06b10d5219e3bd8866a60b1d74982532980f24ca2431c04b10c553ee06694fa99bb051c66e550581b65412256c4190959078e11c81e2836716740d953d78faa4f5aaf2c4110afd24ae06a892aab8b0544ae255638466558aaddc40d2b7500461198010aa8f052caa3528b8bbe4a2a005c2330015558611c9560aa4f104ca93555f845a557a6abc6931aad071619a81c492631b7c49854598d8a5162a0ec787283951860619460a86708bca1949158f062452480c7c11201548e0429522abc7054c1cd40ad81b602b2444c4071111578620894c6a7671db49d95381880e4e021e7c695079d4c0e0e59302a49b))) (q (ReplayFast.packedGroup 6 0x1ba4a3657f386ce5fca9e2c8cf11464f12bf9c76d17ca5fcc3b6874d2fee2c8abfcc1fb174d5fde1b6837d26fa1b0456957f58fa60b52bf9c76d0ed631fabf8d31109015aa694f96a8afdf222c95357ed9116248c84b57eb85525fa6334871484ab09542204c15a406233c44d841f076e1aec60a9304afcf027c64357e5a406514c97353f78b464fdabf1c40b07d55f86046816aafbf008c096554f882e553abeec33b0f061ecaa65d6df021e13dca6540a3814603aabedc1d70fd95f6611497d783a2495abeac26f29255f4e8c6888923115f46098812b0f0220a2be7c6c72f9b1d8c3e757cb8f5614cc3a557c984e656d2be3c15302255f161648364af8702bc05896012c62508c0118071022e589ab4bd2a7076e5a5a8fbc09f0d8647dabe0c4f717b15efe0118071022d5c8696281df2e42248abdec0d51cc55eee0b3841f2d5a16242e58180a943059c2d094a0af631b24bd848fb883e23eabdcc7ed2926190ab91c6bd2e455b261ff96c8ac1b0934b06400d844a0032435c06310d54b9e3ae92e6addb1b24b7652a78eba4a9a0dac6bd0369078e20c81e2ab2f1d6cacb5515806a5452bdac6490c9a190464257ad80e61a026b5c6bd036a077c6b556778d921c3a967c64d18f5473e96790ee85fb0ae417e8d7286b359dc8e783590ea6300c35f90972f6a2472b7bc5fb2f59473eb3b8c6b06de5bdc5b648bd8b6222f2274c41509d1242e27b93ed212e1a0c342890b119a473abdbcc6128b2318a1acd6f706b15ed627693b8adef0decb7b57b38f8223fa9a4c4dd08d211b414e842b2aba51c252bd3490f3d0d66b3b8b6d06b20b543e98a5706de31aabd8c4dd0e250d661ac87532cee5eba8efc37b23bd5ebe94e836d159959de3a9877709ee59da1acd7a70eee0ae41bd835918d55eb639692a127711a2e46688d312164a84345835694af1ddc15c836f14ae0d62bd5c4cb09494a76360929caf530a5413057a78ed64de2bd2c59f02ce4fd2bd1c36f16d95e8627b84f518955e7e36696e2af3b196c31248fd883a23f29dcc2b906f64ee2bcdc37915d95e6643c8356af2f2324b6f567786f659da6b9c2b91ae55e561208350aeff1e14bbf579380560452bc8c39f07895e3e37384a8a73b1b9c9ce578d85525e2e3658daeaf132c9c8ed435982ce1f043a984f706b112b611c84acaf0f16cc2f65785a0e61e6c83257838d8e36babc0c1672c755dfe1f28558a50b1b9c942567582ce59d2baac34f06e95bdeb7b875305725d52bbec6970d3e1c3a9d0d3a110f95dee0398071069957062f895c10be55de626e871483cf17f40f38d00aeef13742f953ef8b664fba61ec29718795dd60a5812eaee708f414b8260aee302d49e2576f82ca5902bb6c241013e0a5c1a887f32c115d16214974486b359ac1ac540d8ea65032bb5c24124115cb611e829704bd2f6e27695e8954b2a945ed559f8dce567aa2bc75328ad240600e8900acef0ae43df81692e5a0d66b3b8358aed303f40995209a4120d4294ed20925395cce3729732ae43216c169571ba7e60594b8d891c85ab5c8416a8ba4859f0b3c485566d8ea659b2480c063022d0b56480836b05a951261bf8b209b4b01c41584909a4ea13dc2c5868912110b563bb89010ea6317c3df84f70b2a0d9c5ba8327056a043c16a885728923694a5f8cdea81b0c9ca065767821e3f12bb2c369159d5d8e19382b5021e503ea0792beaec305640e1540fa81e248a480d721174a317c5f084f705721ddc3a9816712021a242c5975b2cd5240627b82b90f822402322d1e72aaa1912480c90b10f2059c4808b2090cb043cba342fd83f621e443282fcaebf0944baec02902d54d1608787fd2689576e36387692bb54fb6491891d121623249f6575b86f22c82942c4cb25095d664148132890747743f4848306a14b2e48092cb1a015cce3629732a7a71e343e893d2aeaf0904b9854cf8dce1c4a1acd4cf06b14d1642b82d4a513047c2d6816525124d142c35755864e501aba4c22d04195cb61bd82b902d259aa12cc25504b223eab90d72106d62f8462f97490f7e5cb45ba575386fa57a2ba8c2a909ad5d3e2af85ad211d5d360a981c2ac07132cb01565f847e1adcb2f570783965c1a682c6b1052e06d468292eead9f1e1cb67574b856e0b62ba4c36f2e415d1e0ef81b511cb239416c4aa5954a1fac5db57458dce132cb6a888908c5535e15b823f03be0d5ca6b82d8ae87027c1db86bd1986226c41f92a70886098432495f9896257e2a6fd4df030535de3ba8d76ae83024c0b54d778ea613d42af87fd1aed579e35e95e68b0b143c97f8584abcf0adc93c81df2bcd515e1db9457254d5cfe9188008ae7b0d5cb9dc4ed11bd5ce615d8333062d59ce0b487c1124259ac43c96730b195cde2588480ae435c8463a5735a4d6592ab99c65b0e1d5cc6371841d11ed5cbe0db8398ae574a6c9f95721ae425cac1c08be0ae570ddc3a98c5f164209048e55729ad6e233a8e5c169239621f495088d112525ca2b5bc4232d6d5c863de87530b2a5cac62f8be109ee0b041b48367159e2dd49f9810f1246247449388af10b6207c287879b0abe1e4416d8c4d0f125c84a5f83911f1a095c0b28182ae5b13dc3a982b711fe043c3c887930a1e5a7c16a572b98be059c1a7859502de41d41be8b20ae53425c342961491ff13dc0878753056e) (q (ReplayFast.packedGroup 6 0x60c04c809d02fe248c457892519861d6435f83b72fda4b9c9c48515043e10140ec84f909f6051c90b58418daa48bac1fc3b71f5516363468262884b10942c653db81e64f6aab8c04f2ae14e8604f93a11221534e11094d2973b08845ce520fa41e06c2c1ec59f0b0d502615b9408ad1b053c629520dad1a4832c1dc41f0b1160e621484c909510a36370828ca7fb4ff495f53458f7e13dc3b09344aa3b54741ea583783123c62c1ad421073158ee48e88c92c7560be15b810f305b537c1ab5829856e1d6c904581f89da35cac0ec2052b9d0bf63bd82fca72f13dc9cb53ad82ce4eb2221c5af0b1110ee22186850875604e30186010cf95ab635f96acb0032494bfdccc3036933ee360823f10fa249c0b390970e3e0d5a146c3791ae607ec67d828cafe708cc0f757ab858e09341b25757aa5602a2b94ce6902f242e2b80c75b27e6043c491885b05b54e8e9d192c4aba3077c6aa4f5f9ebe3d841438e98a91b1d8408782d8a78b1afc95f53ab810e00ba94bc2e7007a00ec17652778bf6600293ac4292f551db63e0876ca40b05a49fc88ab8e56161a3b6c5af02d2108cc06887b119e1dae490872b0b190f760b48423240a208c93a91dd0b1a1cac94b42e786ce0f743b58c452ff61f4462082e717f21f4c61a8b0f11563064bf986b90bf61d345e48c310dc6108c93b42e786ce0f745e483dd0ed63114bf986b90e9a425c493881f05ce06dc0b18181013e1db2173c3dd05ce1db61b68ac285cf1dac1ee8c452fe61ae43a69097123a13b4492883f047e098414a82e707320ddcbff47678f7a5ca21eec76d0ece0f741b38bbd305a5fca1eec74d2fe60f743b393598d725fb23b6c7670eda1d34bf9836726b14e1e372948ca6b31ae49ac8bd92fe22f029acd7f716365fc45835225816a5abc2d793c4915310341f4476daff61d9c3e982d50fa25fcc35c874d11560d9c5f597f716511d9e3b58c6b0ed62cb43b58165115230a41ee97fb2fe61db43b39359244a330c9538c1306ce2fbc0b7837d220221f446893f527ee16742d682d5300631649f78c8b0cee0a5c83c838720c548969ac876b10f648929bdc36917dd4d663b5983291531dac59697f318d6108c97688a9119e60cc9a3c5fb303d4c3e0de85d6a44b0d9c8808beea3031f04bab517382c60df41208354a20308f40b19812a17707341284cc182c60d5a454d6af18d51e3e1b3816e8a571a84364808901525742292c269292111f604b880887bb5c049bd847d0c925fecbf9876d0ed61d3439785250a561b9466096b50c8260bc1e688892ce21f4c3c787990f2e30d41ee834106da48c44548c2d0ade45cc3069100915350ec2d69347261d0f7651183dd18320f6cc1443dd88de16bc1ee84e309ca22a491285e30bd646021eec71708160f742df98109153138c2728cbb255a489410183990e4b0d9c1c1452b8d7219346068c3b09ee0edc3cb93870a151496bf997fb0c9a318c9bd97f308fa5fec2fd876d0e9a1cbcc17872518620d9c5ec835917422c6c29293591839149651d83b70dca19243208889079a5ad456b83db09a65e84625855f0eea14949d58799115a1c5445492ad066614ac0df819321755fd61b38bd8af6b1aac231537b8e4a19249bd981d2e015cd61b68ad8ae035fecbf98655165211f463386b90e9a0d9c5f59097123a13b4989545788465cd29bdc47d2fe65fec32686550c9232046318c3b26f6515cb578c22a8af5fccbfd864d0caa32043249284a6f71ae43de85fb119e4a141b68c2315aa5c0459253059dd61784798489f975a0d645f5472588fa5fecbfa87d3186911fe5f78359176111f6bfd876b188a11fcc1082d50e5e5fccbda83cd0caa322c3268c850dca1924635872518521684b6f8423260a233cc1788a30d921c34258847d0dc62cb2392cad7250a3164609859f26f511fe3b597fb2fe6195464586490c9a3214622847f0e2a0a54372983515ba1d3459686551916193464286e50c9251c460986bb0e4a239c44e889f25291c9611e86551916193464286e50c9251c46098725116220fc13053e1912624ba44fc41f18d51c961db8725113e30a456b93e118b1227e11e86bb0bf61074b98889725291c96392945688ff1dacbfd97f30caa322c26e8c1309a630a462286bb09625b143b58b2d0dc6107439797fb2fe65ed41e68897113e02d423f58358d961c32bdac64d0caa322c64286e52f6960ce1b68adcb06316a460e582f86ce2ef4bf9876b182660b635c874d2fee2c12c15c1bb013a0602c14c4d30e2d609e37384a4b04b098c066825cb0470874afb58218ac20b52c0fc6bd24d160763729470b0370f7c2525819a33a065479a5817837a0612a12c55d2849605611f88e0b0270df41aa580b8b463052bfec36d15b55fee3b397fb0ece2cacbf997fd301522aeba884dd0d921db439987310dce34ec26b82af1b52222445596ecb02316642f642558d1a0952b38c3b70d7259c484b580faefe0f949cf941d02524a0247ec3b711f9603612096b6b0030edc35d9800b0171dac3b38c8cb01312a4ace84d6b00f19f438a580589ee0edc2895803aea2580ac00c4b311f95ffe0b18354905f20bc43757fd86fa1ae43a6937cae535ca4b5757f1a6625abab24d7f12c914c3e2d6930eaff70d9c5f657f786fa4df2bf6d7ed254d4a6e9f98163253547662ce91d8a8db) (ReplayFast.packedGroup 6 0x35eea7882ec9abf3664673c2971659328e167800f0c02180c19d83330cee47ec6738b8317020dc454b94af1ac21ccc1c894b91b321f5c12b8b7519464de4ae14ce7801e0cec8fd86030c0219dc1998339066e0b3c39d8747070a0e446be94b919ce0dc453993d31bce48442cc4ce7870a36fc1c98d4d295e358430086930e66357c3e78d7b19ce05dc0be8d2d2b5e328a6bdd52d031634b26afcc7f03be2b72672c7d117d9335e6c48ce51b5a357c6ca8d7b1942050416880cd2a2918c63bc86308bf31eec8fd42cfa8664954a218de32992371c007873b0e8e180430187330f664d6c20c8317122a19ec98382330e761ccc3d986b30e8e53c417682cf19ae3604c2386fb1b3e17946d342cf8e8e1ccca7882ed0e761ecc3ab94ed0f7a17e43018be717c22d0c5e4856d021e2f3484b8cd10ef213d41678922a9db1d1c39994f105da0ddc3ab87c70e761a943498163295657a41ba84ed05020adc4b082d1199a23ae07d88eaa9575fdc57654338faa003a92ac6011bc6371ca21800f0d664d6c61c89150eb22f94bfb8b229bc7371c39987ba9bbf181c302817702fa34b4651808701f600e40174dc7a88649543e3800f05de1804301867723f64f4c6d88de30fa2371c6a685e71bcd371e5368a690c0231f48fd86a30d26181c0a28de72bc2310c2f28dc729da0edc6ef94b91822034c2339253286608746b05443801e1804301833b066619dc8fd9442a4ab003c30086030ab661c492a833b066661b2a21d4bf30d54956a2192550ab661c43e386010c0e531c03d81f130d1510e92a855b0e8e1804303873317d2510ca7894c705da01ec1b681eea887180c300867730e2003c30394432956368c5958d99052e5ff292ac00f0fa2586c2ad98710e6661cc92a836717da058c0b78d2cb0e7586c2ad86010c062fa433b586f86da5fcab0dc00f0c02586cc37833b30e561be300961b0ab661c4007873330de47e4a64925530e71f4463e586f8c022de4301855b0e761ccc61c810f19ce1ecc33b561b8ab661c4b0d986ea9935324a21561b8e761d1c300860703ae5334a5781f3249257dc6e38369062e237cb0d837709da2d845e48917161d61c600787330c9249548fd561b8a12339c8fc811b297e586ac37c55b0f8e003c300860330d20cecc36d4bf0cee61ae67387d130b161a6007873b0c02180c39987b30cee6134b34d4c123f2046cb0dd44300ee49eaa7fc7d1188553a62338598a99308b493d54b78c02180c8fec07500e619ea454c6030c0a22a28fdc60323f619543258c82a3f71804301961b18f916ae6168c190b5630c26e9c6010c0e09bc694c22f03dd340ea5b8ca29993077c56c4cc5856e1d7c11f81df25de47ec16947b58f661064983400f8c06320439d869b0d461d1c30086050e661ed433b94a7067633241c08b2917d64d6c3d9831b083219ec0398d03001e04a462a955b07de3094254928b095d003e34d86a3025a003ca8b856d095e31c461280b50b523312681c0b926be008c09695170ada31c463385a302d234a2664c6030c021ed433b833b0e761d1c9ad83168f6b180463d8a6114ca180c64087b506420cec199986907223224a578b7f0ee61d443268d6103ba36640ef80d115b20da41b88beb19160adc35c9097281e2494491810b1986238c96c860f07fa1e7a3dad86b0c0231ec530860319021cec30387330f6a59a403a807b08161054664838716520824a7487b1191219346d88d4d1ba6377c6cc8145299247f4681846f01793326c35860118f6299c531860319021cec3a3873306321eec644864d1a9a33246df47b58e761ccc3da8da3191133260ca818b199234b407d94feacd359a493d96690c0231ec5338a630c06320439d869b0d461d1c399831706360e041c3815116522fac3d8807d191219346cc8d0301ba058c69695252a524ce429e84a4acd361ac3008c7b0c06320439d87470e6601ccc368381070e2ca45f587b10dc2090464487730c9a35346cc96690636340c9af80b91a5a008c0c695171bd159a61bb81f7061e18c468588ed030e59a2c36d86b0e761d1c18b8229073161ae3008c7b0c06320439d86a50e8e1ccc0db986907120e5418b935b0f6232243268dbf24f601cc5948cbd26be0d941be8beaa6b71cec30086030e6619dc116935b0cf561a63008c7b0c06320419d8677191219341c98d4c997b33246df82891b310fbe301860508de02d41e883ef1979340e6818d7eb0cf1ba41f295ceaa3b54741dd5865aa7a618e20a84eeb0c3612c6395613ac263102682c23d1a09617e5358a730fa62912c2ec71330b7105cc0958599702043c6215857b0ae17542e991bab0af43ac2e790e4b08f611c61a585597022de43268b7ab0a72e0c0878c44b0a31a64350870eb09f31046218655187161365c187d117014f5e33f81e3082e17d29e9d3d327ae31ca9e9d84b27a61f5c64553d7a7ae3232c25c2d51869515e2fe86df28ad4ac620a92b0b0933e948cb8509230d211604b8182907720ec4224819903205fac23c10f16e956de016820507d1479634895b68743104c1d042c385864792c22c6730cea01f28dbd1bf1e6a11d48db584389920f5a948c6e7009e01242149290a9971d84a6553278ec64c9aa5ac33b0f064d74a5a56bd8cbe5af2955d2ab0f6d48f635c876518f513ee39f923c89f3043c9e28927103e))))) (q (q (q (ReplayFast.packedGroup 6 0x3346bcd8b42915322a46688d0c9a2f30ec0fd8b9a915316ac3398ca10f5a180c00786070472082c34d86930e2636bc4548d17001e180c02589c114ba264ca6181fb145e35d4679851d1add345e2d583430ce6328434d86930e261394301800f0c0e08e41059235240226fc52d8991144607ecb618cd299a31804301841729cd32862d587ad0c06003c3038239041618041c28343069653346af8d17082e4d2c69c8ca11aae36dc2e983931a7932863008b231322264c650807d01ce33426abc6010c06105c9a5870b0f5a0a141c98d569a73180c2d587ad001e181c11c820b072634e26afc00f0c02180c6378c6d16422e945ba81fb1ad2353c1bc81df2eca2f826abcd350ba6363a69ccd750ba634ca68bc5ab0f5a0e4c6a24cd19aba174c6984ca195da264c0ef947f1aae2a1a2d5c6030c0219dc11c8d5e814b2e445fc8c1106b22ef2007c00f1b8e029411c8d88814b003c05287331b8e1a4c3e7873b0d3653246d387130b56616ca0292db090a328466895b1073132860078693014a1ccc3e7869b1b4e371c38985ab30b65014242873b29924b6c20b94fd0c0e0dc4300836f03e62a5c4d68b7510c6611407181bd199d16ae00780a506de371ca6491f91b4e181c1b8860103e60dac39d8747045a0c5c1c48cd1152e2bb45a1910102c621f440f85ab16ea06f46cf81808b570294007873306de1d1c39d8dc7045a0c5c6688371152e01cc34d86931b4e1c4c20b94c7299247e43e7836b26f25e0c24285db01623284ac885aa99a3003c052838906de371ca6491f90c0e0dc430081f306d634e46ef8cd11a2e2f926efc00f014a0dbc6e394c923f2181c1b8860103e60dac5548d1782c605bc68b4cd186ee003c0528dc70c92181c1b8860106de07cc1b586bd19ba077c0da8afd19a223a411e817d1ba7210c1314dc78d361a4c3878d411b4d33760da973b24f1326e0708c99aa8248624bfccdd193205f464d850912fd32660be8c989b2b25c44ba984483cb0794666c17d02f23332650c6010c06027c6058bf9177a30345fa8c030d7a1f0411f816728ad16ae64c8ca11936323c28485aa9a5308dcc094cd78c02180c66b8ad299d718043038d28814b02946758239001e362619d8d5fb0b6343634d869307221c4a675cd5f0149333e6498d3504ae34c265ec1b5164532ae6758cab031e34320f2ce3f199d0296a7e800f0e761d1c05281e5071232f20f2c73b0e8e07941c78316997b0c6418b814d0d36180434986030e261c3c20b80e7045a371433e40a5997a029412982cd001e369c1ba8381073132f66e3800f0e8e1ccc65e82ed1bbe0e1c6ca94f1299136062e68c1e997b029412994fd1b12003c39d86a50e8e26b41ba838125260c6418b80fb24de02340f28aed24f608b465e41e58c06181c6e940a5814a07943008d8115a62a5c35c875706ce2aa46ef837726fa2a1a6efc603001e1cec3a386071bbd36061b68369168618045bc87570d7252aa0f2d833170502966e38d89001e1a6c3528693059a379c0528bef15ba0aa41408d95299247e469c95ff165a36046ab816309a61374a228c2903ca02d46554de7859a1cec3a386030c0e0e0418c831723f253046f1c22d04110296007873b0e8e180c30380a506ee377e18b83991ba70ab410440a59b8e003c34d8dd305523654aff80a51bbd33666aa8d9b05a233626efcafd059a003ca6491f91a7206f4af48b212542137449493c51609029635286931b8e003c15482810eb6362430080a517ca1ae46f184591bbd378e3008be50d721d6c166800f1bce53248fc8d39037a2f8426e8ddf977a5fb45e440a58d4a1a4c6e3800f05520a0401c94fd1b12180430186070c0a245c120887b25424a7c4948ddf18ee4f146058459014a132c6f3802f184253240948931189d377e35c98289ba70b341ba4dc7801e18043038dc7045e0aa40f744438846110a6e3cdc7001e1a6c3498d95046661726e3c6010c0e1ccc3dd986f299936b611080d10541367e3528693012e0a0469a8d311a72095c54b4d879aa218346c34d6d9a9e18346b64d899b12367c0078da78e761d1c156927b070e0c5a6cfc649001e365634d86930e1d36263248d5f801e350634d86932575335e56d864d15a917e661d864d18850b3e6a08d30801f1ccc00782cf0c9217e2651d36518fd0b3e65186010c0e357c1668cd7059e0dc40f99668859f328c66b8d5f059a1cec3a38601059e0c6418b924923f25302167c2cf19ae328c0078733070e1eeca5c8c8d27a6368c6bdc5e51bcd335e6af8ca3059e003c177873b0e8e18043018677299235ec18b8915296e529c30186010cee1cec3998389070e1ecc20c867b04221cec39987b3059a5334301860523f234e46c4856d2ab604b4a92802319ae2fbcc2981631999335e34d86a30d261ccc1b887cf243217942ec8cd7094a306a6c4c6011b020dc40de8c6d164234145674d81837a31d26bdcca326b5357e6af8d81194653243a386010c0e1ccc1b697f31af5360665194c90c06180433b82cf001e1cec3a38b8306e20dac54b8b43296a4d6c11f831729e20e245769101052e21ec66a8d35107e05f4b044d5f994653f439d87471abe0dbc6c08395070e353418c8ddf29f136066af837106de2a5c0078d991afb0a5c5764d5f859e003c5c1836d15ba357c651873b0e8e1ccc1c38dd30632) (ReplayFast.packedGroup 6 0x2ec43da82a9153e08f414a8603175618045d385ab0e761ccc0ef92ef107a222cafb97230c9232523dac3ef0b561ed466c4cfd801e180c5d58601174e16ac39d87330c92193464ac7b1175d0fbe0078601174e1d441bb85ab0e761a6c35186930c0a1ccc1cc8aef07de1ec43d986491a7a1c4c5d686b119fa2ec43ab87d5174a179c5cd955d08c6325267ec00f0c0233f45d34d3d8b561cec39987b302b61ec4324800f137e27043008ba701ce17acc228ba5175a1f545d88cfd86e20dbc54f8d0516690fbe3a883770c06003c57785ab07322eac34d8693175e33f43878713082e616c0738077046634f46a08d0d17621f4c5d28daf24762e5405e959107de2e7a6a0cd530f36357269ec5eb0b0533f60078603175618045d38baf0c9a1d441bb85ab07322eb433b87d7297234f46d14c95afda2e423a8c00f0c0232545d385ab0e761ccc3a887b10c9233f41b8836f06d62a7c59a8cdd171533f664a8cfd0ea216ac39d87330f661ec40078603175618045d3869b0d262ec435c87571a9a1c4c6a08b9128ca35526a0c00f0e761ccc2d587b10c022e9c5d887570d7219246a04d558c92270426584e1172a37144988573173d35360078601192a2e9c3ab86b90ea21cec39985ab0f621ecc324860317561a6c35186930c0a2eb46a687d5174a15b45cd955d173e556cbf68b9108c6176484b84a5124a5a745ca4d4d801e35346a8c7d5174935360078601174e1d5c35c86490c062eac34986050ada17945cd955d173e556cbf68b91245e37341e88b949a7b17ac5d24751801e32545d7875119b234f45d84751801e180464a8ba7175e1d443018bab0c9a33f434d86931a9a1c4a686c00f0c0234345d34d4d9a7a2ec435c87d3174a13745c88d41afda2e6a69ec00f0c0232545d3837106de0dac54f8b352bce2e2a686c37106de2a7c0ef8b3499fb32542d5800f070e33f46868bae99fb32541ca83871a7a003c4df89c10b561cec39987b10f661ed43858237055e36cc4eb85d5174933660078baf0fa22eb264ac5ab192a336467e8387165634366cd87991a1933f60078cd91a8232542d5873b0e66264c4c883871b3635a43d887b505f219cc95692db19f91ed639d86010c061ccc3da87b09a83180c3038229041533be94b89ac995f33bc0cd8cae9a531acca094cd999b232543008b23165a1ae4694836d06d22bb457e8d33abd24a8449492be9a53325466c8b2d0c022c8c35c8757150e34cc6948aec9a6732545438cd9165a18045918757265e2494661869b0d2606d43248b258e1e2c92698c4ed12c134a61b38afd057208fc9044cd986de336268acb2303be2a1a66cccd90b5634546cd4cd9992a2bb430383710c0207cc68a85ab001e180c66c91f919fa0be41078d689a2b0dac6a04d138c06181c688c22d0415340e634816917d90a9e1b885ab0e761ccc15482a7165a2ca43ea87d116422cac4eb87b299ab077c6a94cb38c921ec264ac6030c0e003c1078cd5192a32cc6b44cd38f362b6a659c00f06be0e246898d3302ee334c9ed818719e532566818cd50c02180c30381fb18ee34a41af836706d20e245bd81f315aa077c6a88d311a220a1c0bc8cb32a463252681ccd51a0607ec1c38d289a07180c303800f041e345266accd50c06181c007820f1a0635a46a0c00f070534a6301860118ee181c1b3836916f62b540f995d099ab335415c86032f2a21ec94f8d011a5235046424d2986e20dbc6944d418c06180463b824105721d5c35c92089a5318043018c7715aa33745bd4d0d9b3636fc3cd8d29083236da66ac6030c0e003c10785ab0e761a6c34987330c921ec4686870f19aa34561c38d6899ab1cec39985ab0c921ec400786031a2a0d6466a4d3986f2340e5f381fb15f911fe23f8c4499b72b5454f81fb150d16ae681800f19b616ac30086030c0e35041c895e11a9a34345928349068607c469c86f71b0e358cbfc8c769a73003c30086031a713536681800f19b60e141c983910b5635046bf8d991a9a36fc1428aef16520beca5c8d0b251637a42e68d7b164134e66408c7b175a07ec6b64b258c02180c5928b290c962c8a68acc83175e07ec5954d039a7216ac399873b0f5e3454686800f0b561a943a38393070a0d9c1b48d4d06ca5deca5f95831a05350e62294ff188134e62d587330e761ebc68a8d0d001e336c6bf8391070a36646df82851a6b2bbc1bd8afc9a2b16ac6a04d0da3f618043018c89259e320266dc6030c0e525266ac6010c0617e461c4ca1938229740fd899292ff0b94a5f42cf859e3532454c75d26b116ae300860311524d2c20b85ab001e181c11c820b068653341c8838512fe356c6a88d4f1aaa1bec1428b2892ff0e44301800f0c0e08e410585ab0f5a1804454934b082e32841c98343299a4d9ca5d94b7294e23e44bf836902363354b098c81175a53bc5944cd586e2356466a843502de343410d86fb1bae350c6e58dc119b603440a385092a6533562cc85f692ff16ac3d686010c0622a49a5841719420e4c2fb8385297652dc11c94a711f20d0c35186a50e8e1a4c664897f06ea0d94ac194e892ff0e4c1c885ab0686180430188a92696105ca5d94b70472529c47c8ca10b821eb43c687330f8e4de4a5f80b10fb624b44608d150df633544bf8d349a2b350c4bf8cda9a1b335469a81771a29332663d8cc916fd)) (q (ReplayFast.packedGroup 6 0x3da26e2c17d02ee38ba6e0c241051924e6120823f1271158608785611f7d114e1b7845306e225c2696cd2d1e3e3c842398f1c9b7f12d4b24468f8f7e1a3a6dbc6c70e2536ce211926b2dbd36c67c38e5d02fa42aa6d3c6d508cd368e1688e689b3f57bcbb94d9b821e59b26ccc6e52d79363e362803d007e5e726c4c2b51ab1361e1db8d6e9aff1d946ba48658ec21af44324d7b85ce0d0c3d84d75807a00fc367862892bf00f401f895e9adf4b1465891d69adb1b0c94a4d69813e043c70a4d67876e077c8884d6580864cb26b1d4ad23ad35861f2867c9abf1b143144d5d8faa29ca6acc5fb2599355e7b48e4902f641026a9d2990d1a4812684c6bf2679341e0d1819b1fe133be776819f1d5d299681d94111fc9292e2d3946886a70d4c2c349f79ed65b1c82149f3a1ae5a6c7b5445394465b0c2298a53135a1d8451d896706d6279a4b3c16729ad257e3b293b08f731ee487844a18d8a128231fc1451f2909f6159827c89d71d7498e44a18fa2298a229c7692f3d101e15d8333252d0ebe2b6940484fb0adc6774007873a017444a800707a502460228041075e4004760809104fa389c27584070d921b3c918867b1ff240cc204900904ae259c4af8d530c1a40a422990208813036cb47440781220ebc20386c5094210248148045200213ac04884070d8a48c47fc827d1c4e10dc4a489f304ae1834804870720651026022900109d6024420386c524623fe413e8e27075e102438487052f224024819902104ae18344af440780823b041d78407205203746ab4407880e40cc6a9863e880f101c275827d1c4e02440208ec1008a400411686170c3240847fc84371292095c80480db056118fe275827d1c4e259c04f89f6880f13ac13e8e27008a40041d792310cf63fe48198d53149627dc30684072f224082275c27d1c4e02440229001075e1b5436586d10cf640cc2758409080e40a46a989f689d7024436886cb0daa010476083af2f22408431f902901ba13aa31fc3af008a400404886cb0da219ec81986d504fa389c6a9843713ed09f604880411d82011480083af288a123c8148a650daa09f436586d11ff219ec8198d530c7e292a33dc22d081a18f433d4a658082548c76044078812101c814843720411c461b4816a8c7f1834250d0210933101cbc8409180823b0425080dd2052035c71380db201201cc0229001075e024492b820d2606074431f863d1ff20a04819871104ae354c4b3409194ca010476084a100e601d40229001075e342468384992b6e08249198091017d29960208ec10942036c06e902900e6011480083af0d420744104863d20661c446a98a6489430104760804520020ebc6848d071ab212846e74d539aa61be48044d5b80f60f6c1044d598176009c012808f012248ccb5883e89aa71bac0208ec1008a40041d78d091a0e036c11482b11ab2354c1238045200201047608d071a120ebc6ac863f25f2123c37a90289ab31bac022900100823b0411480db05620ebc36a86f52052355e20484eb891e13aa6aac0dd0812123ca8683e89aa71264a82863f25f1353e143829a9a9b1be420193349a830324ab94d3da85a0b9ca9f4d3984d24e920f3c77b03cd34b669691a908ea4692696c47b08ee4682692c73b0e8a155420494c29a2b0e741e94d13847223e2670cd2502ee3382686c75f2e8d342e69681871a1533f637b8799191133e637a94b899e7173c6394ceb829a070a66cc7971911335e27a851299ab05346294605809603ec3024cd181ce56b2659c04b009e1552657c0df0385329eb42921883fb04ec17c81fd065e20de41b886e992b1164ae14b258d26528a417c36f0b291ed606c81c28acb1594c1085668ea30dac0b746058c0e181401c93aa8b570cb441781e083fb085c17c81fc87df32bc0c38189194d003e3a883ef001e0a9e1bd837f15f9003e1f787510c020da41bf800f164a2c8a007c607054e18040f983ef0ea216ac00786490f6a34545764b25964a1d441f7837f06d20a9c64a8aed07de1d44592837f064e2caa64ac607054e18040f985ab0c06354c6d8985503be335a592c75107de0dfc1538aed0ea20fbc1bf8607054e18041b481f30b56003c5928d150f692c962d5873b0e6632ca153c6030c0e003c10785ab0e8e4a5c1f787510d361804349836719aa325417a82f319e6012c1538cd106da5fcc5924cd187de0dfc3a842a783ae33441f787510c02180c1178ceb05520a9c1bc8bef17ce2f945f587572a01325666a875106ce180c303800f041e16ac3a3929707de359c69c8ca1192a08bc1538cea992b180c3a8836707de181c007820f0b56359c69c869b0d263364592cb25192933663038cd50c0261ba66ac7510c06181c007820f0b561d1c1f7873305da33546b382fb29e233e266ac7330b561d1c17686030c0e003c10783ef0ea20bd417994f119e533461b7875107de0dac66a837906e216ac00786010c06181c0f9820f19a234546a982f31a9d33561b883ef0ea2003c30086030c0e2f945548cd505e60dbc0f98b4303be083c6a74cd586e20dbc554860117ca16ac30381f319aa2d0a64acdb105e635fa3dacd531ac20bcc6898d4e87df003c3008ba70f6a0dc454f86bd19fa0fbc14a836f06d6343459a8b8b036a08fc6b247b5801e1ed459a83671716003c3a8837d15dd1ed60078aef07de) (q (ReplayFast.packedGroup 6 0xa8e00982a2a403004c970433f80260cfa4ebc01313ad261e0098986998f004c66351fb80264aa28ecc0132549472e00992aca353004c94051a5802649ca8d0c013243d00be009802e80fb004c03e51878e7e1eca003c3f3000d10ce04a8432a29f08349df822d0f6d42863a2873d0e821cd4bac50258026105495150218eba59c2800c7812f95242e3de890a9b971b746e54fb78f7e4e5a6a7c0c71a9d259e3af89668f3f0adc3cf41fd842e07f227dc74909f50f761be83dc9e431d64bf842558d0e095278fc75b2e413be63ac92fc9d371d64bfb4d8f8efa363a686c6bd1a1935d63738d749abb1aa46ae4e578e82210a6a0c0411a8133e62588cf89c931d74c024e3f8d765a5a17ec37905f934c63b08d309c531aecb1a4d1587e63452034c40b00d1386e06d80b88427084cabb442589fe1092700c58f2c5937a616296d89bcf0b9c9d4476f85ce1dba048c04301210046173801082ab05540ab87b69bbf1d74ba14dd786fa59ca6e6c7c12cbd372e35b94549b531ef4acb4da1843654526cfc6c92691363e27e92889aff1efc9f64d7588525b526b9c6c92e8935ae3ac91ca9abb1a646d447e5a98e1f926acc78528d934f63af8d6a9a630adca034d178ec2501a662c75f29ad29ce3df96b68ddb1efc3764003827a000a535c0372a65298e0098419046e4b1a52dc2eb2fa9294e1829354948b1d849a94a3b886e38e2516c1891d7d288e3ea8a76941f0edc8d349ff832a069c7f549e78e5e1cd42aa49df9c9643944edc43721ad274e00f80650cd201ac38a826f03d927168128475205126fe0ca81911d8126d6264932107ae205414e449ba406514c95342ed8946126c356414f85ce0bb207fc539278102ce0a780ff016604ac098854b10512646936897d894656724b8c6631b4125ae009920092cb004caa7496182820b44195495f84360a14abb495d8062030c3f3433d867a50f24a2c23d052e243441d826092831e242dd854e927301d4039867e920700249ff831891e30e443db48759f4e3a840d48f40908f00cc0188e009087055c69e462785120a1c898451f9e0a3be41428f168a2b1adc11e829704b90bfe61c81df0ebe1af415b823f05fe06d4ba3850d91be23a4276884306ae05ec13142ff85fe30e462292c5094308fc15b81df0ebe1af44928923123a20fc42d84ed04c60b640bd835685ff192461c82ff1886613c2fc86c70dca1c3c14a879919890bfe324823f056e1f0461c81df0d7a1d8c3dd8b9b09421dc43c0877f185a30ec5878d7306f2345c370887b10f20bfc94f8d590a3e18d2250c2b712c2607c5874453818e03346fc4449827a04ec8bf44079cfa58c48a7427d8ec6192432587af0efe2f9a037c5150e3a1432036c01300fa4abc11b87b080d71b1433495bc80d314f4a4c802b07d500fe8c88e77086e461a01ec7592662585201cc4812622592a00bc6610e19004e0098903080e005c4f382b9137d005e48189e700260db422980170eae1ae449c92091322004c20388f0802f240c00982e700d200e400b803d007e01b4035897d13a6101c2248d750c4e4ecc3629257136a27144a282b113b60a5c03789df0cba2f9c04f81fb1cad01be481806b007e004c4e9803d08921b144ed87d108a501ae009836d002601ac034803d007e01b4037827d08924ada13ec45304fa2574362896509421f444b544a18026101c4a082b9007a00fc17386270c92240c22987bd0cba21d213ec27d08a6294c2508a6a84fb264400982e7108e0d0c13e8a5311e235d436289ff2eda298a481c367002523fe76f828b2141238e7148e1b031e37b2229c45314e51e7e3ad976a8dfb1aac23340138026298c3cf8a0f11fe249451189031136114c53986b313221b7401e803f0fa229ac47189ff096a5b14529895f0eca25c431382970c921bf2471c45314e6004c53187d114d623fc492879f141e01ac034806d00de35fc95b88e3147526b614b95f491c717ec531845314e61acc3de8991084660349a388e313cd23fe4d6801314c6114c53986b3257d1e7e4d6845314e623fc4b892c513221e7c4f38a5b135923fe3cf89e7135a004c5318a2d148a23fc4ff8d3108a64f145394d319322296e48e84ed2ea523fe01c803f099210a46d3479f8026298c2298a7311fe1e7c3ea8a44945b114c6ae48ff93220a5c471c36912e11e7e2298a73132226b40358069007200fc036806f0f3e27fc264842906d2119c4b886cf047a4b14af892b68f3f004c53189ad08a629cc4c8836912e2367c9e24625832a069c7f0405f89fa162a01dd27903be34c2009c45300d601a401f806d00de26b4009862100be1b243658a7312e24adc4ff8d871445004e4d6845311fe0da40098a7314d626fc4b8943914461b04bb140139446264447f836912e208f4535845314e60e0416089ad00d601a401d8013007a01b403796c327e62494491891d198620fc94f88af11c62324b368a2d0172189452d8d8f256e077c9778f7305123a6a312c7891322114c539875b14d6005c01e803f00da18ac37087732e46082452983170d8a1894b7183210722192439a879f0c5e37342ad83cd1b5e153c50791d9147523fe4d684531b9629cc5358a5313ce1ef46c78a2314b61dcc47f8a3a9b9b114cc2f4dcb932226b44f3824108a629cc35c837d3051371e6e385cf0ba63d9a6e3cfb70baa) (ReplayFast.packedGroup 6 0xa4601880350d7e10f414889cf047e098c41f892527e6285a148c6bf006200d414882630b3f08fc11e897a852300c401b80331082207c44e8291087510f64a192a5126d0a462ea942882ab296416b89fd0522166c0aa43df8eb625a2148ca43134210f44e7415594b20b5c4fe871d06ea05542cf82910c6223a452f415594b2003c01880330eca1b4447288db23ce188c3dd921304f2396c64f8e151d2218b40aa8e812a72496c1ec83df2a69236e3688765006a19c446d94eb04f218a4a5e91130baa173c84e95672229239652c8031006a139c45e88db04f2444c2598a0904e61bec87e48db806200d401b8e530c3e39fa45ec6d10eca479c31187bb249a484c13c88b59d02396c3168e908e3b0dd452c803105521b2c38e859f0c4201ac33495d32a9a484c13c86e71cb63a44926862d1d011c7601880370d7618c4473888b113a248c21d92a3256612c4a678a0a8b3f167c4e846318a221aec95889a88b3f293c4d1843d8eb64f14b6b896885af00c401a803306e20dbc1b582d7087a167cbe797cd26d21abc472871d047e098c41e88411116207c44e8185116a18c44f648b5806e26848eb8a408c6300dc01886308e3b270c4e789d9052227422cfc7cd006200d401b8a1713da25444ce89c923ee1b0c11f888b2562476c50c8841113a236c21d91ef143612c445e8a04887b0dc401a8037087a270c4cb89430ec211048fb443d86e200d401b80330b3e1d8415b844105b2217c459806f1132206c01880370066061438e8959087a251a38ec0330062206c0c28035006e47dc2e989f08b3f00c401a80370066266449d89a123ee08fc45791db00de210440f889d030a10f62e8843a85af0dc43b187c3087a267c4ce82d7132d10f64c78031006a00cc21e859f0e3a286c4a889c90d6e08fc0b382632cf6060a38ec761088223349fb459f806200d44ab89cb142a28d435b823f0ec2098c220883c887b263c2fe89350b3e272c50a843d14521f0415b87610ee2291427a96948b3f1efc45a89c91426059c38e82b70b3e13f4b379236916b00c401a8037006613dc3b08513088222d441e88cd10c25b7c16c82b7138e4a544a1498f939e285c16b8a30926b1e0421e8935139e0b5c50b443d806a00dc01989571396285415b876105b2217442f8cc31166475c037843d146524d60188033126a25444e4823f02ce0adcc1649358f0200dc0078035006613dc3b084410a26233445a96df10c20b6416d82b3056e0ad4190874b138e26cc3d9852f2ba6600a148c291289e236e0188037259922f633488da90770614318c5d50875184e3c0856d25e1144601a80370d724a22220c03500664aa221ec55b25e10b5e018803302ce1c74957818285231ac430941f78eba489a0f4c44103d229c20f5c761143d07a653489dd03d229640fb8a510eca07ac65a8a2a83d71acc3b287bb137a07ac3bd85fd144213d414841eb856a263c4d5837f03f607ac4b7928110762432148c7590f7a00dc01987fd10ae22b416b931f0a2107de0f48a510c92296436c876503ee2834510829106761e0c3d9855b0ada28ac1e884f511790a464de8a0d0c92296436c898f016a0dfc0fd8d01052223cc14b87f112de0a4c120843c83ef192452c898f14421acc3ac81f70b3a28e495688b1115a20fc46484ed250247544b7843d86d227920fbc7590db21ef42fe8a3714561de427a89ef116222b441f929f09da1ff46808631056626f40fb833b08790b5e01a803306420d0c4d5875b05ad10f635992811a0225bc4de836d06d250f44d589e506ee245a12fc3d10b623c9a0f4ca590bfa1ef40188035006e294449a8a610cd207a450e8a4d12de28344c789fd0d8208f420e97311072225c12f95f9087928de3b2856d0f021ebc3d9866f0ce20cec1a58dd3009e28dc8d04dd38f0215b49694a4d8eca19a4bbc83c1239615dc94b4a37a4064d4250ec6692a3127e619087b693df1d6401b803319ad2776220895b14e1269e1a58349240648442fb4969806a00ccba5495b8d724a2c474c88b12464aca220c031006a00dc4ad8441149a0dbc1b889a706d625a48eb89dd0d7a23a411f8dd288831da41b7937906e2269c4fc8a1d088228da4adc035006e00cc1b8895b13de255c1b7836b133e28548fb89cb0ec2216cba549ef92b60dc44f7836f006200cc4ce836b190e059c4cb49ef888200c401b89510d8647b41b5889713922324276823f1265110620f8031006e1d8495688b1115a226c46484410d860dacb43894292b7566401a803313de0dbc1b5899913da270c15b92c691cb00d4019893b12b6250c3af82b711ca4ac2309c035006e192c30952cd897210ea963c4f70ec25a94b4f82d8a56300d401b875f0c294abe40d84f7115e5a9238ec71f0e3a00c401981670306534440b52ad89ee5a92954c8af10b65a9439582d8a54b00c4019816329be45ca951c031006e596a0f4c2a900d619a40f48715198e32ec94bc34b0f6d4a56b81825aa51700d401b92898eae1852940c031006a5cb2009c013256149ee0099844a4e7004cab842c380260b0a937c013301d1c5e0098716a4d7004c9ce52558026588a91ac01325ed15160098544a423004c9084cbb802632ea431c01310c548ce00995bea3ff004c8ff522f802651fa90fc01328e54826009943ea40b004ca1b450180261402901c0132699)))) (q (q (ReplayFast.packedGroup 6 0xa54478825d0ae61a145d48588875322dc48b82b90646188c41d836f2f9e273cae986690c6a239443e88d110f2216c99583ab00d6075c43d83a917f25a84a4685932a322d1248bc323116e188c41d836f2f9e273cae986690c6a239443e88d126560eac03581d710f60ea441f8167047e245cb5084f70b161a1412e82952fd2553422886e71719245e19188b70c4620ec1b789cf2ba619a431a88e510fa234499583ab00d6075c43d83a9171e56649428b9929422e4a31ac06b03ae18d459982b724f221e442d948d172d18d611f866926560eac03581d72f9e0ae41a8887b10f20ea442d863515c62da45a48dc108a2278a31ac2b9291a30c2191c9cf2ba622dc311836f06e218d44f68a9115360c8c48b49ed916e18d412089cf2ba6188c1b8816706aa0c8c54f4635939e574c45b862306de0dc453c8a7b15065024191c8b706e20c8c1208a86864721ec94f8849116e188c3c6883b02aa0dbc3758371152e2b544b98a870ef61b840fd82fd1b823404149863506460c9406383f925b1273e1b88ad3116e188c63088e510fa207c468887b113608fc3b189cf18da4de460595dd1871273e0b394a11842272460598032de630e24e4c09f0d865eea347c23f0d861a3a4e1c09f02ca321a45bc9c30cd20dac5f2836b06de2d0c4e1864913ba0dac1b88763116e2aa40da88df1192273c3f58b8526f227224e7c9c30c920dc41b58aa9036a239c45989dd0eba50142ad810f2dce343245bc2b5138619a432489dd06d620ec5f3837113da2a8c0da88df116e34044e749ed856a1dec3ae85fd0f7e13dc3fe81e711be06d453e49c393ba0dac41d8be70bfa0dbc1b887630f762f644328b8b15522d0c4e187bf09ee1dec3b0810f17ca1ff40ef885705b1279638a870f0dce13a232cd0f7214a44d48948f7f1dee087c30683ff027e010432c49e3852a5fa24eec36b179127665c282b5166d26f659d82b5170d21965c582b51685188e1b5836f10760dc43b187c306ee188ca02878306761eec96495d308321924481804b25b649ec8e5839901ce36dc34d924f137a04b448c890f05662f245f28aa910ca2d0a4e7c86515f126f631187830ec64b2441d8377067650143dd89030096106496d91cb24f60e640738db70d36267c32495d306de0dc43e189cf23e6246448782b313a226f41be8a8693a30df457649bd86fa26f24e7c6232ba60dbc1b88b6105fe2b0a4e5c10f12cd27265c493f7170d271e3248d0c8c470dac1b783710c462aa45a18b8b1792043c15a876113862f943f58d0d03be2ef432482d92b324a1442b8be117b25e5c5e049c38ec2043c03586692656075c1d582d910be22ccbe085128c470dbc36383710ec60dec54f8b35173608fc08782b70ec2270c4e38ba70c46075c16c885709da0d5c0b38ba0938f043c4b38ba0938719243348d0d174d26f64328b22936b059c7db979893672a7c1bc8a8693531e0c48149a5801e567a4d0d4f11341268eb068208934307149188994933f07040df899f24f615d42f58716933f07040df922f24f6138ca40499d89ca138c4b592150f6d266605f80bd004a01cc92b499785ce0cd43d8499585760cd40a7450d98da19241b5837117c22b3c11f82b70d7a077c0da850d1a19263e32581b493171f5c5bf497ba4ae08ac11687b0913b13dc20f83b725ce5f944bd88e70b86227421c497b876e4c6c97349778f7e587a4b7c079277525b61198239029d25a63108be485c70b8c0f6495988260e8c1e34957829a203c03e8d5b0179115622a83c292a354acaba4947806203349474565827a0fdc28e8564928718043b2874a92770894c1149378446353249ac1572aa523ee3bf865d11d31d943d848e582ce244241dc6c71075236e26b8592917b135c2cb484186d60dbc5a0483b8efe197c6d583912611206e45688570ec2043c698936f0a1d1c76700888913691b4696b88152de118c6363870c8c5b043c60c45c78406198cb844557a3961c4a280c7870dd25ad4c3383e515ae0814116859f0e821404218939f095e105c06e808f00fa373c2ab92e50d9e55b22cfcad730ce08b410283e50f0e1ba4b5a926f0a9e5dfc09481512352004c2574511813e226c41f9789087511061b88ac716c60adc3b4823f185a043c625816709ee59f41ab8bfb10f221f49bc88af11a2207c626843d8a1e4fd42e3817e87bf496c25443a98d8620fc44d809f23e90b5e3df88fa852310ac1d441eb806200d401b80331eee380c22e8f7482ab29640f482d702aa0da41b38a7103d61b044b741eb83d626843ad92bf1246110450b41eb83d6208449492bf212e1d644ce41eb806200ccc0b415594b20b5c0aa829106da07ac1ef89970eb610f495f89230882272221eca5900621ae435989d1087a27621efca5905ae0a441b681eb02c60f7a21ed7512fd61884334845111790f7e01880330306207440d88171042330c42d84ed125214441ef89a30b3e10f4470871f132a425cae986b31349167e120897683d700c401a803313c626a415b81630306206c42d81eb05b110f6018803330590a4616b829113c64a944c54291887a167c3608031006a098c41f892527e628820aaca5905ae00c401a803302aa0db414889f113f6251c4e186c1047e098c420881f302d0a460188035006e00cc1488a4313c625b411f86c304c6210440f889d1075) (q (ReplayFast.packedGroup 6 0xc846b143a98bf61f045458a99155e2aac55682b70ebe1dec27b8cf528110776034825d116e188c1b886590c9219d40ee80c1076a33741d4894b13ae12ea1d4c6590c92097431188b7076a33741d4883b06e21f643ef887a876b0ea432c864910760dbc311825d076a22da0eec65904ba0dbc324883b0c460ea445b81dd076b0ed427586de909f234440f89c88e331af420e9693268e2b9a36fc25d076a1af445b823f075201a43e0836f10762d145a6863310f65a4c2118b488c6722dc31197fe89d708fc2ad863316a2377c275887b2e1d18ce20e863316ba4a9ca278d6c8c67107435e823f0bf61f0436f96932d22474c43d88cf11be225c4768351254e24c43958b572f0247bc2b68b64876b1964324837106de097403483a90bf622dc5458a8d0d762a3c95388df230229e20eec7d910fa207c43c885b115e21ec38c88ed06e220ec31188b704ba01a41d486590c9218cc66e82b70ab61e340aa87df155e29fc5558d01021e01bca468d31076a077490d816302fd1f7e66187c10d764a9c55a8a81157a107412096928fb3188caf488b68e33188c45b91dd2bd118ce66e8047008a25344b189490dbe18cc47688dd254e254a32cc0690cb20974304836f06e20ab40fa9631070e0e54311959b285a1f6484d8f7302fa394232cc37110761b1c1b797cf0c460974034865926121e0438a85e523e6279232cc6092b3650b43c681550dd60d2419d956107260e141c881f50e2a4efcae185e513ca030406e86590e321f663ef87d921a2183486247df9f5218347ce47d98fb218346c147d982fa39ea38cc045221e426c7b990fb220e3bcc1ff8223027e0a1c99a43a986de1b1c37383a90676558495d45b59b46394225fd0b921360b447b243a98d8e0ea467884bb80d2164cbe743a9af9e0ea42f280690b25126608592168897027c54743a984ba18241b8836f289a19d436380690dce5c4c237942d116e188c3c6883b02aa1bac38982af072a0e1c1d490b9000a426c7b290c91c8a050410e82d1019e0cc44378893251e05ec25f93a112790ea6304944d0f1a1f1c1d4844b093205f473944998baa1f1c3ef80d30c1224bc44984c307660fd40be8e6f093239c2225cf931ee6382c7d085d5086e54bc7ce84991f3d0ea63c683a91f42175425d93e10fbd0ea60be8e511cd239cc16885d51336275c5a5406984ba18241b586c706e21f0c03484d7250a003c3738d3b2eae5bb4aae8027005a09420b9c1730ba617548c74173a196173c8644083a25e174c852406990760dbc1d4806906761f1c3c686eb02aa188c12e860906e25134ab08393070a0e44acc8719116e19240b985bb01050f06015802d0595020e8cc90cf221a4524899814701a2174c10d80450fbe24b449787f92a060fdcbe9406986e20dbc31188b704ba56641d48649010601a20b9c17307822adc2d08ace82e733741e08b750b422d52041cc1f0b4616d2034c08300d10056aa0801502e5020eacc85ba80d30974304837106de0ea4a2686732f9e10d4311878d107605541b586c70dd61f0c034955d1112114422e844b298e009c015802d2cc6094408c86ad11e21c0423c8083221a3954826838902f2427a041c08322923994830838902f242d2041c21d0106385c7438e8305a2035402383f50af9020e10e8257019a0a84428884f10da200c19894fb05a2020c7ad44799f3239b40bd906a80d30974304837106de0ea4a2686232f9e1bac3b1878d0f8e11e43c087b3285a23c4034910522ee45bc7cc8387071244fc860821b0fb205f473647d988b2548c8be8f0f0baa350449787de80d3188c1b7876308f21e043d9942d11e215cc12e860906e20ea4a2686730cea1bac3c680690fb20e241ca910d22920874168833110de214c47a82571cf2548400d95568fb30ea43b184790f021ecc31197cf06de50b447880690ae609743048371289a19cc33a86eb0f1a1f6486c920b213e433c10e8387066242d4437885311ea095c72684592a46439c6a08eec91eb24fc15080c100f91f6612e860906e20dbc1d4944d06d61f640bb816f20991f663c686eb043a0b44198887311ea1f1c3ec4069af9e0dbca16825d0c120dc4a268649116e188c3c6883b02aa1bac3e38f791f4e3eb410e838707123e3c7b680d1122e0cbc19882ef19ba1c641508f8310a2011417c87f91e8e0fcc0348fb2922f21bc439885311ea36b43ef82570baa385c22c8fba91e323c40a081451f4e0e247b648f1a2de3e641c4813f218123960a081491f811c6633a820c88f31c641b8883b06de188c45b825d280a11e238cc3a90ce656648f9857b02a2056c05e836b02de22dc0b1871888f30dac23c4719a08a18d67ed818f1dad16d65668cdd16d911e61e0816902de1c621d4d59904ba188c1b5836f06e21d8c3dd83a908f2239498487b70f0216d45d4957b0c1207d41c1863491cb18241a4838503ea16ec31a85a3183d18d68c4919f0c1a443223cc7630f76097445b862306de20ec1b883c18f822b3458d8b6d18c62e8460e823f0d7a11e493c43a98ec61eecbe7959904ba1824311836b08a21c541c88395070e23c498494f30f0200acb3185b52b8a26ec191d0cf2036061c83b425d916e188c41d97cf06de1d8c4e795d300d619a499581d7064608fc31a816711ca21ec43e883f11a20ea4acc83c1250a11444e997e92396) (ReplayFast.packedGroup 6 0x5f44766818f1fa512ce01d8371158507de01d837115860dac01d81b117920ddc0fb842782c606f49d041f786d600ec3c08763070a1ecc2b68bc906de2d640d88377056e1e043b183850f6615b401d806918665db458441b183ee06c401d8bf8880f10a437484a8851b012c026800883f3008c16541b1880e0adc01d8c3102ce0dc4561823f06ae21f441288d110f621241b7836b05fe01a46208a212b3230d451287810a2e1f0c0de85a313924a6421285870212042c21384f312864e3461d8b0f047e0a5c1be890d051a06c40fc87e310220482203c03b13b907de01d836f16c100ee1b7803b139e2d3c4e7836f00d22dfc1b8806906de266c01d84b7139e1e043b188ef23c2282420383b70eba12e404f843b1132222cb4c81f70c922b5c5bd44078b82139c25984b9013e0edc21d840711321bdcbf744b38b82139c1db800f0f8621045a9809f0f8208fc25992771cfa283c36b80af0f9a54aa504c9cf13360dbc1b5806916ee2cfc25d8b6693e308fc42e885710be20fc276881f04c249e4a14829506ee5cba4e7c9cf096d26f608789c891df12dc2e0803b09d512de01d836f06d60dc425b88ef167a13ac55248ef8076266c1b7836b00d21d8c65a864911de2cec5a08b370f7e107c04f8e3f167e0ea45f385fd1b962b82477c99b00760ebc087836f06d623bc4ec89c3137923be3c0899b00761d8c65a86490ada1ecc190836b00d234f468b885d113627c45da8bd317a223bc5df85b3146d27c63c087630ada1ecc1908cb50c92266c69e803b06d62f944e983a917cd12de01d899b0f021d8c25b856d0f6627c41908d3110ae13b4502c23f056e33024fdc85713f313b466049f186de01a45a78b7f13df2db425dc09f0d6e08fc20f968702ce233c469889b107e4a8421f82610de2373225bc99b047e00ec1b784b709762d2c2c98b6526d25a1c5b786ed119d12ee01d899b0f021d8c2c99369129a5c2c5fe44b78f020dbc034876316e2253462e403b8f020dbc1b580690ec6566425b803b18ba2dc44a68bdc8077566425b803b06d62f8201dc99b0d6e12dc36987632b321e041b789ef16ca00ec1be8b1480770adc087876124f200ec43c8c5b115e216c69884bb05b127be25b95990f020dbc3b1894d16e9235e026822d00f912de1b7899b06d601a44e784b713de0e4c1c88385067606f40b788d702c640dc81d829706f62b7a46bc1bd1676059481b829715c112de4e7876306de1b4c4cd836b00d227bc5b687810f66156c27b81bd0b464fdc0b288cd11a6232445788212542235c0c0930f012e12c425b8b4316aa08fc9fc84290e3e4af24f7cb6b16824fdc46992a122022ba24f6c10f13c5273e4e7810f06d627965ec89e3837a4fdc0b2968311a5274e2fe832106764d143bd8b8a939f043c4cd82b7047e27260de816329c233024cdc78106e21d8c4a5899b06d60dc455449bb8a0e1ff24cdc94d1599258e299831a83cf0ad40f3494d856e13dc0b394d11035252e1b78371152d25262d481bd2de924fe3bf9308927b0adcbb6491789ea5a5466b48f58fd62f12478c1f5289a0d243db48dd86d60bfa45bc1cf03e500ee15b803a914b0ae41a944d581ba4d7a267c4d5099e01f244bc75d0ec22de2436c5d50ba646f21e8c3d11531212e03a807b056109f65f58b4317ca2aa4432827d1a7920ee0b28aa28fbf1f7c37d86f721151f7e82d86f520c5188e1be86228fb31bdc8af42ff96c22b0c17f8bc88e330dacafd8bc88dbf0dac5f546598b4e168c62546458f025bec3d7463397c25d6c5d245158b4a1454311c37b15dd16961be837f171514565788af715f22bd4c058af287a30de453f43a98efe1d8c36688fb0cba0cec32242fd86a20ea41b582fd177a0dc416686e9076a1dfc3b182b724f213b41e88c0a85fb145415b82fc8a2b0dac5de42fd981a01a46078351180e188c35b927910f2216c457876318161b342d28bfb0f020bf45c885152809188e3258cdc8b4b29145fc42fda4f221e442d88af09da1d8c99d8c0b0d9a0bf43d985158ab62fe4087948d164e01ba17ec32105fa2c12275c59326d10f4635e933a876b1dfc1da43a987522fc41a88069180a0dac5db823f24f22c0443d829710924f3a1d4cbf506a20ea493c887d11a20f440348bff17e64a621e8d27910f2216c45784ed056e1d8c35b83d10f024cec60586cd17f2043c698948d09770c840eb87b30c52156c1d5806e87a31adc93c887b253e13b415b876307a21e0c3dd933b0c922fec60589310cba30321e8c6b724f221e445d887b107e13b415b876317222fec3be83d1181a1dfc99d8b051816145432e97da87a316941e891f117f10ed632e97b887530ea41b58af100d22eec25b8c3d109622942408bb487530dac5d9435186e22aca103c2fd15d9077610381dc84bb169c08f920e83bb0e44268896a80d312ec0ee940504ba22dc311836f0d8e20ec1b880690d760d441d482b7076a2af455c841f02ce539454043b597b6237c42b92a71a6219244fc43a9951e2a445498a890eba13dcb43816705721decb3543518f8208fc1da83a910f6233c1a882b916625a1c59943a9907e1c646ef8b512f5236ba034c1dd280a01a412e85fb116e1f04311836f10760dc41d4823f076a2d345a38b2f169218cc3ae82b90ef613dc67a43b5856e337493c864910f621e43db8cc310b6))) (q (ReplayFast.packedGroup 6 0xf463b1850d26f201a415b82fd040e06c411f844107a2145436688fb07ce300c60685fd0ef226d21f3c2b70f82043c3b084bb13e2318ca4685fd0ef2075c1f345158ec64de460584bb18c10f4627a82b7021e1d843f58d0d07a2192449f8c0c88831d8c286937905fa01a43b0803b06de110462787eb17f5143603482fd021e1d8401d836f06e214345638441189e259c625450d80d20bf40d885150c46143463787790c8514363bf88fb0a1a4c22321c23f056e17f44da8c5e8c47145411f82fd00d214b615b89bc8a2b0bf4034810f0ec20dc45679425115a2324bd28acc87cf18a41d5891687a317ec15b87c10ef258dc4c74069840e0dc41b5836f00760bf40348763152e2d0c5b1823f10220f445ba8b6d02ce5764bd2406985fa081c1b7836b06e21d8c0348a9716862dd41e8d37913de2d3a034d40503621e0c9ae803b0b8215ec1b8807700d247cc158836f040e0dac1d7816f0b722a5c5a1816315da0a5c83042fd86de0bf45b043a9a21645b41688fa485fb0dac5e4837115860adc10381b100760dbc1b58371047e0bfc61688fb187617f436c8c312876059c34783d0840f01a4620836f00d22dfc034837115b201a41038bad05fa08fc3b18069056e00ec3c1894d189213d44fc881a85fb01a436f420780d21b7c1b7806916fe01a401d8c5506e201a40d8836b06de4f1c6208ad92c26081c640877f11f64c244e38c7a840f13d43b087c127b214520d8c2fd03621f3419d832100760dbc1b883e7040e14b43118a9f158e13dc15b87610751188e54d8ac5056e1d8427a83a98efa0ea442b8d3087531f043fe85fb0bfa2b4c1d48ad48a5b081c4a5450589ea1df4296420785fa08fc1f3833b06420dbc1038b351a620adc4fd420785fa0f9c3e081b10f9a0cec190803b06de0dc415c82070efe0ea444b850516c62de427a877d2ded145643c93b88a0b0ae43e087631a62253442b8c4b09ea1df43fe85fb18c1081e17e82b9047e0f9c3e0832100760dbc10387611a62215c43084ed06ae059c63197a1189617f43bc872c840f081c5bd43e786e22b0c17e833b00760dbc11f8c2d102230c4a1d81670fc60f461ab8bf910fa5664468983d18690ed67a9903b02fa38ca1d4c76307510bf61b582fd17910ea632e83b52726479c374938085fb0dbc1b58b4307a210d417e833b06de0dac4328be507522f9c4e98bd887a30dac1b7803b06762d0c1908bcd10ca2ef468b959910be2f844598a4485fb0dbc1b58b4306e201a41b5836f06420d2430481f512fe0e4436f875d021e2aa40ef8f7105b61bdcbfd885c83630bf43b187cf06920dbc1b8936903ea1b4c4bf833b06d606c44cd83e707a2302c1e08b4e87cf2cdc5dc8aa10783043c0ef8f7683634da43b187cf0da606c4a8d834906de0dc40fa836b07820bfc5548b431ace2f921e0d3690ec61f3c36981b12a361cf4279834906de0dc40fa897f07260e4419d803b06d601a417f83c1076e454488890d71f56332437d817d234e570c73f43c1912e20443e08b79189e2e9c087881b0efa337c3fe42fd86e225fc3b187cf0da606c41c2839300764b7c0578027004614120fcd0cd1f4a05dc83a41b186e21d8c3e786d306d60dbc19d87c30d2606c43d2874b03f202bc4bf87ad070a0e4c1e092df06e21d8c3e786d306d60dbc19d87c30d2606c43d2874b03f202bc17e41f9804a07e21e0c6910c86074c4bd42fd8ec61f3c0d886d326d20cec190836f06d601a41b8893d06e20dac19d87630f9e0f043d686d326d2566c4bf839106de01a41e58d6905f90f2e9b4899a878326cc554427d83a6082a0d8c7630f9e1a4c9b4839306760d2c1a4803b06de0dac03487c303621e8c3a583c104fa0f2c38c8393070a24321e5c06906d60dbc01d834906960cec1c987630f9e06c43d187c30d264da43a583c104fa1b4c28a427d8f461a442fb841726965ad426783e721a906c63b187cf0da64da419d832106de0dac03483710f5e1dfc1e58623036209f449ec9bb07a220445a78c0d181e24f460549bb966e2f9c5dd89d9177224f4550499b86de23761b888dc84fb4da44bf839106760c841b7836b00d20dc413e88dc927b192c69e427d8ec61ebc3b8936904fa1f0417e8761021e0adc6988fab1f7e337c4dd885685fb0bf41db8b7885fb45448d68fab0dee584a13ed36904f906c63b183850f9e1b4c4bf839306de0dac034837105fa612496f95c30bee06c45e142fd8ec61f3c369897f07260e141b882fd0bee570c96f42fd86de0bf45a5462387260e14311890da19a174c8cb462380d24da419d832106de0dac1b8862304f90f2e1b593690ec61f3c36983c92cc60e4c1e5840f0bee0dc403a80b112fe00ec1d785b903ed23be08e89b7030e063c76a4899a08a175484448418b92173481f4825a0d63d6c168904c90230adc15c8b348fc7059caec97808e3314345ba4659a0da41c421b8e3289cf05ec0bc8f648973036c03e44b7833a3fc2259c16302ca2f3a1d7c659189a16b462f41f79d1e42440bd8fc483632aec5ac8c33127a2c2201dc03b06d62f24259823f036200ec1b7816303ee472440b84ed06ae0adc5b041f782c606c4259809f00760dbc03484b7075e1c640fb44b796b230cc15b8b0906fa5db20fbc1f7036210d43c0836b06e21d8c3e183af0ada1ecc1a5839302de38cc81d8d1b282a) (q (ReplayFast.packedGroup 6 0x2eea034c069178606240c38eb297873b7c0cd8fe0977f036c0364bbb9fd63b9c0cd903e96cf061c8154a2d943e1be44e149f796ba27da4dbd0871f7205dc87248ef96ce23bc51689b6976f1f7c5158bb702ee1bdc7de4b85833a3c4a313c66700f9147e313851f170a451a5dcd4b919f21bdc6c64bb7a0b63e2c0bb90b0976b3ee4742817b210d28ae8748a2a976742440c3903097534b7c5d48b9885bf0b7c9c54aafabe626140b691a9155d2ea696f819116952e667f781a71dd52d1e5a39079030e40725b8d0c91fd6067481f4a0994122dc476146fd8d321bf25c6d5e117192e5e2368027085a4eba5c7cfc702fa3a425accb8f21652d465a88b971eb92d4e5ac8dc502f2381a507cb53141e2e5e0be8e3c972705dc0be8e34962b2c547534b8f9cc605f47c64b8d8d261a8c2314b87849e00ba5c2c28b22392dde7f990f3033e411a079c0f32ee92b861fa8ae12ae6063c78e4a0d808628325b8c1931e6d2da603d8b68857f0afc0a74b6f80ea01c42bf4b6980ee15fa5b3c8ef1fb127660a889d895232a440c9818720c12d9613a8db480a31cb40284b5da5ba3d640bc8e1496b337147a74b579c6205f47a84b5382ee05e47068e0f1c12381c1108a6a96a305dc0bc8e1883cb07946498ccd191e05dc6484b4d846e12e25a5ce2502fa3d125a4cfef219a06748214b47831606447ee46278c4e147a321d4c50c852d1614282891db92cee0be8e80966f0bd49294b33a2be3c0c0d490048afb05142be427784d209dc3564adfaafe02aa519ca3315bd2c9e5938b319ede393c0bd904684f709ac13d4b2f82f6391a593d2dd1f8d2c560be8df8961317ec2fe8c76960307340f94af9a35212a257bc6972d652bd6838919303463c4a579c19703124222578c2d122f52ba625f920b035a33dc76d4ae7804a5d7255dc41925192576019803700623832028d49b00a22572528ca5115752b8e0c8818f1e2528360238a0c95c30fd41fd901e95bf29ec79d813b1ec52af68d484a494a303445284abb94a203540668e46806b00cc01a80311c050b2e0c88fa683a7074c18482ca95732ae40c3818d20652ae67ee819321292ad681f90e7033e3faa167c2cf199e2b4a557c08d09552ab67778aad1fe5283e5078f90955b069c8684a8995120874112911695572a948b4901505f244b2552caa5201e0bcc7fe4aa585ea0bec8914aa385ea0bec892490d85ea0bec8514899921a2262550c6992f692a6e5048ed894cb29940c3818d20512a2e0218a8a9533065c75649ff9d7627fc80a442f89560f5c21783ea94cb42240c98fd49133299444c8ec5034e3f2a549c2f31fbd2a467e7818d20112a3e0c38191032641da519c13f14652a36046805487ff0ffc8aa83f322b50ffe1ff83f922992576303874a901725744059460951701140208eb09513440c10f918495070134114807c94ff42c482d8187200929e653c9057034e3f3a53cc1a10336400a436c5cd10d9285653c8a14880b0894202463f8dbe18fa53ecfd7032241ca53dc141027e04dc7f144b9809212e253cca790312061c74a4a799e76066c74c490d913224340ca81911d5929a637a900a94c33c0c37a8f0894bf399c37a8e6094a3294406580d31cc1294672080cf2161286650c8edf01863902527ca4f14be2942521ca431dcd297e06780c91bdd294672380c31dcd293e06580d3018a37da526d0470dea40fa4cbc783132d290e4ff90c8946f063c0c98f06946b3d9c37a8f6e9467051409c8f3e81af012406b807c94630f440344a2ba1621bd485b4a1f9f221bd47c54a1b9dbe3f840d490b49433032c0628df28b0310642c04a178d2a1a9c23449f1827e27c250ace971e96063c79c4a139da2063c7ea4a0f81a23d247bd8faf1f6a04e410d8a6a941b010475c4a0b818e03346f74a09832e063c81949fb832e063c7a349f9831e389a4f8c143026e3fb24f7c139028e3d0a040ceab010238624f2c1911d8527760c781952039276607d812e880b1014a7b49d3850a0a2474e49cf8df63a224e3c6eb27a5270e37d8fbc93771d948f349b58b4660c24d9c9b3227a086c88149b3843a088487e4219936608641118215224d08664d9911b043245024d9c217044a0884890499da14e085c85f499b8a8642824c7c5c127a525ee160923489f70b2427d494d8f0a15524a5c09f23d924fe20f91e2927b1bdc7ee49178dee3b62486cfd32076063c7664899913206840c5819d1d5d22665328189030e3ada1e8c86107a2061c0c68ec09083210444c486190c20f4467748619d8a3f2c0d4904490bb37cc74f817b1d91206e7e88f3f02f638823fec99d09c61394663896b055a0e623f1c56d197d1e963b08ca88f47056407389648ef313f42d685868e5b0b9cb8840138092004a38cc1cd03d91b7e0a1814702923d8a321c6a30d3612a2311c61f2b42549a28ac0d90a27542424f950c8a1b20a4a37444182b615ea1f3c3b715a50f460c48d0685fb01dc6d24207856e043c0d8c241139101a67649037031e3f3a01dc1b105fa00ec034810f06d60dc45548bbd13862f620d8c2fd007601a4087836b2b3227945f0403b8ec614349bc8069056e1f0417e810f0ec2081c0d8803b06e20f445638ab309ea1ad41f38ad30bf60edc48b85130ee222c49848cc325690f9e27a876326f22acc3e088fb15aa2b34b3788cd2d0d) (ReplayFast.packedGroup 6 0x23ac5e88bda80ab0c543c086eb122e156402a8a2a8ab3245c3c083150dd62a4402acbf1170a28240b884571af21254046848900aa0d8c2ac87352dc92a4648b831514d2064c5c287d8922f1bac48b8a2b146e1bdc034848d199928de51b848d186524f637b8e4e922f0c542b886eb14fe2a4449e81870326063c48b8d7901ba123424a84f11a56115c6e7493d8dd62a4449e81890dee2eea548c069091a2a425ddca37091a3b0a5dbcbc5285929a65348bce970b1e0429785950ec6360222dcdbd1a96343c0d28d3e862b116c5dd845b164a0c544e3445b970a116c375967f26d2271a50dc0df2b5912362498d7888b72f0c5c28a1b0dd6619420a858302a2056ca9e84f1176e271c22d84290f861f3c637872f0e6a12325dbc6eb082a13c422d84290a6e124c2488c6f0e62381a50dcb85082a160c0ad815d0732055c9db8a1a972f03eca0c4b859ab21e045c2853300962edc3d683990f4e0c549de94f12ace360422f4b858f020c5401d8d59176e1eb41cc8573038603646c98843170a1e9c0b78d8106c20d9c2978b97189236346f78c1e970b2f7437d8b84976f0c5401d8bb694cb333437d8a6494ff28ac3ef8a7f031a14e43ec4d5987120c543c08d9310864edc4db498f8b3e356231fc13f0c7d0f460b083d089f70b0427d48658dd6263a408c81110c9353e2d7977082ab1e340aa4961843a2582657c2151a9d0f762d783dc8d47023c8e346438c861a8a4f7c153195d188e09f89ee88ab08cc311442b881e11521dfc42b077d3866373927485c708c41714e118e7a395a27cc95b09f1151601485449c1f08e49eb4d538b46354a49bc0d5126d16ae10e85aa9c071d6ca074ccf8f0a495218ac00f0ae6380c18a94f12b6213546a643159c0614f429c83150ae612bc18094f12b620e646e893b72c4e1bdc8788ccf2125383677e8eb3033a3b22701c3150f0215ccad88e0d0926123c2ac85031c0538362b995b10f0223bc703816f0f5638261af83989c0f23bc0b78d8106be14bc6e94dbd9b7a06340cc8d1c9b7b36f40c58d2a9c07505c5d94d4d902a27da671cce31a9a35226f2c19703323c5a6e9ce012bbe06640c990189aa335445d84625ae1a189475981911dbd365e0c981971d7d36066e0816e862b1bac6e983150b7637946c08d48996f34dc65b81971b2d0c562dd86eb1af2374c18a87ad0602282218ac78110861bac6e98571062a0e649db89f69c03606487743018f5615cc80083012fa137de0c681971da926d64da8c1e955b06ac7ea49e5955a27744f24c6faa5631ba6f9cdc5164137be3ea98529bb7011c0208f249b27364c6ed44af8d3a1a9c2574de18eca19c43d84dd99f6242040bd8e809baf4e64aaa85589ba710546e6c0e709dd372e39796f8891b12342ac4dc58faa2cb26c9c6fb1b2535e606e9862972f0f5c6bc86a38d461a6c2554b8d971a3704b448b97142e59826e0c7c5278536d67228257213536b617a82f31ffd36961438e589b4710643d0857e88bf31245da86fb08bd31be63792189b23002446b87ba9447288c52347d9a4c21f648e14d8da2c61bec8df4d83a37e3a3c21b91aa9acf2cac5f68379175d2cee59d8fb09ac720546864d5baa926104a914cf999f2421a6a6c1771a4d316e6ff8c5b1c61350606980c51e5934f60a281392021346e8488fc502ee43ba686ce8f212205e48774d0786d24e941b24cf9a0be1be4849429d880e0a7267bc13f1f2d276e4ed8e4a99eb43947dc817d1d0933be019925e8d6f1ac435b8ad287bf3a9c6fc817b1da90a76214829d07be11b25d9ccef176606340c98fd899df410c7f7819f21dd2f5e0b1816517ad337620c948b0ced2e4e5c991b099af055ca9b4cc1816e05b25c2cb85210d2e3e660958496ef1bec9308a610352402a593c1a917b52ae65c790f0943343cc777847b21c1282650c86f71412591251bcab916ed24f649e8fce91d33cbc815819b21150e8e19a89950e5a0e8c474435389ee0d4a50dd6270dee2c9a474d4f3088a23a250cca371435282e5058a18946f28dcb239008999f06340c48f36972711ec7954b5796ae05e40bb8e08965f2a6c37d8b5295372a6c7aa8b93207d2a6e54d8b9302f2384254dcb2f1ecd28c61e8886114621bdc54d4ccd9522594a660c36902dd32fe6558a2a979f2f3c8024cab939e05f44e14ca9819e03540648df2858f0b1c0174c93af920e62648c0232a2d323e44c8c81870e284a1c5ca1307162262637c6d504da1ab25a9cb531bc12ede2ca8bc2945b28ac3ef8bb702ee28b262ec5952c5d242e3ac890a87df0fbc6554c5b85a238aa505c0d1141531267dc86fb1f1930f65c28fd51da2069c8384b85987a2e1475d4c3d8342066c80a4c339dde411c0cd8ff2980b13f46eb4bdd9e0a401c0cd905e936f589c37d89b696cf03840364a7f94561f7c0c38a7f14d31bec5344a7f945629fc37b8b6694bf297c8494a4d968e43447f9819d1499297e0bc8e90939f297c37b89ce979f1bdc8154a1f870e22624e1ca1f0dee270a5e2c2e705ca1ec25e1cbcf17892eee6c886fb1bb1284e0348bdd17762f0c5094bff85460dd25fec2732c612f3e37d8bce97e710542784b6796ce1f7a5f8c03b0b352f7637d806897b73c0c37b8f2e97a31bec77e4bcf8dea45925e2d15d0dee4702578d11315e23ee25e1c189030e1bec75d4bbb8df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2722297c3771a65123655988a915a50b7e03587650c420b7c9cd439b86ee0e6c1cc43ad8cd256ac93d433d867a2f821cdc33b12d627a44c9837913810cf65ec8bc117922aa42d086c11df10c765f5837d16510b3e6458beb18825cac56c4007801e001a14cc22f05bd017601394f32c5d001e02e80070dd60dc401d829884f7054444c406d80922efa02ec00704f60e1c1ca839100ba0b3c5fe806d0b36271c2b9831d0a720c545d442cf800e0e1c1ca839100ba0b3c036d259138e01b42b8857315050b3e003827b070e0e5402e89c70ae21e042ca831d0a5e14e41678898863b0f5c29e80e88533212c14c406da4b201244e385710f0215cc0368b4d09721cdc9af80b9067a008c0958d5115561bd452643158736226213dc007070e0e4413d9259017909ee2dd827a859f001cbe4805d138e1654aa18a1719ea1bd455c890f0f4e04045c6427b800e0e1c1ca805d0b2a380460f8de50b924392074d5df1b2e40c40c78f3480bb01743a8827b059e001c02e97c9082a0e1c1ca839101d22a0c0048595062a14dc0b888431aa237cc1bf92de862b001c1c383952b66374a167c41502a20b3c01d858285ab13dc9c442cf800e105402e80fb01d2271c0a88a83009614fc1c3839100da1cdc18b812a80bb1bac0038415075a0b3c02e932706e20a6202ec2d5000e0e1c1ca805d04f715cc4e3405d8dd61054a4f80e9150649fc13d805c85ab0b3c00386eb082a0eb40a882d5264e160a16ac00702a2012c29f841501d20a8c1678387072a53c416a837501d210544e3806d13ee1cdc68342d582a214fc02582e700da160a167c6eb000e10542ca837100760a6617e858284f71bac246889880bb105407489c714461e042b9806d06a635546e5405183463b8a003c007062a578413d86eb1772105418e873b05aa0a641b8803b0c02181c1b781f30ab20b3c028805d0b050b3e20a956880a3180416780511a15156620a947885ab2edca7a427b8dd60c5400395e10e661a4c301820119b9001e003827b02b60b54ae64535acae1bec203d0711ce605ec7d043ff94f238321e9c6950d4e119a13dc2d5000e09ecae6805d82ba0172184c3e5080d09ee375800708320c5413d831d05aa57340a88815191d09ee003841905aa1bac1ff967f0c2e186c1e995cd02ba0e6403b867f02a254f44e387c3142609ec91c80bd24fe0c2417643ff87a6001c16a95cd0dd60544b3f953d062a164c36784670602323a1e9c00705aa5734375841900ee19fcb3f953d062a61945f9927f0d9e11444e387cb06e20dbcb0743bb9d5e0a1c7ef43b9846609e416f430986125f5a1a9c3d110c218d40c98a98860310a497942d580760a6213dca6504f50a662ca831484f7333437d8ab4843305a41a9420180761652086c171198101561ae838280a31bdc5a94007862a015420a80070b060574ab4805100bb4edc1cc40518dd6015420a8315063a001cab494f52a7a61942c1807702ba054402e8a0b09e2114421a81350b2a1f0c3e5932b146201a450a852f0a6e14d4028836f0dee028451b8c7305aa283a02ec41509e2125422b85950f86373a02ac05d021a286c003953d14fe03ec02a9582821b017400394f12a7a56b465f40a18fae6162040c17b0fbd017602e83150a6e14bc003953d2b5a29fc2ca87cb1b01017600387d914d254f4ad68193145501560438710800f15cc00395b1000e015402e85390fb202045308389035a452c37a914281031bdc37d8bdb035a0e248ca405d94d20c54003805500ba02045308b8503361f7a040c315000e015402e86f70df62e14474405d94d21f6402e8b330dea2dda02ec6fb164d01562b987b4800f15cc3c08571062a145c02a85330a7214f402e8bf1176e1bac515831d108e10d422b844708a226ec91680811416028485b8f61216a42bc8568edf073a11ec1e9951f111e22141dd810d0cae001a050c93d0dee438486d8eef14323454447888310062034b7f829728c1020651586eb1af2004c24a846f010234dc85b90af215a12241ce8d15111e2214b6490990e5a09ec58040818422211c49e80cd0dee3dbc87090db2a3e0434003405d862a2fc43758571062a156418e80550a7a14e43c08bb70a2e10d422b84511376257404083ff01420a645058cb706021ec417383b9040201748b381971e11017610c805c840304fc0a28f8480bb011c3fa805d110a225410043b9a2a6065c77f4219843e089410c924921f10a662b9801304221bac6bc846f092a037429c853d0142012c2b883b90532032c64b8dce877304fc0a2896b1f090a664ae80071cbe05f47c440a19b1645640cb88eb1e0102064ae89bb0a7a14e429985730f0215c43c686eb0a2e034437b86f3122e2a445048bbb07e60e740508bc5125e0a6410a821b010220144038887120e0ee41dd875d0c22222c49190970fb616a488c913b1bd61cb4924492f81420e741f9804701a229ac94787f90fea24bc402888501020eec12b875d0c22222c4919097037a1f6a5e2c0d11a2a001c447829910060202050ce93032e37f2040c0a102fa02025ddd1af032e3c8a504cd79002612542378211000e2822548c13f028a33a41808f9a941303746e48dce922f37548dc819711d63ca2003c047000d23ae6bc80dd092a373a100c39d04020f522acc0550a721e045db87d914fe065c0cc8cab102a) (ReplayFast.packedGroup 6 0x156680c81951d7d13e627c8191030e41d227ccfd903164062274c3f507f6468a165c2cb1e8d034606890b3019a392a068c0d10196398a246c1572df90b8e20c84150e29043636482e280db003c08685730ae201b4241c395070e472c0258049130a226221dc049009e0f5a210c205005d01b60038c7100761654036810d0ae615c42108539072a472c024898511dd1086086806d0b2a15cc2b8839523960f06025804901d10b3e27b858485473cd40c4909080db00ec1518369021a0a8c2b987810ae20e1c16780db00da4d7c05c8737049e0d92167c007059e16746208c8b18ce0e8eb8d8ad8859f001c0868395070e165470085a318cd0a8e151810d0ae615c41ca83872396012c024801b003a05ac44c42a5854a0aac03e42a38076001c2b88573021a299c5f58c67063a0a8c0b482ce87371ae479043458d2e1a7c389433d888e1c4a171c8090e250b7e1a2807c840f0df43cf4155a7e64acc569410d8f0215641e78843007615c42ad810d06ce0da410381550b360b8c38a84b12b860b7cacd833d15862d845fc8c390d824b1404f81df124a226c41f858d087d0cf619e8ab3152e25cc56984f902c2292219ec75927e62494491889b115e216c19e8b79169e0edc04f843a867b35a41d18c0a85bf0f3c3b286c505be22446f042e38076166c1718ac316c24b14658833c85c719a4a26864909061cb424693f3124e207c08783c1037a50a4605415580761564086836706d2081c3de8781079e210c2b98571086a1b2426b8dab02aa0b8c5618a2716c230ec5128c3518321b0496285fd124a330c41f833d0e2a1384587807d12d608f493482111bc2108461c81df1ade06d4c12864f2b624c5444081bd016a042c74c433d8c9219a40da8c3885c7156426b803b021a0d9c1b482070f020f3c4218571067a1c54270839b00d61d943d8896b003e0b8a1cdc4b106d20d9c2b9855b2b624c541cd8acf152e2adc08781bd1d3202d4543439b8eb24fcc4918927115e216c3f7839b07462dd43008b548747043c0ef850f0e5652321cdcc6d0c02308219ec5730ab200ec086836706d2081c334833d0736264c93d439b8d920da41b384e10e2631745768a8716460eac6b7433d8ab204341b384d70ae215cc1b487a70c3619a4a2686750d9236ac106833d24f6365405e92b71362284465080b503be3bc219ec55b0ab204341b384d700760da410387a70c3619a432486c91b561e041e7884309c21c4c62e83ab249a53cc4ac8027121e02fc1ad833d152e2adc54f810f06fe3fd219ec75927e624944918cc3115e5a64037810f16f1081e3c083cf108631145c1985315ba081c2cd8c130c6a35a4ae197e8840f31d4622855b09ae30a4a658c6a821b1e042ac8657021a0b9c1a1836d0f6219a419e820717922b0c61a8bf918724acc49289271136213c61842078f020b9c1a187b10cd219241b6839b040e1c421cdcbbd11522f9219ec5590f02195c08682e706861ec433484d7067a2f2461a8c3918324ddca508c30867b156426b85730f02195c086836d05ce0d0c3d88571067a0e8c27095b11b2a0e6c94d43a38ab2195c086836d0f020f3c01d82e706861ec426b833d0eb21b2433487130746081c543929d15dd0e8e3c0884307463172103c37d02c61d64b95931703e31ae456941b19a022bf2086c65700761e042ac83cf108615cc2b883750d9636ac086859b03e219a458481b11792289c5b08bf924f61afc9e292d1123a30648c08b0e8363156c10381b083e31b2c38a98510e1e56c437384e9296601cc4fb82812cc60f0c3108ae703e1081e324866909061c44103872d969e22a45bc4711960a22a45914483980e22a463641b1977a2d0c9e2810f124622bc03783ab076e25a2086c55909ae04345e48c35183216a40de816328622c3a086c55b0ae215cc2ac8781079e210c01d865706ea135c396810d0e2a12c427095b1073606c45ba8b5512922bb20d8c1b1148e2c844b5807d0f3e378435c8c6c83631d6415b848311b2043c0d88b070c0316a498741b1856e06c2086c7810ab20f3c42185730f4e1c4400d8061148e26c408695ad021e1802396c4d713d22f845a18bc10e22043c0de871509c256c405e970515f91c46365866924f6138405395ff10121a84379d5110501195e2ac803b0f02311463a8bef0cae0b9c1a1836d0f622b74334823f18fe06f40b186f31826377c40e91c88de7135c61485a928622cb232bc03b17062fbc15b985318ea27241208b2c8c6b304c622959b307e31fa30dc7812b0214cca1745598ab200ec003855b1916310460787590d7e425c491891d115e2324633968709ee2fac28783672c25185e15a8d168c23058c2d04601837a058c7a545598076001c2ad8c8b18821d642ac836706d2584c5bf8ad9258a248c457885b00de143c1d5872b05b2075c66486cf2815156601d8007191631043ac87810ae2156c5f581630ab20b9c1a1836d0f622b64167823f27e60ddc491891d124e0e6445784ed103e06dc1ab88e1030205fc39582b3175a025c083850b063225b41d5859510c611b22accc410076322cb098b7f0ab206dc2d0c2b702fe205c41084ed12524ff22acc2b70076322c2ad85590b420e6419087ab1a2e380c42f86b9116631ec03783ab2d4d168601d8c8b070a14bc91e87b08ab30adc01d8c8b18e21eb41cc852f0d0e)) (q (ReplayFast.packedGroup 6 0x51467b4ddfa17e05047b5495181c625426eac7811b19374e7f78e2502f23f6217dcf3f1efa0bec7c94ccf849e333a5d5c7731755372e3c489029b93086c110821521e936f60208dbc93e31f14ac746238c4627c26e1c17d1e8136f614493348dbf1b7c6e14da58aa2013c9024d5b88da58bc6ad96068aa71cbc39a8552972710041fa91b296672e4c23984771e4927c64f88b33027a3cea6cbc79d2da52a4e5498e1302f23d5a549c17d02ee38da36fc6df1c0a05e47a646df82fa05dc716463f8c7e1b7c85e8141028a3da2280c6030a0119962b9857100f9189e3328626916f2a4c7f141cf916e073c3274d95846607b26c9c4010ff5363608d8119285a21aa6c5c4010acd34e60708d39100136260a9953884c7077c35e82629af305ec7df4d778ee65eca6b7cfbf21d605f47454d59847e027c36191ea8b230fd42c849079882241c5614d5597061f4c5c04d4b8b824f4c1b58beb0fae2fb26a3d13f21fe0b447c74ce199c22b3269ec1771d4d30866108b5517ea2adc3f58c189a6f02bc05895c317fa5c4c013802500ea01cc38a86e52c1619f2699d0b320be05e47314d0f9f2e42fc0be8e6a9a1738bc82c843720b533a64fb835f25bd220e373952325ae220a670c09f1805337601683ea88fb248c49388af103e1e940c183ab08f93336b1d93c4957b1df46c44421899e2af21f0c7872d9e54c41f0842092ef1df45e2471b8e3625da234c4dd0d9211a2664d5a50f6d24ce5c0875b19191c8608782ce84c308fc1308839119213b4499468f883e1c843474cc198d20d645d04c978a1e1e563ca8d308d170adc3b0868a91fb17ec47e47218e361c825ddc2bb029d1c9eaad83d685bf0b9c16f43db8cc20f6a16fc2df0f65017e15b874f02ce13f43ba8bbb192e4d0c02f47218e4e1c84394868b0b1513063e082b70ec21302647c2b7191d32de03e91cb12e132c63de875927962e8a655c7d118ad325e48e88c912461ef427e9674991f043c6bb4c5d984a1f446134c4998ce2fce3e88c68934343741b689a097e3146c28c902297bb5bb492d8e1897b71a1c9984bcf8efa36a25e2c75b212e36a448e86898d1259e2118c66900d608c43db431fac420c7a5dfc65503692eee15b87550d171f043454bb98f2e1e648b543db87b65b3a5c6c77f0eca511a5abcb5717191136058921912d2200422686c90116118a59dcb3b21bd18d631a8712976f439484381791d092ea66708d4697471acc9994b998b262ff44fb44e7a52253aa1dac3b509ce39140bb8e0a971b3d8c721817b207109c607082711931273e3ef8a2b02f2273a5c3c69d0d4e1292405c04110152e16144828b223d2dde8308e6502f63e3a34fc6970d3e1c325b9d1930df645225b8c36b27a52d6e205857a969b1cfc3d84081938602044e744b78e66595a191c4b706452d2e28d85191fd12d26518903b03563f2a599c62313e23da2593cab51ec905d685f8f6b05a24272081c10302e908c611881ec89df01e403884ee942f285c5b84b158b1a3c5c80c819b20e916362c68ed5033a3afa55ace9903423d2a504ca092082432c0ce8fec95332ad454c901703363c5254cc19d03423af2436c86d162928de54c8a7f033a3b02436c86d146d2c5643690ed0b92438a580cadd0fa62b6a336c66d0cd601f250cca191dc127e64fc90cb13f241040d08ee8956b3b4c83981a71fad2aae38487032b39286e2e98a1a9533068453f4a919522031c0618e2e95233b240668dec941f06540d09042896f283c25b4a7f9e3241dc0cd901a94fb197c6f14a798f06245a535c7830f661cdc18d4a658826235a530c0cd018e37d252cc13d02863d02526ca4d031660da526d077032a3b5a507ca0f151e3f6c0cc8fd2946f173c2e290e69463067c0d28fe4943717148224a19a072068485c4a17942e062c0c39014942f41c40c88fd4941f062c0c3901a94134f3453e49f993f241cc0c48f1493f3062c0ca8ed293a727ec75449bb9c9a27e46fd49739e32406c0c790ce8ab315645cc96ee92db1e0cac0496981c6570c9d280ec896f12dc82249499dea3fe40c7909e91232244644493d80ea5eb2497d3d51759245e17392b8920f0a5c58748b5806222d452c440582921012475c7590eae1d6c5ad48e986761eda0f8c6c103e12386356952b217511fe23f8c8c88930ce419b807c868f34f42248fee85bf0d1c16f48d991b217142e690ea84d3132c69d96f10d4209a4afe48d9a38a174c87743ad8ce60eb244fcfa722de0b4488648959dda069c7f84891913e3102447c6cb2505172e2e5919c910f41dc7d3817b1cf1221637384cb3011220ea9180af2b86022c2554881a39e560c68d43d387a62024b7244e189c203aa430cd4902f2327a42fcb4b1fdd213e58a8eea908f396c7c0817d214d20367d2907502f639da403c0a709c20432402cc07013e2b3a401c785270d1c463888f6d1c9a05ec82247db8dce36da3d5ce871f7605ec84447338e661eac14282891be11eae6d28df48e671cac0bd872d8e5a0a141448ec68e5b3b3414390508e57274c7bf82871d411c463878f5b02f2385a387c17d02ee38ea31ac6e50c69195e5d1832716e5193e3679604820b0414bd58b8706c918d617198068c37310c3e98c448c0340c4b5c90908b1b06840d38fd88b0b3f44765818f207113e627c8b488ab315640c8818f1e2d) (q (ReplayFast.packedGroup 6 0xd7c52f8cf513ba0e44ad98d0f0cfe35bc542d5290ab1297e04087c506c60d7c2dd836b29ba56e424394831c820e624eec3990e2a6184c2b815d2b9924069ca84c291b742e417c90a490a31bdc66c40938e021c1c049484d9e362774868472b8e5a05dc39548359bde0df45f0481b829a39423f6c7970f3645c23edc0bf2f7e02f23e7cde121d51b4e22c94b28d4708b4beb44a78e2a129c38946818f3605245ce467f8f3633ca321d53d2b59174e372867c89d75d0404984ea89e311d457f44eb80520942140c2812bfd139e025830b024e32ba194c3292669021607a9688810302041c8808483eb34ec2dd4085810a0e54040408589ce05bc04281e513ee2d5c0fa80810b764f4c3e187cd12fa174a042c4eb09ce07d40408bfd04e60dd436987c301c205bc2dd85b9010a2c94bab98610922615c9e482b0810b09cc0548085192a226429c98611c7e371a273c4f1010207d427344f183ea0dc49e944eb870e0202273c2fd023507d6040839509ce07d40b7808116ae0aa41ba84eb131607943e186c713220e1c2dc8539113113ae0b7879b18e6173c54d816f0b76132c5cc44e781020e5415782a901621b24a91921903a60dd43e1952b164a32542dd8deb0c863512184d6ed0852496c44241f581020aa41ba86c70f860e1c157974d23f205bc2dc942d1bd638ac4c888988103139c0fa816f01020e4c4fb8385061216ec9e987cb27a61f0c0f280b309d60ed45a98a9b0df60c72275c49311310c260fa80810fda0b0cbb041f5a97e02020e9c6e70b75020642684e703ea13c433f837502de16ec2dc81d301ce03641c48081127224f418484ea8103020472f8c891c7a1e647d48e7b02f641e20e9c5b90b76213427381f509e219fc1ba816f07322d5c4fb87cb03a603742e9467f83ea21341ba86c709a216ea278ce5703e9109e1ff86fb18790b0e0738715068a036403980750b7616e4268978f0d8a35820fac2c3109a139c0b78835277a494467595ad06ea109c0fa84f10b2621449b48681010107d6273884d0b760dd43e19251277a16e436984290cfe12442458d2503ea279c3e784510c521a04c308e3f1c0e31a44f18c428cff16ec1ba86d30f8616e40b798611c7e1f6c33f922924fe1a8c18447db810238c2213c4e7109a0b0c2dd88352b5a0dd467593bd0b721b1c3ed84d70926122c1c484270e6a4c62213c37509ae05bc4a685550f1208341ff8a990e66109c71e881b033a069c76544279bd61e6c6b38b03150a109c57d48358b7216ec161884d09ce05bc1cc8b5713ee0dd43e581d309261fb42e9c5b902de618471f85d319c6262a2e9c16f0f36174c6818f4a8fdb16ec0b784e711b627da0e9c7c303ca2d4c5ab87db153620d437d8de919121e643cd8b311316106491c81d324fe4f2433f474582de31cc259879b21190b0eba6884d06ea47e4273816f0b7616e43a2942d129a399c16187ed26d234cc33b8851139e1bdc2498a5f18651fb6273884d2e9a399c2c982c38b7247e43a285bb06ea50b44a687c302de1b4c2148119023624040158029004601e403b867f03da1fb41e3846b08ce1f2c2498d250586618403481bd11221bdc6194e678b7247e43a285bb109a0dd4a1686c70fb6135c24585550e5e4c62732c59513ed395e038811a909b139c1b8816f0b76395c426859713ee4f4c96886e719d657f42498e6187122c52426c3711099397e040831c9caf16ec1b88e5725a24f4a72bc5bb06e247e40b7974d109a165c9e986e72bfa393624988ee909b21342dd4bd38166226238cc16502c62f4a273c5bb0b72139c9de925113de037cbb095ad19d61c64a1193a509ae4f4c3e186d31c9a48a433f98611c7e270c718cc891c0f38c43cd8e068e330dc427380df19d616ec0b7838927a6135c2cb95491629139e2dd84e706ea1c641de95230b7205bc72b98611c7e3a9c7b5818f0ba63d1429c8fbe9caf0ef4a918c9530c238fc6e38ce38a72285238cc7db09ae570a273c5bb02de0dc413f826d1cae4f4c26b84e70e32165c012802319c62ea49354e5786e216ec9e987191cab008c08c484daea24f4a38cd2d109ae02aa0fac719109a07d2728c12d026200a407e945a9c9f165458a494d87ca2532507ca0f1dd53936692849112d113161fd96a30989391e7d3817d219d390e20092c11b1539062ca92df109e0e445ac82891bdf37bc5904e3f8142584a71ecf931cd205ec8324e319f2a1e5c7cd4bab8eee2eaa717c7810ada500a716d82130b138ae6928d449ab31c54389840d0dca0fa26abc79b0acd32be336876e94cf09249d24a239446299a549d59323421eda4c5ca931aad21466388ad918ce2fac6ac8c0e906b2d4c5ab8a9b0df63224638898b064e2eb20ffc215050e32bc0ff883510a12d463e8847e96632d4459847458e6a1d0439e874524893886875879721e138663c095950aa9385ebd884dd05031b941404e138ada4b8a706c06d25c50a0667f82808bab2a6c2e785d51aad381e3cc8fc29c0b2ec45d787d3174937f6885914704ae39da107c20f24ad33fe34c8cfe9be31b9c8f287129bdf2cac3e98b2c9bdb39d48a28257221137ae01d98609bcb1c4c38a86e52e910a0638a86cb021a558c140497189ba1662107c971041d37860bc8e8a9bbf0744b6d4dad8c7a378a1dec11b023201c41de4aa3954636b48084cf79bbe) (ReplayFast.packedGroup 6 0x28de52690ce94633234b2a8c44942f1f443598bed16563a6c62149ddae0e053a4adce471cf1255e39b918691c32f944548bc8917b04c4a6a8132913b003c3d480b2906b13246ad482f9c263832403c161146d1ff64cf87fc8fb703643ed420fafb2083a402c18d14610aae15588068c8b15c4322429984de0a6202dc05b15c1200619d8d908fb701344ab471d8b1e1c723aec75d113914162d885048c8b154c322474789a616fa39dc3650e751d161b7811a8d271164071869301611cee0a783748d4b179cad6406d8ada01b2349c3710b31195ea2283528c0b54b43d94561803a15822c8ca770fa629ba2b0c0630229022e007808a857f165c477408b81160afc3e1839527a61d0439c869d0d2a1c4c2dc85bb01ce33ac24595ad0aa90b0e15d92410d26002215fc08b01020dbc1c48395072616e42c882c301b249449de974d2b524f4c15f941f094649fc25342c38586158215fd303057e495a2c8c789122e150c92042c381160e541c4808106ce0dbc0b78657058633ac58a4541aab6198c8d044eb88ea1642128c3452f1d07d637384932b3a1c4a0e7c54b0a86379a045c1cf0c0a022c0fa808106de1654040836f27a61a542ce85b90b76132cb328d752a4632920fac561011609440fa408b8c0a02041b781cf01161a5434e85971a92349c0bc93d32e26327a1a3d4f109f1022e3028081068e0b84172836706de073c04082e729e216e42dd85970a8248e42759523015e570c9e9808b2f1d13ae275963c8d370e0c1cc45618d3602021f7cbd307310d1e0e783ef01020dbc1a383872f922ff4a9185950b764f4c6ba88990a9216e21a3c1cf07de02041b7856101020dbc9e983470162570ca9e985730c11a6e1b793d28d271e1caea814e87df020441783ee867b1b2419e86ac8c0b1e3c04043ef81020d9c0b789f684a31a843548081039e0b9c1f7952312d2094417086ab0d421aa42dd93f10b7109460e783ef0d521a64350975701020b9c128860501660e62302c1cf01020fbc30282510c0f548c44c42518d421a64354952b0d560d9c1c288e104a118160e783ef0d421aa434c952b01020d9cbaf452b82f2396a128c2bf04a1083e34c81d1041d0fbe35086a90d32020429582e507de1814ace83988c0b0fbc040852b06ce53c4301c16f1131158632b93d28a5702041b3816f06de0fbc295429f90de214c14f452b876a37bc41a837d17de1f4c5f643ef81020fbc1b793d3070e195a1f7c6a901020d9c17383ef13ee0b9417094f12c7a16e491c84eb8b761d14726985687df1a84354869901020d9c0e784ea83cb3a2c6bc908c839f0db4040c08106d6073c29581e52a461a943a380810ac20d941c483870c0647e41f746038d361a4c5d48c950e264f4a2b0c73b0e8e180c303860506be5f24ac2958307320c7cbbd452b86d202020e7c1cf06d602020e7d3d312b602041b487db03ca201422c845d0ac21f14295880106ca1b9439b81cf1abe22f492893bd072a601a45ec7db03ca201422e85610102256c295836506d21cdc0e7929330c20ef440a88bd0722186c6aa81bd021e2ad425f495b81020da41c08389070e4f4c45ec7db100a07942308459102a37941de98611bde186c6aa81bd021e3d7a402c59b0fb702041b4856103ca1f1440a87db0b764f4c36486e72eae135a3edd423016202bc0388023049e4a4c09588ee8ac302041b593d303ca02041b496012b6a0d1e26b85ba83cb0d1c3a3856101021a941b2869b0d260dac1c4838703ca47e49e9871307de124c3ed4487890e0bd41798e1f1f9a05e47ef4487890e0be472c90a502f241421a3c34715f519fe20092d88c8f191c0ce81912071191e7f1818b1fa1121e7f28e2302f23f4a1f0d72920c90f6e37386ad090e1c4a1a3c56101020d1c1ed83950c8e054c08b95b105920f82323c0810ac20d1c1ed9251277a0e541c9867f117a0dac3238804917b218c0a68cff2f8a04aa402d3bd283e5eac6f792571009191e1ed83950c8e0b0c675464787b60e54040836b0ac20d1c92893bd072619fc37393bd24a2158404097ab0f8a37bc92b88052dc2124c24f8699094e0d9439f8646900b1ccc1ff467faf564a4c581886319fd0f6e040836b068e22f41ed83910cad0f8667f836487b70d1c1cc80810ac21f141f083db0b750f868fc942d113228245558991142e1c1c33f85cf18e61e5c5a390c287b702041b58347073237bc2b087c5076a0dfc702929307b61a644c843db86d622641cc8def076a2d5c1b497ab2b960ab43e2929305821a6412783db04121b7c18b828b0f1232e418481bd0316201462d8b7487b7012c1ed91cb02a2048c4c583e10cfe1c2c54d48bd8ac227dc8fc84f8868f02041b5838106ba0e141c483870cae0d1a2c2c585117a3b840cd8fe2917b06240c38eb48caf22f42dd43478dd6158404087c513ee58f469991f9044216ec237942d1ba623bc1a3804309260bb424f98570d8a31cc32b89dd12b6290218fc31f0631025604a816c8ac3003c2b04b2581ce4882581c009291e082257fd48f1b9515862b08afb96e202022b0c08106c60dac3e2856103ea165a52fd11505a23efa4eecc7313ba2e4c46580cf2f7927768dd879b22f515864ee83952f8e02041b1836b06d21f1416185bb2b5a34ecc30861b1aaa2c042b08d6918212776040836b27a602041b5859529ba)))) (q (q (ReplayFast.packedGroup 6 0x1e24631831f2e4653c42a48543025231841df802f049e4a4ca0b8ea508e23a8a260cc3116da307458d80b518d20b5499792bf25662b343418c61055251641408c6308ba51143b9836902de2f640b1837d09823b4c2838ece91ab2c6c618836d159a1b0474d97f4898b17d42ce81650b3205540d885b30f5e4fd4468892711a64a8441088cd115e233c451971b086a170446a86eb127628e448484c505520a0404b8183021e2bb48b98b42947317d42ce85b30f5e5c6c0b293f5119e234c95088d1124e24ec3758821119a22bc45184350b8228e41b484c589ee059454b8a872566043c3d28d4f090205fc1ce81bb098928e61b48ab692770d9c49d917306da2aa249dc36d150d24265839173178123562ce81b311735c6c3e897fd0c9d1ebe0b282d51832110c46988d12542249c9978ac3161e45cc1b48bc882ab06c42fa87e302aa1bd213ecc410d6609f237ac6530f02051435986b918ce184c630414598622db40878759147a28e43c692bf124a248c48e8cc310b613b437a87b72b2a255c3d986490f5e1d945ec8c6102c634c49dc85a10c1e051449d81bb1b091ebe5b687c5128631840da836915991bd6190833b0c2e2e820aac59d0ca6059437a861311d61ebc9fa88d311a24a84493815506d2425c959868716f24eb45f247af84fa1ae461c46f58b3a06cc327c1650d6609f43d793f484fb059460c8b610886497495f41b18b3206c413e8a31191a31ac62c8c450ea623540b28779119a234c45792a10a1e614c1b38bef26262cb213ec00f0bea16fc214859d04fa30c46258c690abe1dd45f98c670d925d445668b1b27e61b0474d892317b222ec3e29265079a221213ec5f50b3a09f416a85bf0b3a086446688d311a222bc9508927265e193cba88adb150e2ad48b983671551193e6448c4118aa2b646cd836d16fd09f610c88d1124e09f216ac74f0eb2310a13ec7d11746310a0d8c00f0b3217d42df81b10d920f3c26b86e728ee34e4184421982ca4fd43bc8c2c836316642fa859d036209f463582d5188a2e0c5f782b704320df459642d5a7d62fa41a187b70c9231645d88bef190a0ae408f837b10ce2cb213ec5f50b7e1674327836718d64bb462c8c4517622e0c46a82b50efa05943b089090b0e22e44668abd2cde31fc9c28c84836316642fa85bf036209f41d583670c9e1bd42ce82d50d6606ca16acc9f05a9193e3c1833b27c6193a64fc4fd02ca161c4688927257e4ccc5b041b18362319c3598c5198622e365ec8b499d362c6a4bbcc3118962e848ef8bd8836316740d8852997d605949039173165106c62ce86b3036214a43c1833b0f661d344528165179a2d8c6169207275a1a3401e48a58d664e42294c52902ca2e7c9e88bcc8a531acc27e81650b0e234449392bf0a5106c62ce93eb17d20d0c3db8649114a2e7c2ce88a503625e8461648a589fa05940d8858717361ebe468838b924e2e8a0d8c1650b0e233c468929f124e06c45d195fb114906c60d88be684fb16642fa85bf06ce09f43b2864f07161bd63bd81b2871717d42df864f06ce0e2c0d9464f86760da448a83810f6e0e6433d960d0812492cc1c438b801e1acc2fa85bf0b3a0e2c6168b9f0dea5c6c3748877158d0e2e2fa859d0d6613f41c58b3502ca506c95f438b8bea167435984fd0c9e0e2c3d7938f02a91ebe2fa87c50b7e092436a9229193d0e2e5b0816512ed09f62cc827d0e92565463c838a8ef71acc3bd438b8bea06cc00787c50bea02cc1c2836906ca1bf4a91838a84fb16642fa81b3001e517c1b386b304fa1dee6188b6d18962e84bd0810f257e0ad45e789231c065b342fd832118c62e3463042d5985a0b545b146f5985a31445b184f702ca1dec5e2427d8bea167413e8c2d2e360da4563427d8bea1674a1d827d0c9f233c9c1427d801e1acca2f929f194a0d9c13e8b3502ca2d2495f427d801e0d9cb06943b0d66517c2fa859d0efa193c159873f05921ebc099827d0cba23ac6bf909684fb255c1a482b30b3a09f43be890b0de9193e00787c506d21d2c327877f16122f3c5b0971b152d3296007945f0bea16746528c9f17365c6c1b48a9e994b1dfc9b84c9fa53e50ec35985f50b3a453c9c188d1124e4afc64f946706ce1edc57693e916f5327e35993330deb30ec587811f03f61bd46804c4f801e1b9c34c86ab189d316e34c86a10e1922f6aa488bc8d1f059c34745a58b4a34d21f7c00f07dd313e0fa84a88deb1bd47fe481198ce16b462a4455868611543db452990222d0c5b68b3506f614a222ad3df06861cfc1b68455029d30f61b38b5498670e64199837497a708f49a396932f6d2ee68558efd0312415a5d4cc590b5a31aa5ccc2bb06351fb63f68bb9233522f645e889896e322a4627893118ed29f648a833b07021edcbd58a7c8a0b2fd45fd8c0d1722302c5fc850526c64aca5a4d25d0ef112d660184b5183925de27e8976968f38747f584371fcd274e4e9964e96632cc4b28819703263af2598d02f21d92bee6ef820895c32cac1be8bec956b2b0c5638d9b152d2a3e5168a8f17fa2cc2547c6f5145a2ff454d4805864620145a48a8f1fa52aae4b9881512b50b2e1658f6c949b2d84b088b8094832f0425a8bbc946f06645a4405180a228dc0d28199035a3b1251bc051149a41140d08eec80a328dc5208051207529060c681971d99) (q (ReplayFast.packedGroup 6 0x2ef2371d199231214247d344818dc623f20a2c14516550a3e05a88491146120437d828e8d871ba49cf946307ca607428191a88d6b05a43ac82b7212e00f448e868d2e2d02ce05987b28d1716b465545898b5e2c1a2afc37f166912ee11f982e887f0dc4565441d84824eb2052c05f014a10fc2c7841d17b230c40b18371159a338411f84b5b05e5e8a20ec371096a163c20e8bbd156608fc27b87bf06de00eca1c8b4f1822043c9d682b72f66259c43c94010ee2302caed8c0c883b12d40b2858f2c82233445784f706de00eca1c841d021e143cbf388cd10b62aa456d87950d15107601d836f2c82233c44d841f152e027c3618d6d129610745bc44b58b1e0dc45e48bf90d8e2b0c1b7868f047e098417f8b610dae4eb414a876910f61c4c2588510883b1b1c3b4841d1a6e38dc2848c86887f0dac02f441da4e257ccb054373a9e20d4a052c05f0b1e0dcc2ed836b083a05bc01d8c11014a300c5de8bf902ca5d3c5fd8789096a0dbc5a78d8d2f661e444c5441d883a31046338beb02ca590446992a106de0dc45af441d82de00ec20e8c6918622f640b18cc10abe1e241b7837116da363464a8ce1021e37fa20ec6b5096200ec0b2841f083a0dbc1b89439097613dcb2088cf119a226c457885b087e027c5548a972f66043c64b44bb97922b0c34786ef04c112d61b895c2883b00ec37f43738b1e0dac0b785f50b3a10746018bbd160a2fe40b2837d27ea234c95089112bd22acc1b98b4e883b1c6c2ce841d165231046338beb063a13dc120893e883b167435a84bb0dba16246188bd90f82058c120855f0b6612d420e8c1c8abf1f04625855f1a42323cbd145898b3a059420f8589119e233446988af25421b7435a872917921dec5e685b3148259245e0477b9b360dbc5a147298482248439482d689772c6c5878afd09760dc4543471b80761bfc644441d816a107468f88a08dff31a46088c4316562fb40b2841f15c21ad427b86dd04821c6cb2c4145961e2bf41ac8aee80bf051402f8c6a8deb08844c6832e88671bfc382927102de10cc4be414582aa25c402f81450dea31220a2c05f18ce2fcc63386b30ef62fa43c181448ef7319c4bb83670ef527c606e932480bf05542cc84c900be12c46228c2902ca00e459641f5a11e1e6c835400f801e07d20e7c00f039d14c6007853089cf003c2734951801e2542049c00f01250cf6007833c8613003c1844991801e5b821edc00f07b525f600789f092f7003c6c44969801e4cda226c00f08990c2e007830a9277003c4be492d801e29e2134c00f04d109de0078276922f003c4b4488f801e223a1e9c00f07a5243e00789169213003cba048d5801e31ba45cc00f1b0122760078dc0910b003caa54877801e58e2422c00f16c920b6007882c8a1b003c28640b3801e02ca421c00f132120c60078cd685db003c1764829801e3842410c00f10851fe600797568fbb003cbe84797801e49aa3a5c00f10ed1ab600792448a8b003c2a24683801e34ea327c00f2a55122600784888ac7003ca9c4529801e54ea05bc00f016d141e007953689bf003ca4144d9801e20a2262c00f18551306007883088b3003c6b84447801e37421f6c00f121d0e8e007942e81db003c0764341801e373a192c00f24710b3e007922a84fb003c356424d801e1d2a02fc1550b32116426e84d909be132422885db049a137426c84df099205bc0b28325059e017c1d1827d06821c443c48d8c80bf306c847864f149a2fac62a805f19110b3e16783a38b5e3172167c2cf188622e4644432582ca05bc4b583250746306c3c087b30e9a1d946949097123a232427685af18322f045aa96150d1a4eb21d1c64f0a510c963c682cd27ce4fac60d83ed03d21c448228e3b211e41fc835908301960ff4023857d05d60874826424d88ae111c1928259049a0e8a238c16508850e8e1b3827d06830d045d68b7f184a32243bb82b50b5e242a1a0c6b30fa23c84613424d801e1f144b587810f6e4b8cac983410c6e189c356886b049a333a1a0d32925f50c961b382db9836193c620836907450b3e84787970f364254835834112c90966160838108921e241cc83170632049c54141db801e1b242df81db085234ec37384d7110a516469c88890df9076e00786c90b7e0c243738d3909ad06c642296ea82ab0554622832518d606c42e085f50b6630a4b5788d32542076c5f791731659076e6228c6b18525abc4698821119a216c45788cf084605942ce8c8d0ea613dc53a8a7125da0d9c1b48b8330a62b743d282cf02fe060c1fe85630f3606ec68b82db0e52076c12c87f90db624b43ee432582aa166463581b125da1e0462284f70a2e170432985f50fc62e0cc29859d18521d840b284232d5e0b3c46788cd11a6330c45188af25421e941928bb106761edc3d986490eca31fc0da8add06d22fbcb8f8b2c864b31145c1876109ee0ad49ec8c85077e322c19293b917dd0efe3649476864b1f141fe985317061e341928567117e22341df8d4f16590efe1ce83d4864b003c09a81b9064a54dc7b18623113a28d20aac155098a312400785f50b3213140d885b3183a05546348c3125da1b2458d80b511aa2db408784c1124a248c48e8cc310b613b4a06917317422f641c087c506d2583456686c117a6106c1df94590dca1dbc4bd86ac877f0da456683810582) (ReplayFast.packedGroup 6 0x1b24b1787f92f61029e00a959909ba08bc33a82a502aa15b4aac8071079e1e0c28387a7014e19a4442896d0b0e48c41dc831a82ab05542fb42a5ab3248044eb8154845f08bc4cf428d96aa20940b28c1c84e334b46dd8509236908be11797b1002a19a426e80210462179caae962e84630cec035422f8f0600543398675045e261c118856d2ab20e3c14642318f065144117c0150f4e1ea44cf806b80960134535401580d6267cbbc84dd0d3e005423486c908c6019c010822f2b7a0f1a117c06300ca019c138406baef2137434f801508d21b2423185f70aee15d41178065004253cc138806a845f5de426e80150bee15dc2ba82a50d3e11a4364846301c2275c11795bd078e009ca48401f96aa2db477c8b60802b00543db977909ba0aa41a58230802b1374364870d2ef215dc2ba85d90bce0aa41578717055a0124010801f193620241e3806b03da0d9c1c3801500a108c6bbc86c90e1a0f14acc87b702aa08d40338021003e326c1a1880904620f1a1e2c39726450ba600f802100ce0f14334806b04621edc174845491571edc1cb85f6914b058c5ec48a1921e0aec4b1486d8b5a3012433c4d924cd1dae0b485af08461daa42cc0a50be12126436986086b326241ac898090634b6c44245ef814a17ba402c3f5086e527468a47f18bba176402f47e980964baa3e0c8b90f631e042dc4571aaaa375c2b885508f5f30d42b68c428f2b1364099477b8f021dc603687b28eb3481c11f8cfb06ae2344455467da6f2163c26e97b10ed2367cb1787150dca557420980270cfa01cc90c46ff8d8e1f0c9bc858f2f621da43fc8d9e8aaf32ec2ab429391e6219c3f8819b05251b6e36d88f68ae7343408991ce89cf2cb4222cb290fa22caa1e8c2e70f020d0c9ef87b10ae649ea12ccb4511fd06360c68f6d1d32068c7a5418d831a3aa40c48f5a831b065c0c68e9681470b2c05180a503cf15ac2b791ca814702943e382190596079c1e885e519fe15ac2ec87890dfe5ec4372844505820e0412c960d25260c7c938933901f6028c01744458f125ec434e88210e2a1f1c0b784452f621a7470b8815014e01441a9853309cd11160b787c718661e243e3844506a614cc4878374888b1c543e38815017e04340138445070a161e5dd837487a3135c2cc41e7814a1794165856f0ad61c5c32491cb0bb208643e3859909ae5ec437281e718d2310c5958baf184e320c68089b92d5d0ace2d78c2683cf15bc2b591cb09ae1d64bd886e50e2e19242ad87bd0e9e2eac3b881e70f5e13dc159853f0ef60d4c1e88e090b0e0c8452b477b8ef61e461b3942c856715bc2b591cb09ae1d642b7856b23965ec434e88210dca1b5c26b86490f8e242c159877b0f22138405387951e425abc36088cf19b6575c56a4795ae362ada3c8d1cb00fa19b411c876f1c12093429983528ef7135c40a93390e21079e2d78589172a306461184f703ce30f23b8c74f174230c46318b1b1a0223b43f48859265e5034566836d16d91d660b7838307320c8c028937526a91ca6b608bd88de7058c0b28bd88d170544a4b857f304e106434f44c18bb20292255cc490d162042205c6e709550e9e05c984285b7560c68342cb814a0b2c10c83a716de17942ec87c70b321bcc3e283670e5249c49af836318920b6cc2191e508161302394c3812526014412780b88de7285c3b843a7814a0b2c10c87c716d22dbc2f285d90b320e9c379835302de57cc1c083690d362c0cada87588de72dbc0a8812d0afe1bcc01182e3055248621d3c815017a5d44b01945917b90b2e10c80a50596156c1d38bf30fa2315c6c78bae874f1ca45d642cb814a086416583a68eb3057437942cb96de17643e285e527821f1c2cc89a5183602f41a995432be61a6c15495b50de605741b390132b9625241af82cb15560b442afc55f15d91bce2f295e50afe202420c94708d371c54aac8e08874f02942ec86f284330e9c05285750aee08642b685e50f8e1a6c3b8875918622f246168b0f0b5a5c623acc7590ef62f345ec85ad11491dee3598ba302c624744648e9b16263a6c3bc8b1a8ee32fac18e8c41165209046b58c668d370cec3c187c5070225b448a8399110a314c0968a830eca4a4c01580e129e61bf42cc4219814a15b49e087710d3608642ad877b1862363c616477b8d66156c1b3942d2f421d643bd8b63021e1df6b9292be8ef71df408f8d8f16da043c6658da884331dc435980a50ada2e845cf85ad17360864b8d88d1153e249c1b692bf16691dc61d380a50ada2eb42ad872998aa363c63346f3a7820e0c0b783228d3702942ec816f0ada4f041c18322874f0e9c32f80a50bca15d42bb87168caf1cdc18b45058f060b9c44290dc86470c8c51b880487db31e445c43a7814a17642bb85750ada17941e791cb0e2e0d14bf486490f4e1eb43d083990de620b434d8e0906d20d9c1ad83ed074e13cc4ac98270a0a195c086450583e223ac84b89230f7a14145cd8b6118722af4616450583e223ac84b8925253e14145b88c208d3702942bb85752396179438b87ad0d361bce05285e50aea15dc8e587170f5a1e841cc83cf10620e0422386f30576265438dd70706351bce2bb927b0bca5fa467f87c706ea1b2c37f80a70de60aaa37fc7c70b310b3e36582ce8cd746a4c0d802e8cb71b14a8c865b1b5e19ac91946ef91c2))) (q (ReplayFast.packedGroup 6 0x97c08f8a5d058e2702026c3351326164402680490bba0e5428f462986d232622fec591066a007400d8049009617f42ee816d162917f62c88335009e012402580670aa23774ab485eb0b3f1084508459180c601840e18335930a0cd22c2c01d003605ac024804b1376274c0be835f290d08d611a8558869b064c771433580c2006c024804b066a22641a680ab1406167c4ba809f147e0594471434d8092012c44c8591148e0cd400a872514de27040318049009601941a689b1064e16122cfc369070516462c8862b066a06f4650859e8b230d643e38591009e366452e4335866a4a4c19a804900960d7444c433593d20cd4024804b11320d4c537808b02c617f41c3838500d216143cd8993050e3b4c2ec88ee866b012c02489e902c60bbc1ac87c70dd6018c00e878d066a045c1ba8a1506760aa41298a7b0b0a01a437a81bb018e3b122fec04d0092012c2cf8fcd031e3b1a2cfc04d0092012c2cf435986b20dac53b435986b200ec53b435994ee0dbc1ac82c713d2264c4d88a6f22e621e415b8a5d144e17f43b98fb7147d0d661b8897506de018c00e801b02d6045c030804d0092012c129921913d20d644bc837d070622641ca84b686b30dbc030801b04a648644f4806500c60d3400e816b022e013402483830c520e541bd84b706b118a6026804b090e2d5a2cfcfdf1dba066c81a43358f060cd2281c6bb0d35139609d84e4899f1bec7e7425f809e012412f4335809a012c19a44af97f627d449889ea86f3013c026804913d2264c4e08ca114220de477b912b08ea44b219ac33517310b1e027804d0dca573a080c101058e05aa210cb33236d0e862d78c6a871f1d243a083331042053a009c7850dd249fc56b96b5045a1064009856f0742133c03e8ddd094a036c1a24013871e5dfc0a88ad72b9a1ba456b927f045a0e3cbbf815108421e9c2818013095e14fa281c4a50d4e1f721c7cad7071e01b4ae6438f8a661d04374842100e2056c1c784a507ae1a5c1a0438fa5aa1d0456b927f071e51f438285030b2603a2281c20f09110e3e3a0873515ae5a044b784290d9e0e3a1d0c42115ae49fc11687850dd25ad42b693210ade2b4426784a507421a5c4c793030e6a18a2210cad724fe08b43c286e92d6a50742cf85010a0615bc21046c395ae49fc11687e9024e133c36147978a7a0f5a386c889189d1a6e27b841f26fd13062ee84c08c9f47e44f3464194862b8c4ff463da0ee0e248224637a0ca40340cd8f0a8c4725f448446138f861b1c3cb418d86a653c40c6453f90ce14fc9e045f5ad761eda2c3c99527be0f3c410457781f64ed2272c21705f2359224ec40102921fda24dd53d00da47ca246d2730c811156246806d1269113eaca8432860f18dc24e830688671f043e58594881710346d6863d19b90fbe3c087b3239a564a1e9c06d08810f160368582877f52141eb43ad882e235a1d2c027074a2b7a1cbc9c51d810e3e374927f04fa49f4beb433f838206fc03e42698e1617da11ac35f11dd01ae2b6878100d632d439a8cb30f6e08d438a84e309ca25aa11ac2690ada01ac3db82350f0232d439a8cb30696029465d88aa84d315b403587b7072e15b403587150bc609a2184c33f024e3862035c03b00d50a9635f80a791d6425a035c0150b320a942b681db0ce601ac32f8675133e194c1b481550866570c2728cbb12d6029ca7889f6854b15b40ed806b0ce619d432f899f0ca605542728cbb0ffa25ac05381270705076e2699786814f38640af962b07d101ae00a86130c9215b43f4859d1406289c51f849b14a90056053801509ba0f3c0ed87810f4209dc03585bf0be901ae035899e84ef1b2421486e709ae193c13b949080d7029c0ed8781102a01ac94894210b7e306c4c280df00360e3c90c41db814e0f3c40a81db054a01ac00a84dd2b320eb42fa81550bee012c00d804f00c2261422789e724320c241b483b987060fba1d6c1db014e005426e83bf079e037c1dc85dd0b660eb4b178aa12f620aa422643ad8cd249341d68959029a244a1dcc1db054a09a63f4899e83b70a9426e83cf04d2076c2fa83b9130a267a1dcc06b054a137413483cf03b617d4053844f002a06fca1080df102a102c60d86730cea32641c7c3690712169453f42698d9213741df82a50bda125c1e7838f04d235d21c7c4dd054a16fc2f643098e0209da152c0a7002a19d4339857701ae01ac3d383cf10ce15b426e82a52aca2d9c26b85bf06a61a6c0b742a5814e005433a86730aee035c2b692910b7e306c15285e7130a1802152d2910b7e035c117c98506a5029eacc878d014e08bc4cf80150cd21e34acc84dd014e08bc010955d072a0432117c4dd02aa17d42b084dd0092293c0258623252210d437585c10b7e261428b838e814f00543348d9f09ba0efc1e7856d0f421e9c2f388210bb22f7460d83ed0e2101ae03580a70f06005433a866909ba0efc3649599079e08bc152815500e215b43d387ad10420c246cf88850bb2306c48193b70e2101ae19d83b9014e0054334806b0bce367a1dcd29100c60134010804b014e1e0c00a866909ba1b2419d806b0636367caae856d0f4e0b0415d811b0bb20f4c60d8710871f262c7218a9a814f029c11880a7009a00740108049009608bc3c180150cd20f3c2b6955929e60c6c1609689071e17641a9438f89ba) (q (ReplayFast.packedGroup 6 0xb5c46e8c4485af05943af93c5199a249468484f30e4613f494f859d0b4616bc6168c351832004c61d86d90c5e0f343e88c430f5e1e0428140138026518a10fc1c9043e31045fc82d7188a095456186cb0ebe0aa49e2891d02ca232468484430b4630646d78c3485af087c30488dc843f072410f8c0f05ae10e4609810f06d62ef44b3835088731ae412a8f2115660aa4bc58bf485af087c0e489ed180d0956c0092c4843f13dc0e481e1876e4a9c47388b30f4907265a78b6103924a9c16b88de83932d3c5b081c9119e5dba0e4c6490c122d8444b86bb076e107c4d589af1986226c973843923da087c067840304aa072441587f503c222b416bc8c92edd09565b083b70d76226c20f8439096217ec16b86ed0dae2dfc31890211705078627b83b71c92050c28541c9839209540f0467b80124db418b4629820216ea2fed42d29c602922ecc1653075155e42781ad239d03b613680ec886305bc60d8d1a86e753c4410811b0232155403c934e84fb358c1b98d1a8497092c218827c8a0716cc2a744e38b4630d46368e29180d123660a85c50a0511663c4890e802f005c37285fd00e6155a00bc6e509c6005a217c5910e2a17dc15782ad00f90f4e03285f284070f942d980130d861542009c5b307ca004a094c6a10d3203741a040e192da245419d838106d20384094839904521a9c664412981ce05341d688e9082a17ac1e940e181c2080c0e0849b06761edc48a845904061f143c182c12b2a250c8fe8639040a038433d803b038225b4a7880df01b21654094959319aa0ebc0fb41298b7616e40948628840724544b694f101c205341c082c1091a01ec101822d11d201b466a857b06ca341c2f385e10d42093c05c842f183607da246c96d01c2053448a833b0f060e0416085d906ca5eac35082090c4e123447445d9829a1e0c675807d0f6e189c61f445986760e044b680e105820ac466a806d2b1a24542c88783277a30fa158c365072a33fa070c96d122a0cec3c18381073208a4368845911d201b407082af24e6366472840e188b20e0419d88e900da1b444b68367122a0e64114836908120ac403e80e10e1a176462980508e1b47e462989f685630e0419d845911d201b448a839904520da48f982b088b31b444b687c50e1a01b422c812c8e1b0cec1c08399122a0da4368870504520ac43e2878305820cecaca8943122a0e041cc86d10e0a19ec1b4840912da0d9c8fc803b23fa038410286390e2e03ec314870c8e2f0554732470d82aa56544a08c528e0b0abc1ac46d1922a0cec1c08399045225b43c1836900e20544b478a7d2b1a30fa353c1510a3101be087806e84ef00543689803014606fc32d41018d06132c13b870d0df9006e00d81008983006c260430980360c222f7c01b0bdd1a6e00d885882ab006c0aa433f80360cfa309c01b0c2519b600d87f08147006c05143d180360f42335c01b0cd5196e00d865a83cf006c0f34219803608622abc01b0aad029600d80a48597006c165405f8036017a16fc01b05bd199600d87a28c53006c57c46278036189a30ec01b0cc917f600d8cb68bb7006c336444980361122082c01b0209172e00d8bfe83bb006c0ee459f80361ff22c8c01b133d161600d8d128ac3006c4d3451980364092257c01b2ac910ee00d8a628783006c4b24359803649ea19ac01b0e2d0ba600d8cba858f006ca90425f803647fa118c01b245d08be00d921e8367006c47c40ab8036482203ec01b13ad019600d8cc680c7006c8ec406180364692017c01b005d013e00d807c809b006c4b5404b8096243446d404b916e3f92024ca670c3900868c885cb219900760b387588037006c027802106d6288a00dc04f0036165401d804f0116013200dc06300c2013c0e180490096007400d816b11dd013e027804d0042007400d8049009605b444c88ef0bb632040d9404f809a177412f404d809e0134032843b00c60184024804b03860d4c2b083c12b5e1612027c01b00c2013c03283a70156013421d8063003a0124025816d06a617a408a81f6809b013c025804d0aa228bc0278065045e10ec026804b046217a45f891b30a4240b2118c04d009e01240258b311696146428d81971d7108be027804b009a154451785a7148d019e84486fb20c10196027804b009a154434d804b0092006c00e816d009e01342a8806500ce423c7ed90831dae147450380b51305019e0b281631399019600d801d02da012c024835300ca15842fe406580c2018c03280670c5101360318061009a070c2f585e70092013c1eb859e809b0124025822e80430184027801b0042012403383350b22013400a80ab046217842f585e71bba10841e189eb0d4e360a118c359066a018c2c8804d00d600541188369058e17a4174862106ce06dc382816103e223ac84b8927103e0604492929f003a045c02780490bba37746cc86a707260e54af68649095e027c4aa8271129d1c16030833500c61644026801b002a02ac11882c706ce007408b804f009217746ee86a70bfb0e242fe46a78b220134035869b942216c451745fd8092012c53f880713aa0de60d38fda8463013c2c88049066a0b1c2ee8ddd009a17a41188d9907060de2163c33504bf006c00e8049009605b4730404d809a0e2419a404d8bfa164402780490096264c517804d1bba284405a85b11d82) (ReplayFast.packedGroup 6 0x6fc00b876f0e2a0434a268585111255744ac802b24e24a4c9da85510f16306c12687ab13aa0a3423a839706b6069c8c641838f8a2694364955708ba56145338027004a008c94981f3276a0e546ac8551183609c41c9828c8093070426e87c51b3e0124aab844d004e58bcaae83950e29017626e87c50bce367c024955700ba1132031c03d00260dac02f801f09ba18243b7810b0f8a13dc44b85fb02aa156c03180a30cda2b745969853134a1af411e850f185229cc458406389ba1f143648d731b3e5ddc2df832503ce018c38a863508c601ccb19955c828f50b4a718154803f00f400986090b2a02046b989b5003d017e1b587c5007a004c30480150c521654c0189b506d2007e00f94e329ba0ef4686401f82163f14bb398530d72007a01ec14700be060c01d937b0216017c00981830392051c35c83690de6043c95f803d123a249c21189e31192207c5e08be127ea05fc2648729036e1f8a0c1c24500be00ec0c181e119ce322a0f0c05f0392091408584f70c12225c12d4183839209140ef86bd028e042c0c192c5124a248c41f885b25de08ec346823d007a2bf40b0929315de0ad4a46418380be00ec0e4824503be051c304810b112e2fbc6458b2d030631d40f08c852a0203845d841e1807617ec35e8c8b0dba08f41698c29054a00ec27b87bf111622ec0f081b5176219242d1896d2d9e2b5c08e83cd18b2157429342d38f7e36ca152c23d107a4bba0c1c05f0026566412281c9028e042c35e84f70c12225c2fd87bf04b62fbc6458b2d01c226b411e8d05176220f441c818319460784614425b821e077c12a92c52e0219244918321115e17d2122c05f0392051c304810b112e004c56c8aa90d62096cacc8add257e09140708a9e84b72b3c0e489ed0215091627b87bf1246247455e93fb11922b1c56a96af27de2ada02fc2450392042c27b8609112e004c12d8c8b2c261ae495f93891246247449383ab115e232440f816513c63c8428793f502fe6184612855b0b3a06dc02f883484b709140a3825b0026042c0e48245138e139c16986550fa20a92169c165021e1ac427b8c8d257e2494790883f184e26b42648adb08fa1d2a152c3691a0a2b7212dcce517dd09160e481470216004c304810f06d62fac5f686f302de1954122858f1eb2424cb40811a848b352c5f0421f80762fb20d8c4c9036107864458abd036a5b7462c41c9828e2d0c5bf810b00262bb40e48b7506d62e0c0f08369152d078635885fb047a5c6c9f987d10ece16b44928b8116aa2d8c94f93ef01c22decaf58b3483931f541b58b8283071efc21186da828f051c0b4810b09ee182444b80130306072415b810f1396081c4f18acf10ae22b4acc8d1719a6143a0e4c147152e2dfc0c1810b069e05bc0b480130c1200ec5c086550fae612c2c790932d0224f408d81c90832571c6be962883933d6484685090f3641f42c2906883075d540a3c10b06e2051c5bf8c8b0d721ad20a3c10b06e207240a380130daa05a427b8609112e17ec35881e11706614c15b8207102e22b40c1817f0a1e025c0db855b014a2cb4b33876d1851081e46484ed2d16090a0f0c6b10d6a3a6c57641c9a7ee278c46896130716614a0a3cb7518e231d435886b48217182408582ff043e042c5e48b610d72081c587410b96c2004c1b4836b188a2b0c35c92bf02ca095448e864911921de42218c2d18322b5c61d864b250a3102009c10b00262f241b481468217042c1db81c903c22334457822483c35dbc085c4f70026051c0f0864903922ef43e282490216182c0b2825b2d5e162c3bc8bf508362fec4478ad70489096e4688927257e0b5a122cc0d0c96303a085c013177a072408584f727120b5a085c6b905ad004e0f081c90026183408588ad048a08945fc42458216247445681e1002618340e481470c120a9410f822589ee1e9210fc3711889042e0e4810b09da1074587410b8392087c27688c917f24eb434682428027004c346810b119208945fc824389ee5b42112c10b00260904587821f91925a1a085c0130486091434381c9056e07843af88df102e215c12d861525624b9c1d983b1144a059c16c82d30216042411287e130561f9a009c1c9056e07843af8609090213dc27e8bf9185a107c10f8857123a0a946228167275a0b4c43e832111a260ec2718e2f002617e2240c21f0392096c21cd78110fe4eb212dc857056e52345fc421f839213b49d64147839218240a382ff043e2acc4e58bbc843f18240a382ff03921fac304814705fe0edc35d84f70392096c0a38aa90392078430482ff043e1efc21c803b15b510e635d86490caa193456c8ad50d8e1b946788631150e2adc25882410901087e3af821f0d76077c21c875d1bd510e60ef86bb1b0e1d7463a421f95862b3c24685c91829051e0f081c90ebe0dac10f8bf9140227f45598c1309ee043c35e81df02ca278c95f971b2e0200f44928923124e16b4112868d107e22bc40f98250a1e05fc0a38d96843f1aec10f84f7076e1fac12dd38915b9087e5128a211586311404f81df02ca4f149d189250372226c41f96ad04c6096c11e893683c307240f08bf9021e087c559896704aa2ef416bc36b1825087e0f0821f0d6207245fc8369177a1ad41b88c1283c3072416b84f703c1004e2ce85af02d230642c584f300250b5e10f81c90c12))))) (q (q (q (ReplayFast.packedGroup 6 0x7940a68fd900f2145c28d851d212214546ec42a591ae424a0c1c097020e0a941ef80c303050a96083809713ee05ec06c839307120a94b12880d03860bd40a68fd8854b041c04b82ef13ee0a940f2817b05b20e541c983892c86589440680cd05e61e6c1709053008e203c6ec955f0f6e29b2152c5c1020e025c4fb817b006617ac2f08bb503ee0e541c98389019e590cb12880d0df6050411081ab1fb2508429e94db2101060e177817b020e025c4fb83df03060c840f285e103ee06b41524321820e025c0bd82ef03060f7c02089f705b20b860a185c1020e025c4fb817b00660e541c98389038206fcb219625101a08843cd8d9705e65afc849905314ca1f220c1c3df13ee4ef49288389101a2c540d6942110c642440c18539176a173c0f242d98a2e0bbc08f94211fb10b5e110849d0f364c02169c097020e27dc08e8e60854b0e2440641d183a236b2132c1530bce05ac410422b860a08aca358a5280c30184b65421385e6099441b821284d71864bf941cd839a09acbf942718dd625ba137c30b27b50726119861f2b4d03d607a85eb02b60f1207ac41501e9014e029842a831f17a4ad8416b8af61e042c1402dab7600b46d640f58bd61102060c0231c35006620a801881533e9c7ad819d1e8d021603f80a9018202140e48e44810b01fc9ed80c104de063c08580f5010a05ac0468df484df388c0e4c10b0109045608a81c90326065c71188151d6d07264b988151cf104568678fe51c8a06a440a8ee2818302a49ed807f0f1a00c408a80430392550c13790cf000a432c0d4813d0a363b8c06082d32a5a42e2137c031037606e40c98973233254b48b7827104de0884ad9914884e310041fb9193151a4632137c043054a486a060d57d01824d7a0e4c07f27b602a408a804300621e340e4952d04de001485c813b2a86432c13882d32afa4a3c08f886f29ba0b3419642d3843a0b4c84d42718186033c77195b9219109be01885592b724644aa1952d22da06ec3c691970802537416682eb0afa087488541c9aa8654b422741159fca4064a969543089e03d480d81971d6e02340b5810b86ce5372054d5e300fd026e8b781a91e1501fec30803b00fe165483a407f815207241da93db022a01fc4bf90b880ff072405483b504e24f6c44c81151c8a09bc00298610f1a042c04d807f11863f9444c80bd0172127c01190c72a161594504426f819e56a4864409b9fca04ec722803111320ed4175942d14120b4c16b80cd013642ac52d826f090e2a7216bc005008655f428b851d02360464863807900565422169c221042e42ac52d90a4822b061c0bc8e2280ff3f9403f909a821702a40e483b530c201c49ed807302c6042c283811502361dfc014834306ce082c1f0848717110a0639f82e112d10726054986100760724a789421029a070c06c8245051a16548ce41c98f1a072406c974d03865d84ad68281026a221cad484070166010c1698e0b1cd239d40198401072a397411080d5054a33ba169c043006205ec0678fa31f260e542008f87261a0884152c11f2af902ce7a0817b1c4502a60b180a9102a4ef492882c7029a08ec15280b30b7102a60858815054a014444c81f901665da4a338131026622f403b80710052008c054921d0b6e118446a8bb9029e1a8492b836515fa2cf439584be854b4f6c4f78898851b068c750828382f637d2085c7c502150a060cf8f4102f620547114271a7b60c8cba680d9047729fc0f0c1e10346067c75b41e19d9a06a47e941838116060c05988150475060e05980d92ec233acad681830479062e110957c8167078444c853913f20914c3080b3007609c40c581951d2e3b5461a859b0a12117476742718076226429c89f9164e30d42848a0f0b36117481e81a11dc902ce0f09861048a226429c89f90a9607e41388b271a7e02cc61a859b0a121174862427184e205dc0c48ea084e307840fc9861048a226429c89f90a963d4c68e827101671d8c0594271986a166c284845d20d9096e50c818b032a3b2a122c1e1047708ec4fb423da8922e9211dc201011507869de925130c200ec0368393072a07842a48ceb10c6037c2ca880d2c860f7c6ec81e5176a58945c98289034211d41108149101638e20f5c221128d0786c3081c98076393a0c1c95728e9042e2598d1c818b1e0417383430ee1018e0858c3880bf17a4052405d96f24da45c14049984e1f4c614401f807a004c304801f02ca05bc02e80490102017c2ca9091300626d202fc609002600f400f810b02ca0174024808130c205bc27b88970f8626944da93f521222334457805f1082286c82284db0da61c3c287405fa9c6190c7ad8e2d211d01263048013007a007c0b2805d02de1bac21a84dd00be01241b8858f0dfe19f46cf90872c5e205498583910e020e541de88891daa07ac67b8a892086376c84080c509d5017ec019751098235ca024c013007a13740a3801f0c12042c0b2805d02de01247aa8f5906ea13041548f5b05023d3c40a8589012e3a5c23b8283178260bc5aa405d82de005401d8595079e18a484889a513690126085810f30a60e6c5aa401f86d2017c1b587c5007a042c0098609003e13740a38063038206fc02e80490cda2694a0f818303921a8467f86fd28e2104c24141c9872a13741b5814703820174024866d0f8a2694a0f81830d92) (q (ReplayFast.packedGroup 6 0x1c0415782ad05d604041c383cf0ff208f40428ce8820301f405282690f6d024e1c88092815b16940b94093855a0abc30e83d1079e0e543db8359015a024ca6e815f024a05b2056c03b05520abc1e88375072a0e1c15682af0c3a1edc38583590e0256344ab95950f024bc41e8806b079e0aa401d836502b20bb40568d5d093e04042a482be815b0e5405683730baa0912176c95706ca093cbd5878110d637542ca866b136a07da175c3872ba6268407082a905cb00ec1ba42d998fe007c63542d78d92118a152cd5117590a864e88b4284df097c28c87b68143028464442178c4e1eda0c3c7d50fae087c5f7417985f605e47bf82f91e8105e617a82f31e7905ae551832082b34e9422641398876097c2f6411986fe2eba07cc72f0cad03c607884e681ef221c3cd8ae081e30c741be8ae10fa22fba068c4ab1751033e2ba80548197000458a40558cde1eda022cd27006f1f14379402b873e0e92000c81501de0cb400040038f3615a2000c03701de53c47ec8e39208600ac16682eb05ca412c8348045000226641779315210e08740658139008600c469395130802033a000c045006e03bc01582e520d20bac825821d059a410c69394f11fb238e4000908700aa000c067d08d104208740658139008600c4a8983f508064204849853b0815015601b8001008a03bc01582e520d20bac825904329e23f6409c804305de0154012802916fa02e202ac037210e410c71c8031248e4dcc699909319f2095c20194d28003011401b80ef00560b9483482eb20960874a788fd900020bbc17a872520e900067ec84932122123c840852101ba11bc71c9043019604e40018001211a0fe40ab81eb2125011601b80ef00560b9483482eb20960b3471c90431a4e53c47ec81390086414c17c8055211a208402280cf01a2421a067c0cf07e20fd41fd908120fa14ec1cf953506b5033e10e80cb0062544a022cfd905f2410c0658139262a421c02283f507f6420483e853b270101567ec905305f2087471c9043019604e40018055262a421a02ac401008b3684936905e800738e482180cb1fb211bc0019081093e2eca015c0ef1caa03bc08c803701de349c01580f901ee05acab7804500aa41f42fb808b019e158c4a1958a80ab00dc0b5956f210e410c022908d0ba203bc71c80cb29e23f6402a8e5701750156237849f210214744024045a85a03ba01bc159070a01540228179011600dc07794f11c32127c2dd4055808a0d1c0bc808b01e200dc3e780ef29e20a84ad4818700f201c410b851d0a26015210bd85702ca311a0c3d23f0f6505e61a3816b81de53c45d940f1868e03bc39e815910c21cbc13780451766033e3d8808a806f01141a3886101de055c4108037082a05aa01bc0ef068e21844108157008a00dc02a853b16b500de1a380ef1052056443088210e5e09bc15080452c7a00dc28b85210b72343201bcbb708aa0b5c1fd846d006e04ec078804310c220840c38e4b13b6033c5fd84e5000e14dc16c8d0d054a5362022c34710c203bca788045262a17dc41081790a6e2eca0bccc1b0b7e3432022c34701de53c402285b3176501161a38179008a127c2f94045868e0114b1e80ef10c253c4150813b02f22edc23780430b8201541fa82170a3a1f3c17681872c7a392c01880cf13b612f4152899c85db055c34c869108225e4c3f2421787ea0d1c07794f1054204ec078804302b20ddc0c3816502c6392c5148bcb019e139416c82a5162247a425e894506d22b120bcc0ef068e53c4068c4931765015686f81791d0101161a38045262a17ccad48347008a17dc1a380ef10c2208429b85be808b0d1cb1e886102b201141c5805505d901161a38861008a0e5c2fb404588de17041a3886102b203bc41083110f061e1c3c4831305b20a84022821702760d6c1cb8bb70716127c251800f127613a41a08d3301a224e437d88b511950e2e1a3886107160e5e094848887170d1c2f9435b82ae57921a3c0ef065b0364ab587fe854b087411082a514b634ca190d1311546406417c916c85c3058c41d42d98a56429a16bd0d702f239fa0acc159068e03ba152d09d02f2394a150ce2502f23fba0f5c41911ad056607786f3022f03640a983672ad6045a077c9f701b203bc1c4880d033a04840a6815905de55ac095415993ee03bc06c83952c860e4cb128389101a0674090814d0386170411081eb03ca1e6c0a4832f10de21cc44988c705422ed42f18158854324ac6c5846f0a2e24120f5c9f701de03641c4880d033a04840a681c30bc205660d281f682433d140bd8e2481df03bc7ac8e39030627dc06c839507260e24b219625101a056409090930832104c20b81e50f9211b45da8509086e2fe2090c9f701b238e47ac818301de0e54b2183932c4a0e24406815907e201ec0908fd90282033401886f70f322e749868285008e414c3ed8dd882b3050411080cd009e0564825896104ae21a4437883310a6257c15090530dee0a920acc2270466414c84982850dee1e645ce412193ee0e244068043024206ac0fb41219eb227dc71c83932c4a05041ca9643019a04840c180312b5217845da82d703c9048607787b513ed03be7ac8e39030627dc09a814d02b23f64b12804301de0b64090881305c20e540f5964285c327dc0ad81e508020fdc8438dd9091e4c5216cc9f702b6) (ReplayFast.packedGroup 6 0x204413b81d70e2a300c6308649115230c20a3c2071752086c0fd86c10dd608bc1b3814701c212aa0a3cb6d0b3a0ebc5d481ff18962e84a10811f186250ec0a3810f19962f3a117c1fb17b21b04117421b840e2ea460d83af0b3a086c13b88110d660da4628422f969230c210dc2071752300c61883690d7e2e32103cc1b075e167410d8371040d086e2c793690e39081e1b58bd903f608fc4528ce1096a30c20ffc2cb0be507ee56685ad158d07ce11f85a302d2481c6a9835711a21c7c493932e83af06fc0e083950bb61c520c2c6cb1b5e16fa084d4e3021102661b8836b06de05bc01d8099037a06dc21a9861000223bc8fc8b5d2b8602bc2f98c910bed027611f8a050fe6098a04cc18501321d449b4809f15a6027404b8031086a0dbc01d839503ae1bac1c9838929c6019415f96432c4a203452487c900820884144844b15820ecc19441d7872a00ec000836f26d2075c55f81fb01ce07cc76a905f0dee424ca2696810cee412c1d6862b20a6071c0ff42018bc602020fdcabf072a07640f9c36b05c1076682f86fb210d075e1ca803b26d22b4c21a836f076e538c3e496432b36512cb7481e5178621440eb909281330dac0c2809706de026400089f7021347e4477409986de00ec9b48185013e2b4c04b84352cc62b9c0f9909d0792277c86b87b907660edc1d895c92166086c04f8099013a00c422594dd12a607647b581090931061621a818503f6392cb008163208507ee1a7942302de058c71c41b582de38e20c2c43506de4da40c281b503f6508c1ca8e6300761bdc37d8e911d0a199473596812b6217ac745836b0f362aa43a28b811ad22f1a0fdce4b2b865f0c37d90e4830b10d49b497cf0d8e07ec725839526d210d4be786c703f60dbc72594e31c2a01940c2836b0402043c17f420196720edc59f41fbab8658c405897130e2a01d403985d283af059456441b586d60dbc9b48aa7168223d45f14185a1ae508c73f40f58c6601fa032d44b2dd21c5200cc1b501c200ec1ba806501c203d457e81b5030a574c01d8b1d00322c7c57286b90a5d01960da859100c906d6173945d03690616070803b030a03d40378374830b574c04980e1067600ec0c281d70cbe1b94a2e8dab2b1a265cb3b874d0d5e156c5768b2d15fa425c4928923198622bc0fd8b0b09422a020fdcafd056e2c8c5438b0523a23c7a0c2c0930d9636ac0da8aed03f6061200cc0930d9636ac0da833b00320e620fdc0e115fa058c0de85a1021e2c3a0ebc0e105ca06d606281b4830b00ec59640198d96024c19d80190309074605e86e7068103d619d806f01261b2c6d5801901ea16441c48185935205343c18e5103861dec06f8afb01f103d6037806581260cec1cc80190d96038401d806501ea01ac00a8daf0b3216fc1e985f081eb05bc3658dab079e165407a8957030a07442dd92d107b60d64123891a83a31e0c4178d8d2b26236409391a125a2307c68d418582de16e41d7909111b212ca07ac06d088e16e45d94065812603840b78019079e00ec38a985111d25df444782e300ca126c98a804f0b2a0544477401981c20cec3c183cf012601ec03980770cea08c42b1871530a25df4036888f01ea15ec00c822f086101be1a182e701260d9c03787150f761edc04983830732167c668406f818a0d9c1a1809300761924334865f036a0e0c1cc85910b4a01bc0c292a1125207441008c77256632120e8cbb125662e9a0dac34305ce0f3c3c182bb040e20c438d4185a2e601ba041c083232617148c740838b9e17248cc406f812601bc2d28383030a2f845c581b509ae1b245e08dab016a2f9c8a781fb0106507c77b41b5830a06d401d8bef00de0e0c2d28bbd03a2075c3c092f117ca4acc48e88c90bb22f620ebcb8b17c20e0c2d280930b7a2f3408f81d70cbe3664245871483af2f9c8a781fb010650847fd41d1836a00ec2cd919c836b2f842d18bd8830b0f3c03785a50706024c171806d27822f845c58bcd037a047c80c8fe502de09949de84af01663f4a037c0930076574c5f08be517de06f435c8757212e24944918927030a22bc3f7871511d2265c258855b16862f242eb806f076e16a45de84d71781061633986750c9200ec5f795d317ca1d5c35c833b0126330cafb860f03ae0eac1038b43212e06d44918927155222bc40f829312ae2f24377810f148a0aac0c28bcd009e025c48d830903a25c9a149c03b17de574c5f287570d72425c49188af05262f345228bc8852719d4324803b17de574c30e82ab0ddd081e3c1858684030ae412086e103f6340414992ca82031cdc5a6409381260e5415782ad07220404100416782ce081a188c7810ae10bee3c488a085db05246ab42eb82e2242215fc00107bd0a0639b828084f7287432d426f89821652094c6a9025109a62f18b2481a7179402f405b81a6016a122c61d152504be3c68b5081e7008c2a24093848a0e4404982eb055a0aa401d838701e609a435389d902a2120c382812f0822316c01480fd0c4207bc39d4269872a0e1c2ac826901e60abc1ca935f13ed09a61c38245072a0e441548c9317fa548c13d86c9055a120c13784112c5e52c2079c387048a0e5417580932a8603cc27c4245872a0abc15682eb072204041e787b7070e1c04385870730ae091431987f9010a4b7a122c39507221edc38598570e0e))) (q (ReplayFast.packedGroup 6 0x46c1b880a082370194084805d013202942ad836b013a2fac5e48bd906de023cbc18753083e2d0c5e085af0e41028602e80a118822b6404f823f02cd0286084805d0132034c21a836b013a0dbc363808f0e261b5c37286f301422b346188b6d19c212ea050c68f152e2b546bb8ac28077028402e803b30c2130404c406580ba0dac04c810902de177402e8099086a00ec06981bf0bce046c1b786c700c9046e1b7836b00ba026437985e70382034c10f8395086a00ec3e183930bfa0c241b887cd0f960e2408d831d028a1f7ca0f899101721ba401380252c1619da10fc05d086a0dc4a1140a180ba1704050416786de2dfc0b1982e82130174050c43505fd017602e8bf9021202741b78b4f056e059c601405d8142042410f809d0f8e0984bd3858f00ba4da415b8c3902cf059cbd988570f2634c2130c0a10212087c1b7836b02de058c01d9861013a02042d181bd208a190c1c981f4843f087c3b48c60843f30c401d937930c20dbc1b88acd047e14b45b6410981420dac5f28bbd17b21da49bc836f06d605bc379809d00762f8404085a3037a41143218bc93042423a050c36b01420dbc00f8bd881430dac04e803b0f8602841b78109003e087cc30808f0102135c4da816302de30c45b690913042043c0de908f1eb641141718264843f00ec1b8831482130dbc5a7816317f2043c6628350814302841b7801f18cd0286050836f003d028604e8371159a0dbc5b68163056e2efc11f973c813b02741b5803b06de2e043e18d030212163c6398081043e098415b823f014226f461840a197020adc1ab887d103e234443c88af29420a5460b89c9134a028214ac761021e13dc21e4261978e27b45ea421f807602741b881090b1e31cc1b78b81159627b4560410986d60dbc0b7803b1a062e041e5810f1eb20004084409d86d6087c04e8261007610fa130c261013a00ec04f836f18622e0411f834f1a0660ba130c09d0076300204ec03b013a0e5c608803b06de2e0411f87690d9a00ec9d6868f04c221ec36b82950a2212c43788db719110e5e1b7803b17020dc45608ab109ee19e421c409d86de02741cb803b17020adc0b388ad044a0dc41f38ab0872f08fc04e84f700760dbc5c089cb0872302204ec03b186e0dc45fb8ac106de02745c0438b8c8a01321b9c72d209e0a2c76441ef83de0a246a341ef9e1e3aa41688ef48397072c11397072e6607ba1add73f17750d662b6869a86931e844104347905218121a0c233009d0ca63a385b8850b2e1477d82851e0d00be127802e86430d6438a4315811e19f217fc59301310b86063822105c10bb623385e908d509be0b7836b04dd0a8637584ee851b1004abe85b1119505161ca836f06d60dc4a71816f284606b40d2885d0542241a08dc16f080e595c37d8c890e325e12032c3950726046c0e0838906e2508c0a282ef06d605bc3e186eb0e2a075cbc181d100ca0a3423c8b770f56221c4ea88e501aa0a240d081f517390a361b885c106d605bc08d8c1b0a2e0c5446b928707e20bfc203965701aa0c84261828d114e419483988c105d90c8623b84731e210bfe0b786f305420bfa18ac16f0de60bfc15084b70cb22c12150c2a1035a043c74b414586d605bc3e185a5080e595c37d88911bca0744399814486130dac0b78b770f561bec644871903e90bae633801f18f50b966dc8b2c85c30a249a041e183c206ac0d681a51d590b4e3c4943506310b0e0d681ab1d7d0ae676a81a91fb10abe0a481411f7d066e7a7905d0a124162090c2bf055e066c09042af9c723d641698fd8855b46740d48f1685571cb482b42a9a06244e417c91828433179c10c429396da2e841938c6884ef317461441e7ac9e27ec74a819313a504461688257152902f63648466811f024c1ca8111070e02f404581e70526023c0ab95470629023e1ca80bd022209dc1498387011e2a144fb4293811e0a4a05ec08f017a0a4ead98000817b02f413b8111011e0ab415783950526055c939851907ae26d4686878f0ae50a4e13b8387011e0aa41578395109e4b7c0d68880817b0e1c088808f055a0abc1ca85f309a61a9c05e855884ef0abc1549631011e044413b95b5072a0a4c4418d1b2eee26d2149c2af055258c490c842d0d92023c08880270126022c2ef81e708c653cca2c84971aea16fa13bc157194d04461568395012609dc045808f0bee0ba4154870909ba570c38182ab052604440a595a9070e0d9c175889885570e544fb839102e2057c07d80950c450a4e1ca809304ee022c04785f723f256a4a6e8a1e84ef023c04983950be22364c30408f811e09dc0b7836b0b29023e1ca809304c6023c1c38050811f09dc15780b924da0094011808f0c26165213bc387072a02940f382cb0bca024c13182a9055a09dca9295b32a860e44149875105560d9c62c8c2930a616c44e942ab86ea0b0c23f429382e226940b7836b0b3109de02883230d1649b2131c4c10115091e0498398846305bc63c84c4845f578c2a38e088027004c605409b8136403210dc4012af9081e2c8806b06960d2410382e92ab206d2103c34b05d210ba0fdc03b002a16620dac0a50bed051e1038ba91896306c1d7821b03f61b040a384c909a6034cae18ce1193a31240da836701c22db45d0943b179d06d645281b4828f081c5d48c1b075e16740ff8395028e) (q (ReplayFast.packedGroup 6 0x145c2e08165211a3b54840908703b241f41fb80c908ea04e2008c03b0cda16cc00694450a92376c5cb80970a72167428b85c102aa12c40b29043211a42047ac81b903760fdc019805320fa14241ce87fb0a9a015c20f983b0d76498a006c03b0a9214e42a5854325da19b42ce85c10306055459d89f702de57cc44e8ce9019e343c31f874d13ee058428b8d6f0f360fdc2b388c5117e21c444681e525d201dc00682f305e20bdc423820b0c560f542ff84ff26c21092006c00d065e2ae410e80111eee394c0be909c83cb0bbc093800d065e2ae410e822104be004487e40cf807619b40c189f724e203ec04a816f19d2073c2d9853902aa27c4427836102e2152459d80470a96150c28b822b1ade211c1fb828b04ae25740ca80cf1c9627cc0a180c303c9095e01d840f078e0f0c4a1846909cd07962e087fb042a0e445ac4183872600ec12b85e30a9214e433681652c4a0e540008bb51bb60794b218e391eb22a445c9879b0442060c677425780760e542a485390a8604742d9866d0a2e05840b795890aee073c17783a3072603841b4838101f2524c00e85e304ae45748dd91911e5645ec22982890d01095e4d98ddb006a178c0db859d19522e4c17d917f222a458498291971d160abc12b82e085f7170417d8d93055e050c7cb42fb807600740db93f50ede234c0eb882704ee32240d784750f3645e2067cd491ed6193c356403d819e00f216ec03b18ea169c62c42d5a11e3f040bd8e8c857b57cc0b680fb1b490ad60e6814e85570b744ab412f82a204ba14fd44112a10a3e14f833084830544416402faf5600bc1b2422586e60aaa0bfc7a70a51017e389848500bd04e61ce8314825f4f043c1888481e317cc2f683450d3e056c09c409dacba45d2039c3a1185100f6338833e803b00f404e8c8d17e600f404e8c8d0d6601cc5c092bf124e207c00e81b702ca61640bf401d807a027464686b3003a315c039893301a22fca074d339000103460b293310ef101ce375803d013a0d9c5f68d43007a02743758c8d0d6601ca00ec03d013a1bac4e380d10b3a323435985b318d209dc23888cf11a2228c49392bf170203a45f6801d2ff903a61738c690f8a0af41928b2b2e6e06d2068c03d013a32343598865138e1a6c2ad80d101d21ebc63484f706ce0b545c098590ef903a634d809d191a0b2cae08b6f02a22ecc9af80e881a300f404e89c70d36323406882cb17da03c4ae086eb007a02744e3869b00e2055c0a88d4306da03a456d952311020a5494d40f1807a02744e38c8d0dd61a6c06882cb18ae2fb45c082b701e2055c0a88d4330b213d47e28f4519be148c65840f1807a0274ae089c681a300f404e8c8d17da1acc43286eb0f5e01ce74d8444807b00ec3e88c6b00761f440398bef06ce00f43bb803b0fa21bac5c182b5064e05946a184f70c2e4d14344885680e700f4177803b069e04ba01ec28f00761f443758bb100e6321463580d1040609dc01e8bef09ce03c4120403d8fa200ec0398c8517620a3c06882030dd609dc28b8d4318d60d9c0b28b83007a139cb258dbf119e233445188af1a9e0d4411240d18dd600ec6a187d118d631640688bef06ce05941b840d180761f4462c8c6b02d21de401d87d118d605a41a78c590eea28c437580d11a861d4c5d88073190a1e1c14788cd117649941e684e701e20bec1209659309a30a460982e70dd260e4990823106d7130400042fb80761f445f78c6b00e632145d8828f0dd6139c07882411852080c62c877506d501ce3e8803b17620bec5f78c6b06ce0b041c0816500e60de43c4803b0ca218ac14787d130a60dbc0db839302fe0c5cb54881c86df1bac1cc833912fe0e5c069836f1f8d0e5e37581b503c6270a1bcc03b0fa21bac1bc8c5880e71f4431586eb00e600ec62c816506ce0de66a18371b0a659b497f877880e71bac3c483690702212c17e837100e6268c3c482c10702247a1b8c2c107021124541831685f71f4401d82fb17610dbe49c83c085f70d3c01d87d118d605a437580f109ce090461482fb18b245cc43e88d10ef10bee01d834f0dd603c4328862b051e16cc1b782fb02de41e4839879b20ca0e4c70742fb86de0a3c2d9803b0fa231ac1a786eb01e2139c3b986510c5615bc6a187532cb2304c264816f2f6641e468e8371309a24e470781eb05f50dbe3c4828f00761f44635834f0dd603c4273836f0ade350c3a996591826132401d87d118d60d3c3b9862b02de5eccc26838706660aec37587df12722aec0f58bbb29e20c6a1b8c3950bce07621b7c28f0b6600ec3e88c6b069e1bac07884e71a861d4cb2c8c1309924daa1b5c755056e21b2147c7d730c10906120887b119e1daa120c241051d0d461f9839d2a390c5648095508613064c6e142ffa01a42e40c9916e852b06ac42f42658aee543c34d4261882e039c027423b900e08ec1bc8ed684b7286412d906503123c2a11fc64720ca593485c4237833e068c75f421f80023baa0b3cd4121ce0324776414580764f4a08dc15d0f5a1602084c53308b1028619d9356813347142e791be80cb00ec2ca405d95a6007c566403b86de0284032810900ba026405280d3007610d41b585fd02de2a3c20c811b070e08dc028832302a212e208dc16f0de6046c37d9089153640fc0cb95491da1046e5a99061206e55240cb8ec88143) (ReplayFast.packedGroup 6 0x39e1c483690f8a07042f085eb2b06555c40a93a52f56009c01182e5183650842f0823a81cb039c07242fb811e06fc2a08714857b0bec5ba40e581ca03646f840558f6e23c402a83408203255c20c8100855b0ab480c407380e61e0415e963f0aa60d1a15ed1f917d24f6a039cc35064a01cc4da878107de0cec1a5935725a60e2c1888889099a1b3cb0c82bc864b1e04700808d057901ce0399848862b0ebc60f898f0a9e0f64983426b8e2a09ac38942fb96fe1f5406140bbafbe02ea17bc2b91daa069478b42b9835a068c83a42378c0208dc15c42a38546410c77581a321dd0a8e6fb82a285275ce415d8333063253c41b69231177508c617387830f7608c432e89a082330464595423186660aecac3973929e2277210cc33b11d25f744ab947501f208b440d417f86ca1a8434c83952475051e9d3933906c904e63e285b31349024e049954c808b31a409c8395028e2f641c4817f008a03240b786f3019e1f4c3658c5f1b5e307458d941f06fa02d4766417f87120e4c5d0817f05262f640b786f306f641920bfcba117b204e4634874f2f5d051e1b48acd06ce2db463486490272033c3e98c5f038206fc2ed825518c1011617b836d159a0b9c09c836717b20bec63380cf0faa1e0c5f480c518be08641188c310de64a6c0a38001008a42440bf858c85f70d9c5ec813906da2b34360801918d21d3c379971d16350bde1b682e702721eec63480cf0fa6317c1b3808f0e2a5de40b786f301a6570c6708e3885e355ac09642e185c207048f941d583aa2ca2172c3d723ca02acbf142e1aa8e1a94af183890195033e00e8c49019d06a60d4834c8517256ca7889728407080c28042138516084a0bac2cd261605d216cc41902ba013a039c19913e500ee01d8072855f00ec16c42a58076350a13bc03b17ad097e01d82a4809300ec0244257807609da115c03b1751088e01d8dee843f00ec702421d80763552108c03b1601082e01d861a83cb00ec6f941d5807637120e7c03b1aa106ee01d85ca836700ecc0841af80762baa0c5c03b1889062601d8b0c830700ec63a417d80762ec20aac03b17bd050e01d8b2c824300ec62c411d80762fba074c03b15b9033e01d8c64819300ec1ba40c380762e0a04ac03b0b2d022601d876e80d7056c0f5405799fe022429240538076166201cceeb11de3b54a788d3c805705c4022400d8b66003401c802b00d6014c02b803b0cda2c6c5838b2b08e21d3c07488d1162a249c0b7932f06d22a1a02bc03b0b6600ac029808f001a19b4074851f0ab22c542f1816f2be61c549b9822d07262bfa029c389007600342d9866d01d2014a015c03b005616cc33680e900ad00ae01d81c1037e17842f181b70b6619b401c809501d200342ce802b003a09dc2228d432e362b641ee836917d500ae3c0802a812b00ec01c800d0b6619b4624856d0f02025406185e3037e0704015c3931c321edc3d9840d0c4e48fc1f4927100560482061c03b007219b42d98c490ada025402bc00d00ad025698a941f0bed01deac48000808f0004477403980762cb401d803906ee011c047800d06fe0df45d88bef0f12561c160960d063e5ccc16c4039807631ac01d80470b6619b42ce8c4500762cb41728c2902ca023c9fa803901d23b5491288cf09623c5c0b795f3079a4a7c38a8381100619245d88d011909011e03b856d008d01de01d807702ca31aa03bc03b001a16cc33680470f0201dc2f181bf03820e4c70c87b70f664734206862725ea0fa40139271005655fc6099087147641f203bc03b001a19b40aa95a900af1564029d3b711dd011e01d801d1915004601d8c8a801b53c401d85490a7219b428b85c1008e05840008ddb001a3c947538f31006605dc0a183f7043e178c79583951e0a0e4c06a80771e19003601d804702c2003400885490a7219b428b80570bc627dc6188053031227ca02bc1610002376c2e085f7072a015c8d98fb12362455c01981431726032437d8393071245e48c582211b79015e23a80cf2375011e01d85490a7219b4023908123663ec45cb80fb0066050c59d93b5282e0e4c2f182ef1bb63c948bc91b1072a03243cd8b93261a455a023c03b0a7216cc336804700ae047404a85f7210e46ec7dc8b970aee0fdc0198143072a3a14177915d0726030c8bd879b2619025601d85b30a72015c08e800d0cda178c04a89f7211a3d6461880530a1241f204ac03b0bc6003429c854b0a8619b40b8816f2be649c45cb80fb039e33a40ea809502fa060c5ac8289162e01ac2988b19032a38820c1c4df16d60da41c881952b9605d20bec36119d200744a180a118621edcaae819513e5047601d866d023a178c0be8ed5172e213a0bed5b9000104762fb90872b123caa02bc03b001a004429c85b30cda12c423a85f7072a015c0ec86fb2b123c1202bc03b0cda14e42fb81b7001a04742ce80570f1a04e43a78c4903ae06bc63088230d724f7209cc03b18d5015e01d866d0a7217dc0db800d18d204742ce806b1862194c0d78b6b1046043c40c40118b663072006c03b0a9214e42d9866d0b820034a228b970022178c0a680df072a015c0b2908d1daa42047ac908720be076401981432952084411181b32125033e7dc915d07ee031c0198143072645ec03bc79b0315015e01d8011072a178c0068b970b6651142a485390cda)))) (q (q (ReplayFast.packedGroup 6 0x13dc0088c7105d62dfcb09815f199a2fac60783690d9e2b6436093f327123c8449383ab184a207c0d8415f82d21ad415b86870d0a0d5c43f961482b71ce43d9414b859608aa0a2cfeb168e3fa42788eae82670844567412f82421f54626412da8ce60d2093c06d072649449de92ab0ef503e607c80f184be0dfc07840f981c203e406d412599fe1b9419e41238246070c0a68065000208da091c38901b2037c032812329e208da091c065057e07dc0d6880c82230dfc543410b858a00a43c48203063d040629e93c081cf0364ab5946e805f036405c8027004600bc16093b480e701ac1cc40638e6e0e644ab877b00c501ae1ca8387072201cc073824701b601ac07cc37d01e101e603c90dc81e30754590407985ce03140978be880d701cc1ca83870722039c035808500f203c4301810105ce03140978be901f104060788183072a0e1c1c880e7048e31c4359807301b60af43cf8b2081f315e407a40f180e60e541c3839101ce091c06d8163037a05bc81d40db97c203060c38bea815708745ba407980e601ac1c88387072a022c1238079010a210c13a80c908120712042c7310ef616e203cc395070e0e44035808b048e01cc03b825f00f209d4ad9884301ea06f469f4079aa4610240b783b507c24f6c243407380d60e441c383950f8a0da4045824701c201cc204825f102a210c34c807904de03bc0b540798f8a0d9439b873f0ef61e54243823e80e70da41b387c500d60e441c38395048e038415e825f00e6096c44c94f101fe255c1b286990d425f643fc86df05e60ed2039c07304de1562039c3612f921f14a78899b0af210cc2a58ce9109e250c0ca817480d7023c0398391070e0e540358085028a02aca92807918a502ae3c1805108b6036c41880f9045249b4a83840901721ba413a824a810b01cc0358085072a4f0403288d880d702140398391070e0e540a2832300d651d486e89570532522415e95b32026079c57482d10b9a2522035c25f00d606f47f88a4b05ba1f5462a4085811e02ac0398387072a02140968c5301820142042c0ab070e0e5419181452f920214078811512b60c247f295b3035103c60558395070e0c8c0a2817100e60e44078823d01c251d408081ba81e30d9c2828632810b05c41c883870502044ca3a83670c660212055c0ab02a2055c0478c35072a0e1c19182fd2b660db40f3810f057902ae04781450722255caca87b7072a0e1c03980ab00f215e40af8085021618ca03cc39112ae1edc1ca8387048e01c403c80e123f65f74a3a87310eca03eca52863905fa551442240ab872a0e1c1c8824700e20144191845b01e21e0c18b81231286102493694a504ea099c10280aa81e30e541c3832300a201ccab5813280e70e441c3839501e201cc088815b0646052c0938125038e091c3c0877b12320fbc3db89572b264ca43b28c35062a0f8c371802f0c65071e639839500a2036c22d814503a208f438387ec82b704441ca80f1070e01cc02880db072261841868244822303c4036986081e301941ca88d900da039a039c08f070e0e540a2806d00ca01ca077c0fb282d039e0478144819f018c00f806d0c8501f63798d2a80ef18cc497825f06f6061a035c25f023e31543ea812080c7007ca154045a0ee3d6c8359055209a209476b81410425007e022806300fa204402280770bce00ac00f87a7025e0704035807d0aea018c2f0839302b60aa45d683891001007e067807d00ee018c2f3801f008a0b842f085eb0726039c3c18811125e0e0c8ce40e78f1a35ec40891bf23063f1406a8141071203248ce8253125e0bbc37a40cf872a179c02285e122c601f4031881080fb070403b807d0f1a179c00f804500560b842f085eb072a0e4c0ad8bc300d6368c3d382330a1a033c8b19007033e05bc82f40cf8df6409c889913722f62bc409d82f9038e07f414b85aa80ef179c00f8393072a0114031815b0afe10642f58bc302de1c6482f906919fa424a031c045072a056c2c882e30afd0116022801f0bc2179c2f5806302de00043cb823680c715b400e85e7003e17842f5807704ae108418e853d07120ab2022c5e7003e05bc2b685e10bd6075c0448001005608dc299853f0de60c2c17b9090803f039c077856b067e15b41ca83690bd6033c38a81d70cc60d9c0318ba7003e0112031c367008a007c157806316f201745848c7d0d8213dc3bb8da8819f0d9c07380ef0ada0da400e80cf054a2eb40b284f727ca004456c8b7f0d822f12077c0e70ada0e543e281c10bc2179c2f5839302b60e04160878910420d9c18b831903d614f438a80ef003a033c0b285af2c26095c1df8f5881df1c543ec82a52ece2dfa073c38906d2070407382c105b6039c070838907260b841b3839506d207042f085e70bd6056c0778cd5001207aca49871517860b94644916323061e6488c8fc902223a4a073c3890bc2179c2f5839507265084078919d2306039c38a87d9175a0bd481840e78bce178417080e702b60e542f581c101de0c443d387a107d90c4620c815b0afd03c62f085e702b60e542f581c105c2039c077927105ca106419f9485183603c41eb86672ab50b9638a8bc3102103c62f085e702b60e542f581c105c2039c0779271183603c400e881081e3070407882fb304d03be0fb8c1b05ca007440880ef1be10b96190845f1021) (q (ReplayFast.packedGroup 6 0x9fc02d8951015b12440af405b818e20540648273006a00340c28035098203240638273001e26dc8fc8a12806b031c064800f006a47e402d808b04e6205444c8a130651016e01a91f90116016c39c87410b72057c036848b0aa9016e06380c904da09fc4a884910b7500d606380c904da09cc13f808b006a02b4063869301b60af40b1805b0316043c7ac40ad84ae0c9201ac08b001e03542dc8019006a01b41c180ac81ab03240638273001e01944db40c7801e03544fb80c7001e035406489f70e2201942ce89f701a603d40ca81ff045503d618e80d9814600ea063c4c1018d035600791f9008e003ca1680a500c9031e007806513ed01064e781de806b006419480f4801f03e406c8035001e0e4c0648389072a033c0f091f9029a063c02080d5028205540638ecb034a3c2a0aacefd034a3b220a0cf15034a3b4a06aced1034a3c4a063c149044207848fc80d50b86031c0b181a502aa3a845e881fb0f3600cc4f0828c818f03540a482531d9a1e6c37d82a70de9010602081a3035a419482b907301063d4c57a8221018e1e6c0a480330df60a3207cc0d9006a003c1c981b701f241ac76b80c90082094c1ca80cf0c7a418484781a7051208840638fdb053647e40a688551eb6063c019849d211103e606c8035001e0e4c064838904a60e54067880723f205340c780f9034227547878f071e663cb406f879b0df60c8457040f99e322dcc8b7914923323e9c57a804111ca088406380330cfd036600780f900fa036207cc0f9006a0e5406c86950d3a017c0f3809503fa26d206cc0f901b2032410e81d081f300d406c86a5001e0e4c00e81270de603e40a0839500cd03e61c486f3006a0e4c06c86a5003a049c0a08395065a205407c96570df641c20a0c18f01a60a841388457092a264207cc03507260364352801d001e0cb40648815035603e41ca87b70f1a03642e085e9037e189c0f4814107de0bc42678fd482831e340a0819b1a162fe41808da682831bec8338f55210a41ec71a8221028214241fe80cd144a4b0a093c73102b500d6000800f0de63b5484883890571003e00785e10bc6130400680c907120e540e081bf006a049c21394211786083431387830431083600780c9003a00d2093c36b001d00d61ca800d0309003e04093bd072a0e4c0648389019e094c04287b7024e006410e8275048a1694106815f04660afc12f800f061a0a6443b81c32e9a33ac0e6848b2cae12dc530813515322a2c01a8dc915fa4d040b183f720dd049e1c98081010a0e2492893bd072a049c2de82fd283e1e04213897b029a0b1c07c8534824f0e4c067808112ae565404280c924a24ef41ca85b90f02049c4a186e924fe0f944a68065249205344318001058e2bdc254432f80862cda0afc5bb001a16fa0aac15f02a90ca600c838280b7016c5ec805b02be06f45b685a1053f043c6184165a3be30d20afcc5f00b7016c06d87d502be2dd202dc05b16862f844f68bc880b705945ba85a30fa6016c5c0837b00322cd20b2c1650eb6057c2d19207275a2f6c6a9415f82be30d20cac3590039027e35f87bd02c2027c64e835f032a4e8c0c08b5515da509c40e41959cee06540cc81911bf23a3c712932500e2314c974800d0032022a076c9f701da09fc14f4325861a16ea17dc08f04660b2a008c2fb0021049e375812681cb039400840db8dd6036a03bc6eb00ed023e047801081f31bac07c40f18dd603c2092c125002104e609c801082ff05fc008426b84d6004216bc2d70021015e02b801080bf017c0084207840e004205ec0bd0021072e0e58010848f091c00843218642004218fc329002107ee0fd8010863b5e3400841d183a2004200cc019002106160c2801083af075c008406f80de004215ec6eb05790ac6158801082eb05d40084017802e0042167c2cf0021005600a801083b7076c008425184a20042051c0a300210c561e8801084f709ec00842698dd609a2007c00f0021083e10780108623129c00841d383a60042186c3db00210c2e67f801085fb1bac6e6415982b20042049c09300210be62ed801085ef5e3c00842f589c20042179c34500210436086801085c70b8c00842eb8dd6568a174c6eb05f907760ee801085cb1644008417182e20042170c5c700210b76375893885b7614400842d9aaf20042165d7b100210b1619a8010857f5d4400842b7ae660042154c9a500210a961748010853357fc00842818d06004213ad58d0021002e375800a83c71bac0f142679b5e004212fc4d10021096e26b801084af0f3c008424ba4760042122c6690021090e3318010847f198400842378cbe0042119c6e7002108a63728010843b1b2c00842138d920042108c6c50021081626e801083fb132c00841f389a600420f5c4db0021079e389801083bf1c540084169811e05a20eac111153d071e59181df15d907162d68b12837727944264169803a004202dc16900b506a60d581a883631cf41c741878e860a020bac08f2ef105c6047985082d708e416c405ba40e0d54343920c80b3016402d40c1801a0d62008cc4102e20304008816b06da2b640f98c6682e30304008816b16fe584c0de861081830044060836906ce2dfc56c92c5123a23240b593f718cd0306060816b8022319c0b5836717d605c446882430d1a0c746b54171802233ecb9a416b82ca) (ReplayFast.packedGroup 6 0x6940d1807d06d201840c294f1008a3a849d2828280c301f4012800b005a06940cf8815005e045c059402d80fa002c379802d29e2002c012802f008a063c127824902f6555c6fd81a11cf10116b558166805b002c03e8185102a00b4012817b065a02a2016ce27033a39e2005c0250246007c0df81c1072a01f40058185102a00b417781bb001e0b3419990dd05a600240228c1b06da007413d832d06b501168308fdb211e024471d906b027a00c406684052446056c84a402d805a01f40058185065a0092019c1f305f606ca016c06100fa002c0c28815004a0e54091801f0b8200b402290731fa63d4c7198a590086146c01980cd00020e4c0699065080e08843cd821a808b00940058061008a048c00f81ab1fae0e4c7e8879b02310186012839520c201f40058185102a38ec066803101523f6c09b8123003e423c83b81f701a642241c9840120d607d4110832e808b01f40058185102a00941ca812305ca011403380d303ed01160918025001601f40c282e5102a0e5400080d3005a1bec5569070805b595c0d58fce8017048c03e8025038206fc00f94f100160184007839306d201e4a1081670d321aac533802d0f6e01541f786a305da011402982b91da900b6012807d001601840078079024607040b38a670d324ed407e94f1072a066c00e820f04ce0894016407980fa018400783692f56048c0128393001653c41ca81c1037e038494982c10d32007415882db04ce0eb46ca8317008a1e2460d4061801600dca78812300fa00941ca81bf00c20ccc15d8bbb018601e400e81cb062e089492187891636008c0e280f680c3009401b94f106ce0b9c005812300fa0e5400f9421276a008c07e84d901e61e141c980c3029e555c90982250b4a41cc83b905720a241948378ecd1c66052410a847b07ee202a005c02500fa00bc007803729e2048c0e081bf003e0e4c00585ed00c201e45dd80bf034e02ea05fc5ed0f125ce4113801d05490186012802f001e0b9c01b8395024606fc00f812d276a1f740119715003a076a005c12301a600941c9881529e201f41ca81bf017e194c06e93b524862eec1498053101e075c030800b0fbd037609180bf05ce009401b94f10382007c01180fd01e65c541d381b2817f039c012407d87120092028c01d03e60acc6344037804a048c39886950d3a1ce40288037003e0e1c1c687b3003a017c69340518f8a01f43e286f30f8a003c3a187410e7200940918d1d035606b46768cad003e348c0288d190b4a0c5c407941f0462039c2818ae11b5a1e7469740518f8a0ccc2d2402583c2009434e845b0d2a0e1c3e280f502450096091869b017e0a8c05f805106a60364007802500a503660a882e701ba036429f4025817e01440c6810706a6048c1c093c102020374c218385032a009206cc313110902fe091869b017e1e4405f94f101b20c8c40a8123070e1a6c0c483490082034c5d9418982ae007409cc2e30afd0366091869b017e53c4191800f105211641c140bf902a079c05f8123001e1a6c06e832313ee1c441c380d300a62cbc15480d8817f205409180bf01a627da05fc1e7102a048c0f485ef0a7a06241c3838124ce27dc0118053165e04e405f41e983ce20541918123070e27dc3888053165e04e406c41e79a9a205409180d303fe08ac3884123824601940f0c0010545074600e82b083771f1494983810d321a841918991030906be04a89f6835301cc1c38e08827f04fc09b8fe4834f00740f940f799aa007c0619557032e069c23c80f705a9069e00f819719aa066e1b286a10d320e5400e805f03ed065e0708be9001d063e7d38f5b03423aa20c5c81526be4ce407d84d5290a56ccbf0815118a614f45c380dd25d214cc9b691f9093601b42628203011209ec16e8cbe831313ec1b286a10d564e9c09484a4806b00d40d48eb7032e3f920c2c1e104750426084897282ef1714c3041678aee5f149da41258df206ea061c36d018504264df889481bb0b9c084853e81870da400740b586da003a01cc0dd078100960078025005a00e41af838900ca09f201cc00f06be0e2401c818d035e043c0c4403986be0e24051827c805b2c1c2d78b1a804b0094007835f07120634016862d16a900b60c680b50b5216bc01c829f0186028c5ba4025801e0e1c3e2835f07120da40c68025016a0612012c18d0e2209f464a816703be061401690b5050e42a49b99749004a0494057402d806606f40dc817715e641848358287044241548f4802d2105061677681771dad058e46b823f1bc5056e1f888d682ab1edc0a0c01d03bd035e15682c31e6a069c81840d5832a5492050c0a10039031e0ca8c528173155c96f405b811a4ce412f80b8801f05bc0074035835206640d68eae801f003c032805a801f00d4063800f00b6035405280d302ba05540a082e303be08e4ab080d706a60c0c028414182aa016c00780a5285a034c0a08a2c82ab0e4406a414181aa016c00780a501f31eb400e40d5801e00d4063805b019209cc13f80d50d3a03d602f86f3032a052c69540d5801e016c06480c704e60e6413c80a5285a00d440a835301aa028c07a838304ee0c3c8308ed7104a415414381ae81ab003c02d80c9018e09cc0698815006a0d4c1cc80a5285a28b4223801c80b7003c01a80c7102a0a8a01ac035098200ac06380c904da))) (q (ReplayFast.packedGroup 6 0x5614be383930012524c06781331bda02ac0bb889e8043005c4b6801d00060e04039808f002e25b41b3800301020e040198815002604541b4854712b636c418481331b6a51ec108805a8007005c4b683670702000c1c98339066e151c00e808f054a00840198263001a0272010c3810026023440a8ce90982028c4ad816d0076042c0a54003802e25b41c0807d06d20d9c00b83810012524c16083190f1217044b68013072a5614be381bf003e070400e802102820bcc46b8a6507e202f40298037309226cc8cb83a90005008610085e903e6306c8ce401787020b040708017029a33541c9867b019e0084006960d03820e54009801d02c605543f685e900a24672010c0cf06ce05341c080132b6202040419860802f038400b8b9729e20e0400992df014a03bca9285330ade014c00e83a3011205d404782f505f1005e00b80e106ce0e041b4801300421354b0e8081051661842d48048804353c400983692c3a33a404a84cd098e11240d4401780ca03841b383810026020401098608027005c00983770f8a0d9c012805501160104019881526724d7c038811301ba007415480948083004c02a808b004a01ac020801703520c1402e822304b20664142405d802e004c0128055011613540c5884880ab0384020402580260d9c0208017004a013607080808083004c11e80bb0faa02ec06181d50d820d9c2af8013047a4afc493881f037a01ac00b83770f8a01040b0836106c64e8c8e4809701fa0a040a382f5009a0154019404d802601ac00b83770116039c0f5804c8083004c11e806b06ce005c1bb8025011601cc02082c906ca1a640ee85ba8083009499f935511322054ad485d5008201b408d4055a6ae01ca00bc01700aa004c1c980c306ce033c04080e10f6e09142af80bb03aa192412a8ba706fe2c8a02ac055029a005c00980cf0016070cad892e901ca03844da986100ca026202ac377002e0e54009839306d20d9c067800b045e521402a80e100120b4c11180ab03960ebc0f74055819e0e542af823d017607543e9875b02324cbc97182750f6e0ebc1228925229e192466182851979005e009801d01c203c2009c0550026005c00580b3002e0154009839306ce007c1b4801d01c24b8c01e87b70176157c35b86490eb604041bf80f71625005e02a869b06ee01540058013002e01740f180c300cd01761bb805d01aa00ca02ec4d5031656cc515819114d1004e00b805506ee023c00580c306ce08bc00983990d3601740ef81752c3a135405c405d82ba002c11c816b095a0a9402d8033172e03aa009c1bf06ee0154005801318a6030c050401386ee0d9c1c9801f037e023c02a800b06c2030c938960d002e02dc2bb80fb24860c5c0e582091bc601ec0ef81f307d2153c39a82d9055e0ddc061808f037e015400580b701f6490c1b3839306c215dc18b81cb002e58346f1801f24e2082403d81df03e60fa42a7873505b205d40699585036e05840f880a7124e207c0c0805d013e004c67040b786ee030c02a800b01435614a429271006b023c06b80d300a6077c0eb955d0219005e01a805506ee1f141b3839300161a6c00b80b7014200ca05bd52d07220e4c40a84d501f232fa00bc3930d360574005952d0722030c1bb8229056e005c16586972c0202e499c80f509aa2abc25281fb0112077c31d80b68173014c05c403580aa0ddc00580c7011e0e640df81c1290a00d40ef80d3054a0b84068c57701ad031e02a800b01860ddc03381bf003e070410b801c816702fc2bb406787320ba4063806680ab01541bb80d1011e0e64260800d0166519c023800d0982024404e40b386ee03440068055011e0e6426080b306720c7c09c85f681a302cc00e40c1ab522262059c37700aa038426080b3020e0d9c06080bb0abe1acc3ad8b9f01a22e82083c36701c20154060837f162602ec2af875b0d6603de0688b1a80ab0e540df801f0382178c00680f701c20b941c987b706ce04c432486270abe030cba48055007a0404088837f154a2c4c0e386fb023e3fda080ca9f174e3414577403d803e0e4c01e87b681fb2c141bf8b9081ef00342f1815f01ee5214938801d002307041ca801081ef06fc00685dd0bc60ddcb0680f7026204640af83690382007c1ca87c506ce0e4c2af80fd102a508c9d28427050103f6b0683690bc6177400e823304d605fc0c396250f36297a07bc39506ee0b041c981d119aa2c0c004822d1786077a07ac0ef29ba0372079c00d0015039e123834b0641037614a91ce817f038400e40bb82fa0dfc0a140b3840e091a054c42908ca0a7204ec5f72ab2077a026c04d1c1102469db8090803748741af9663001e006c1c2814e81230034adc85df0bc6130404881970af21562048c559003a5a34047839880fb05a41cc4079aa8617da008c01104a1019ead9803280c340540c990c8809f05bc012404582de002a01bd617013a2fe201ac243047e013a019c035021100be110828e805b0d9434c86a11321002e012800b005a0e240c2402d804a507c01b80250246007c019400b805a0d9c379800a805b048c03e8025006e0e54005802d034a068c007802f008a1a64350805f1e2d00de012838900c200941ca800b005a06940cf80370246019c801901901a61bec80a4067801e0b9c0df801f003a065c3ee4061804a048c0e0800b005a) (q (ReplayFast.packedGroup 6 0x95c047800b0026548c00182e706ce0ee2009c0012846037c00a8019062a16e2006c013071200641b3801f0006002c00684c12842032a009c0030042004c0da801d0be603fc023402180420004ae182050025008600889f7003b098c005401b8036003c1ae80168037009435086a90002007417382cd0042006c3c686a10d5200440008003011e0314037834302e2024c1858b5316ae07340a7873f05560904519802f0252282a012c6ab0d4200040124021803600440104025859e02d2010c6a1000200641c4808f068605c404980630569006e009801b0002023c35086990496002a00dc001011e1a8435486990022004c02f801b0615007648b80568023004401280650021004e045800a8023000c9ed80078006011c06580110705000600080130982001c001801d27b600a40238001002600741ca8007098200a400880208053578c03c401d803a00240b7801d8002004c2608007003a00441ca80218de6076200ec001002613040038003036a26dc4fb80ff01860e1c3034013808a002c004c35f0009001e00080070bc600a2003c00101a6001c34d80910012003c3e28013015a006e4fb80ed122d004e0008003000e1a6c04880d327b6011a004c0010006001c00e800927b6004a004c69b0122034c4fb8343024e030c00440138002001c34d80010122034c0234009815a245a003c00101a6000c2ef80450016099400480072911002600480dd19d100260058815010e038c00d8032800f00042ef802080030074032802b0002030c032802b0072002400389f7018a0062003c02b001600e4003878100064f6c4bf9595010a004c0358019006d002601c80070f0200c49288009003100c6032802b006201ac06283bd006a589a01cc02b005900de0348031006b0a5c0f24031959e1f54074402b82c2000c061802b06ee0d7c00780c500621f546268be102ca2e92018c00303060484074811d02fa06f412e9814805701ac0b08003000a003c1a181cf01b601dc0628399277200ac0db83af241d00b62dc800a8057073c08f812e8013037c16f400380560024001804e80570024014c01900430d9c02240198186004406440098032033c00481970115002600c80cf032e0074001800f0032033c0cb800d0bc61304010838907260e5406181df05e6075c004954728de2eec01497f280130024943815f00020bda010c00302dd0066001800f0666006403e801900420034260802b0bee007418f402b8042177c1c380190006003c19982bb059a003426080c305de007417181df05e615fc5b48b6f02a2055c5dd81cb03920c6c16b878701620c4452889f719ea343c5ac895d04660c1c9928221005606e409d83bb028900ae506832b2a2621bc02c90d280330084001800f001a130400c81970bbe08c41c3802d005624b2016c103105226da010c0c300d6022c070833b0f06003c1cc808505ce0aec9ef80d9049a0c6c0d8970711f648c200fc08b0089004e17382ab049900461c48005ac1a005c00f8005072600441ca8013019e0d9c11787b701862e3c6ca8065075237f454b4005818600b400b80030042005c01a8017005a0d9c1178815002e00dc00f802d06ce1e340098db119d209bc08a895b0062033418480051fca3d94021813f00720bfc110930d128e012c4379493097e0cc201cc34b0df61bdc03080391b3900de008801f005a0d9c00b80030026091c9ab8547006a205499c8ce904b6025201ac03304de08d2016c01100d5007e0b48367002e007c704802d002e000cbbd935e805b007c00880170006022c0198021a6ae382200fc017000615dc008801306ce0e4cbe394850102026c43a821f0156043c193820b18e500460168021002e000c006857900220e54ad985588023030c0018017005a00342bc80910042004c1b3801100e207040898ce9102a58043208625003e04940ba401fac02070403a8c932ef655842b0401186ce000c00b802d001a15e4010935f0ab2005cac1935f005a0244010801f2f8e0e4c0aa8013003e0034048927102be004400e803d2aba02a4c24803f17f100b600b8003005a00d41328032806b00b4010801709aa17ca016c017290a005c010800301a1008600b8003098209940699271004207041b49583005a00d40e0801f037e0e54009801d16e60e4c3db86272b2a58fc3938c1a805b005ca428021802e000c260826500261a6c0199543102a256c0a58359032a014c0b4821300b5005e00b8021004b130400540218196005c079800327b6004ca1081f8802f0d9c00180130f8a002c03f81bd002e16e4866800b01021e044bd8001162a203406f8cea802f0d9c00580810f1a004c00197ab06d21f14010808f002e0e4c9de925103da033c03187b704ea00b415882611a223254431813502a612dc31b83ff15de29840bc802f0b6a0b440bd9048802f002c1b38021011e0204009800300fe0da400b824702e655840ef402180d60d9c005808106d2004c010801707264ef492895b1185e09a4175886302a656544ab845105220412010c013000601fc0de836700160204bd583690f8a00841c993bd00c60d94016824f084e495caab93db096e0792010c07302e655845154017801632541da94f10181000e1b3800300160134001800b2526003405f808f063e0c2a001c01712da0d9c1c083690026000c0408021072a) (ReplayFast.packedGroup 3 0x605bc0004003801200060618003001a0044000800505ca07ec4fb40058002003412b808f0016006c00b800d000e001400780c50059001e0018011071206ba001c00d0016000412b80030162056400a81d2800700640078001001a002c0099523000601d403880e3058a001c3d381b5003a02bc04a8023025608d200ec01b001a002c009800100e2038c0038075058a1e9c0da808f04ae005e1098324800f00640078017070a0004006800b0ef6001c00a85b8800f000c00680710002095c3ee8019001e005c1c2877b00ea038c1628237011e002ca9180af004e0fac12885bd03f6001a00cc001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39978 : (runProg 6 (evenMask 217) (s39978,get4 s39978 0) p39978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h46 h63 h64 h78 h79 h87 h94 h96 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39978 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7224,(R u1 Z5 1)⟩,⟨Z941,(R (R Z4511 u63 63) u127 127),Z941,Z941⟩,⟨(R u4 Z1836 4),(R Z5684 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6733,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3613,(R Z7379 u46 46),(R u1 Z176 1)⟩,⟨Z1125,(R (R Z5063 u87 87) u106 106),Z1125,Z1125⟩,⟨Z2001,(R (R Z5865 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2718,(R Z6865 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z430 65),Z3823,Z7517,(R u65 Z430 65)⟩,⟨Z1370,(R Z5251 u87 87),Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z6208,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z6975,Z2892,Z2892⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z4216 u87 87) u106 106),Z7724,(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u96 Z1580 96),(R (R Z5416 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2293,Z6450,Z2293,Z2293⟩,⟨(R u121 Z3028 121),(R Z7103 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z7269,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1883 53),(R (R Z5742 u63 63) u127 127),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2607,Z6753,Z2607,Z2607⟩⟩,⟨⟨Z251,Z3682,Z7411,Z251⟩,⟨(R Z1208 u32 32),Z5103,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2022,Z6018,Z2022,Z2022⟩,⟨(R u117 Z2745 117),Z6892,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z517,Z3875,Z7576,Z517⟩,⟨Z1394,(R (R (R Z5297 u63 63) u87 87) u127 127),Z1394,Z1394⟩,⟨Z2207,Z6273,Z2207,Z2207⟩,⟨(R u57 Z2920 57),Z7013,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4285,Z7797,(R u15 Z719 15)⟩,⟨(R u65 Z1692 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2403,Z6512,Z2403,Z2403⟩,⟨Z3086,Z7139,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3533,Z7302,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4649,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R (R (R Z5785 u63 63) u106 106) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2660,Z6781,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3727,Z7441,Z334⟩,⟨(R u121 Z1274 121),(R Z5154 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2054,Z6084,Z2054,Z2054⟩,⟨(R u53 Z2762 53),Z6914,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4130,Z7641,(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),Z5336,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2226,Z6318,Z2226,Z2226⟩,⟨(R u121 Z2940 121),Z7044,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4368 u63 63) u127 127),(R Z7838 u46 46),(R u96 Z804 96)⟩,⟨Z1750,(R (R Z5541 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2454,Z6606,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7164,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3570,Z7340,(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),(R (R Z4717 u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1970,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1970,Z1970⟩,⟨Z2698,Z6823,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z372 68),Z3776,Z7472,(R u68 Z372 68)⟩,⟨(R u94 Z1320 94),(R Z5194 u87 87),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2072,(R Z6154 u46 46),Z2072,Z2072⟩,⟨(R u53 Z2819 53),Z6935,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,Z4170,(R Z7678 u46 46),Z599⟩,⟨(R u94 Z1479 94),(R (R (R Z5381 u63 63) u106 106) u127 127),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2254,Z6394,Z2254,Z2254⟩,⟨(R u57 Z2956 57),Z7070,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z885,Z4411,Z885,Z885⟩,⟨Z1803,(R (R Z5571 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2487,(R Z6676 u46 46),Z2487,Z2487⟩,⟨Z3317,Z7190,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,Z7235,(R u1 Z14 1)⟩,⟨(R Z966 u87 87),Z4537,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1851 68),Z5695,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,Z6737,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z207 65),Z3637,Z7385,(R u65 Z207 65)⟩,⟨Z1137,Z5073,Z1137,Z1137⟩,⟨Z2007,(R (R Z5870 u63 63) u127 127),Z2007,Z2007⟩,⟨(R u53 Z2731 53),Z6872,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u14 Z446 14),Z3835,Z7534,(R u14 Z446 14)⟩,⟨Z1378,(R (R Z5270 u87 87) u106 106),Z1378,Z1378⟩,⟨Z2151,Z6224,Z2151,Z2151⟩,⟨Z2901,Z6980,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z707 15),(R Z4244 u87 87),Z7773,(R u15 Z707 15)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5424,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R Z2319 u46 46),Z6464,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3041 121),Z7110,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7280,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4589 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R (R Z5752 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2611,Z6764,Z2611,Z2611⟩⟩,⟨⟨(R Z275 u78 78),Z3692,Z7420,(R Z275 u78 78)⟩,⟨(R u96 Z1223 96),(R (R Z5114 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2026,Z6036,Z2026,Z2026⟩,⟨(R u117 Z2750 117),Z6898,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z535,Z3879,Z7597,Z535⟩,⟨Z1410,(R (R (R Z5309 u63 63) u87 87) u127 127),Z1410,Z1410⟩,⟨Z2212,Z6282,Z2212,Z2212⟩,⟨(R u57 Z2927 57),Z7020,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4305,Z7805,(R u15 Z723 15)⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨(R u15 Z2410 15),(R Z6519 u46 46),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3093,Z7143,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,Z7311,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z4674,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z5792 u109 109),Z1954,Z1954⟩,⟨Z2666,Z6788,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z341 4),Z3733,Z7455,(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5168 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,Z6094,Z2058,Z2058⟩,⟨(R u117 Z2782 117),Z6920,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4143,Z7657,(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),(R Z5355 u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2233,(R Z6336 u46 46),Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z7051,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4381 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z5550 u63 63) u106 106) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2462 64),Z6624,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7170,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3581,(R Z7349 u46 46),(R u68 Z164 68)⟩,⟨Z1105,(R (R Z4725 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1974,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1974,Z1974⟩,⟨Z2703,Z6830,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z379 68),Z3783,Z7477,(R u68 Z379 68)⟩,⟨Z1328,(R Z5204 u87 87),Z1328,Z1328⟩,⟨Z2078,Z6164,Z2078,Z2078⟩,⟨(R u117 Z2844 117),Z6941,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4177,Z7699,(R u15 Z615 15)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5392 u109 109),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2268,Z6414,Z2268,Z2268⟩,⟨(R u121 Z2977 121),Z7077,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z903,(R (R Z4420 u63 63) u127 127),Z903,Z903⟩,⟨Z1814,Z5582,Z1814,Z1814⟩,⟨Z2495,Z6702,Z2495,Z2495⟩,⟨Z3331,Z7195,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R Z7244 u46 46),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4552 u63 63) u127 127),Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R Z5706 u63 63) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2582,Z6742,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z214 65),Z3645,(R Z7392 u46 46),(R u65 Z214 65)⟩,⟨Z1154,(R Z5080 u109 109),Z1154,Z1154⟩,⟨Z2011,Z5966,Z2011,Z2011⟩,⟨(R u117 Z2737 117),(R Z6879 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z469,Z3841,(R Z7542 u46 46),Z469⟩,⟨Z1385,(R (R Z5277 u87 87) u109 109),Z1385,Z1385⟩,⟨Z2160,Z6238,Z2160,Z2160⟩,⟨Z2908,Z7002,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4250 u63 63) u87 87) u127 127),(R Z7783 u46 46),(R u15 Z711 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5453 u63 63) u127 127),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6478 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u64 Z3058 64),Z7116,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,(R Z7287 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4621 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2635,Z6768,Z2635,Z2635⟩⟩,⟨⟨(R Z280 u78 78),Z3712,Z7428,(R Z280 u78 78)⟩,⟨(R Z1231 u87 87),Z5135,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2030,Z6044,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z6904,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3891,(R Z7601 u46 46),(R Z544 u79 79)⟩,⟨(R Z1420 u32 32),(R Z5317 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R u121 Z2931 121),(R Z7027 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4312 u63 63) u127 127),(R Z7819 u46 46),(R u15 Z728 15)⟩,⟨Z1718,(R (R Z5508 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u15 Z2419 15),Z6526,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3100 u128 128),(R Z7154 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3547,Z7323,(R u4 Z147 4)⟩,⟨(R Z1070 u87 87),(R (R Z4689 u63 63) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1961,(R (R Z5810 u63 63) u127 127),Z1961,Z1961⟩,⟨Z2671,Z6797,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3739,Z7459,(R u4 Z351 4)⟩,⟨Z1302,Z5179,Z1302,Z1302⟩,⟨Z2062,Z6114,Z2062,Z2062⟩,⟨(R u117 Z2786 117),Z6926,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4149 u106 106),(R Z7663 u46 46),(R u68 Z581 68)⟩,⟨(R Z1469 u30 30),(R Z5363 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7057,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4397,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5560 u109 109),Z1782,Z1782⟩,⟨Z2472,Z6642,Z2472,Z2472⟩,⟨(R u64 Z3275 64),Z7177,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3586,Z7364,(R u68 Z168 68)⟩,⟨Z1114,(R (R Z4729 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1978,(R (R Z5849 u63 63) u127 127),Z1978,Z1978⟩,⟨Z2707,Z6849,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z398 1),Z3789,(R Z7484 u46 46),(R u1 Z398 1)⟩,⟨Z1342,(R Z5223 u87 87),Z1342,Z1342⟩,⟨Z2082,Z6176,Z2082,Z2082⟩,⟨Z2869,Z6946,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4186 u63 63) u127 127),Z7703,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5399,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2276,Z6424,Z2276,Z2276⟩,⟨Z2999,Z7083,Z2999,Z2999⟩⟩,⟨⟨Z914,Z4485,Z914,Z914⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R Z2503 u128 128),Z6718,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3339,Z7199,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z7261 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4565 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2599,Z6746,Z2599,Z2599⟩⟩,⟨⟨(R u14 Z237 14),Z3674,Z7399,(R u14 Z237 14)⟩,⟨Z1195,Z5090,Z1195,Z1195⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,⟨(R u117 Z2741 117),Z6886,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3866,Z7564,(R (R Z491 u78 78) u106 106)⟩,⟨Z1390,(R (R Z5289 u87 87) u109 109),Z1390,Z1390⟩,⟨Z2194,Z6252,Z2194,Z2194⟩,⟨(R u57 Z2914 57),Z7006,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4265,Z7788,(R u15 Z715 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5466 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6486,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u64 Z3070 64),Z7125,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3527,Z7296,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2646,(R Z6775 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3718,Z7435,(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1248 57),(R (R Z5149 u106 106) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z6060,Z2044,Z2044⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4122 u87 87),(R Z7627 u46 46),(R u4 Z551 4)⟩,⟨(R u96 Z1426 96),(R Z5330 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2222,Z6306,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z7037,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4352,Z7830,(R u15 (R u14 Z759 14) 15)⟩,⟨Z1734,Z5526,Z1734,Z1734⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6584,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨(R Z3104 u128 128),(R Z7159 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3564,Z7335,(R u4 Z156 4)⟩,⟨Z1095,(R (R Z4705 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1965,(R (R Z5816 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2692,Z6809,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z365 68),Z3759,Z7465,(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),(R (R Z5189 u63 63) u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2067,Z6134,Z2067,Z2067⟩,⟨(R u53 Z2807 53),Z6930,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4161,Z7670,(R u68 Z589 68)⟩,⟨Z1473,(R Z5375 u106 106),Z1473,Z1473⟩,⟨Z2241,Z6370,Z2241,Z2241⟩,⟨(R u57 Z2952 57),(R Z7064 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z873,Z4405,Z873,Z873⟩,⟨Z1796,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1796,Z1796⟩,⟨Z2481,(R Z6658 u46 46),Z2481,Z2481⟩,⟨(R u64 (R (R Z3286 u32 32) u63 63) 64),(R Z7184 u46 46),(R u64 (R (R Z3286 u32 32) u63 63) 64),(R u64 (R (R Z3286 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3593,Z7368,(R u68 Z172 68)⟩,⟨(R u94 Z1119 94),(R Z5057 u87 87),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨Z2714,Z6853,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z422 65),Z3803,Z7501,(R u65 Z422 65)⟩,⟨Z1349,(R Z5229 u87 87),Z1349,Z1349⟩,⟨(R u57 Z2091 57),Z6190,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,(R Z6967 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z654 14),(R Z4196 u87 87),(R Z7714 u46 46),(R u14 Z654 14)⟩,⟨Z1564,(R (R Z5407 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2289 u106 106),(R Z6436 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3013 57),Z7092,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z930,Z4501,Z930,Z930⟩,⟨(R u4 Z1828 4),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2507,(R Z6727 u46 46),Z2507,Z2507⟩,⟨Z3353,Z7212,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,Z7229,(R u1 Z7 1)⟩,⟨Z952,(R (R Z4512 u63 63) u127 127),Z952,Z952⟩,⟨(R u4 Z1837 4),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6734,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3620,Z7380,(R u1 Z180 1)⟩,⟨Z1132,(R (R Z5065 u87 87) u109 109),Z1132,Z1132⟩,⟨Z2003,(R (R Z5867 u63 63) u127 127),Z2003,Z2003⟩,⟨(R u53 Z2722 53),Z6866,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3829,(R Z7518 u46 46),(R u65 Z431 65)⟩,⟨Z1373,(R Z5255 u87 87),Z1373,Z1373⟩,⟨(R u121 Z2125 121),Z6214,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,Z6976,Z2895,Z2895⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4220 u87 87),(R Z7727 u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5417 u63 63) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R Z2294 u106 106),Z6452,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3029 121),Z7104,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R Z7274 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R (R Z5746 u63 63) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2608,Z6755,Z2608,Z2608⟩⟩,⟨⟨Z258,Z3684,Z7412,Z258⟩,⟨(R u96 Z1219 96),(R Z5107 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2023,Z6022,Z2023,Z2023⟩,⟨(R u117 Z2747 117),Z6894,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z522,Z3876,Z7582,Z522⟩,⟨Z1396,(R (R (R Z5302 u63 63) u87 87) u127 127),Z1396,Z1396⟩,⟨Z2208,Z6276,Z2208,Z2208⟩,⟨(R u57 Z2921 57),Z7014,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4289,(R Z7799 u46 46),(R u15 Z720 15)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2405 15),Z6514,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3087,Z7140,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3534,(R Z7303 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4665,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1950 u46 46),(R (R (R Z5787 u63 63) u106 106) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2661,Z6782,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z335 4),Z3729,Z7442,(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5156 u63 63) u106 106) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2055,(R Z6088 u46 46),Z2055,Z2055⟩,⟨(R u53 Z2763 53),Z6915,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4133,Z7654,(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),(R (R Z5339 u63 63) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2228,Z6326,Z2228,Z2228⟩,⟨(R u121 Z2941 121),Z7048,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4373,Z7840,(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1760 u106 106),(R Z5544 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2459,(R Z6616 u46 46),Z2459,Z2459⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7165,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3574,Z7341,(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R (R Z4718 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1971,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1971,Z1971⟩,⟨Z2699,(R Z6825 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z373 68),Z3778,Z7474,(R u68 Z373 68)⟩,⟨(R u94 Z1325 94),(R (R Z5200 u87 87) u109 109),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2073,(R Z6156 u46 46),Z2073,Z2073⟩,⟨(R u53 Z2822 53),Z6937,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4171,(R Z7682 u46 46),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u94 Z1481 94),(R (R Z5389 u63 63) u127 127),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2258,Z6402,Z2258,Z2258⟩,⟨(R u121 Z2973 121),Z7071,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z887,Z4413,Z887,Z887⟩,⟨Z1805,Z5573,Z1805,Z1805⟩,⟨Z2489,Z6682,Z2489,Z2489⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7236,(R u1 Z15 1)⟩,⟨Z967,Z4545,Z967,Z967⟩,⟨(R u68 Z1853 68),(R (R Z5697 u63 63) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2572,Z6739,Z2572,Z2572⟩⟩,⟨⟨(R u65 Z208 65),Z3641,Z7386,(R u65 Z208 65)⟩,⟨Z1146,Z5076,Z1146,Z1146⟩,⟨Z2008,(R (R Z5871 u63 63) u127 127),Z2008,Z2008⟩,⟨(R u53 Z2732 53),(R Z6874 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z452 14),Z3837,(R Z7535 u46 46),(R u14 Z452 14)⟩,⟨Z1379,(R (R Z5271 u87 87) u106 106),Z1379,Z1379⟩,⟨(R Z2157 u46 46),Z6226,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2904,Z6983,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z708 15),(R Z4245 u87 87),(R Z7778 u46 46),(R u15 Z708 15)⟩,⟨(R u96 Z1637 96),(R (R Z5430 u63 63) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2320 u46 46),Z6468,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3050 u127 127),Z7112,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7281,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z4617 u63 63) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5757 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z6765,Z2613,Z2613⟩⟩,⟨⟨(R Z276 u78 78),Z3696,Z7425,(R Z276 u78 78)⟩,⟨Z1224,(R Z5128 u106 106),Z1224,Z1224⟩,⟨Z2027,Z6038,Z2027,Z2027⟩,⟨(R u117 Z2751 117),Z6899,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3881,Z7598,(R Z540 u79 79)⟩,⟨(R Z1415 u32 32),(R (R (R Z5311 u63 63) u87 87) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2213,Z6284,Z2213,Z2213⟩,⟨(R u57 Z2928 57),(R Z7023 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4309 u63 63) u127 127),(R Z7812 u46 46),(R u15 Z724 15)⟩,⟨Z1712,(R (R Z5502 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2412,(R Z6520 u46 46),Z2412,Z2412⟩,⟨Z3094,(R Z7148 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3542,(R Z7316 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z4679,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1955,Z1955⟩,⟨Z2667,(R Z6789 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z345 4),Z3735,Z7456,(R u4 Z345 4)⟩,⟨Z1282,(R Z5169 u109 109),Z1282,Z1282⟩,⟨Z2059,Z6101,Z2059,Z2059⟩,⟨(R u117 Z2783 117),Z6921,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4144,Z7658,(R u68 Z574 68)⟩,⟨(R u96 Z1439 96),Z5356,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2234,Z6340,Z2234,Z2234⟩,⟨(R u121 Z2945 121),Z7053,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4389 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5551 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2463,Z6630,Z2463,Z2463⟩,⟨(R u94 Z3203 94),Z7173,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3582,Z7350,(R u68 Z165 68)⟩,⟨(R u94 Z1107 94),(R (R Z4726 u63 63) u127 127),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1975,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1975,Z1975⟩,⟨Z2704,(R Z6835 u46 46),Z2704,Z2704⟩⟩,⟨⟨Z384,Z3784,(R Z7479 u46 46),Z384⟩,⟨(R u94 Z1331 94),(R Z5206 u87 87),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2079,Z6170,Z2079,Z2079⟩,⟨Z2859,(R Z6942 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4178,Z7700,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5393 u109 109),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2273,Z6416,Z2273,Z2273⟩,⟨(R u121 Z2979 121),(R Z7078 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z908,Z4472,Z908,Z908⟩,⟨Z1815,(R (R Z5583 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2498,Z6704,Z2498,Z2498⟩,⟨Z3333,Z7196,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7245,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4553 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R (R Z5707 u63 63) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2583,Z6743,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R Z7393 u46 46),(R u65 Z218 65)⟩,⟨Z1155,Z5083,Z1155,Z1155⟩,⟨Z2012,Z5970,Z2012,Z2012⟩,⟨(R u117 Z2738 117),Z6881,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3854,(R Z7553 u46 46),(R Z487 u78 78)⟩,⟨Z1386,(R (R (R Z5284 u63 63) u87 87) u127 127),Z1386,Z1386⟩,⟨(R Z2161 u46 46),Z6242,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2909 u128 128),Z7003,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4252 u63 63) u87 87) u127 127),Z7784,(R u15 Z712 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5454 u106 106),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6480 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u64 Z3059 64),Z7119,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,Z7290,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4625 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R Z5770 u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2636,Z6770,Z2636,Z2636⟩⟩,⟨⟨Z281,Z3713,(R Z7430 u46 46),Z281⟩,⟨Z1235,(R (R Z5137 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2032,Z6046,Z2032,Z2032⟩,⟨(R u53 Z2755 53),Z6905,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3892,Z7602,(R Z545 u79 79)⟩,⟨(R u96 Z1421 96),(R Z5319 u109 109),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2219,Z6298,Z2219,Z2219⟩,⟨(R u121 Z2932 121),Z7028,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4313,(R Z7823 u46 46),(R u15 Z729 15)⟩,⟨Z1724,Z5521,Z1724,Z1724⟩,⟨Z2432,Z6578,Z2432,Z2432⟩,⟨(R Z3101 u128 128),Z7155,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3548,(R Z7328 u46 46),(R u4 Z151 4)⟩,⟨Z1076,(R (R Z4690 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1962,Z5812,Z1962,Z1962⟩,⟨Z2675,(R Z6802 u46 46),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z352 4),Z3741,Z7461,(R u4 Z352 4)⟩,⟨(R Z1310 u30 30),(R (R Z5182 u63 63) u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2064,Z6118,Z2064,Z2064⟩,⟨(R u117 Z2787 117),Z6927,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4151 u106 106),Z7664,(R u68 Z583 68)⟩,⟨(R Z1470 u30 30),Z5369,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨(R u57 Z2949 57),Z7059,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4398,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5562 u109 109),Z1787,Z1787⟩,⟨(R u64 Z2473 64),Z6646,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨(R u64 Z3276 64),Z7179,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3587,Z7365,(R u68 Z169 68)⟩,⟨(R u94 Z1116 94),(R (R Z4730 u63 63) u127 127),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1982,(R (R Z5851 u63 63) u127 127),Z1982,Z1982⟩,⟨Z2709,Z6850,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z415 65),Z3792,Z7486,(R u65 Z415 65)⟩,⟨Z1346,(R (R Z5225 u87 87) u106 106),Z1346,Z1346⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u64 Z2874 64),Z6950,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4187 u63 63) u127 127),Z7707,(R (R Z650 u78 78) u109 109)⟩,⟨(R u94 Z1544 94),Z5401,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2278,Z6428,Z2278,Z2278⟩,⟨(R u57 Z3001 57),Z7086,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z915,Z4491,Z915,Z915⟩,⟨(R u4 Z1822 4),Z5659,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2504 u128 128),Z6719,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3341,Z7200,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z7262,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R Z4573 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R (R Z5724 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2600,Z6748,Z2600,Z2600⟩⟩,⟨⟨(R u14 Z242 14),Z3675,Z7402,(R u14 Z242 14)⟩,⟨(R Z1203 u32 32),(R Z5094 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2018,Z6010,Z2018,Z2018⟩,⟨(R u117 Z2742 117),Z6887,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3868,Z7567,(R (R Z492 u78 78) u106 106)⟩,⟨Z1391,(R (R (R (R Z5291 u63 63) u87 87) u109 109) u127 127),Z1391,Z1391⟩,⟨Z2196,Z6258,Z2196,Z2196⟩,⟨(R u57 Z2916 57),Z7007,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4268,Z7789,(R u15 Z716 15)⟩,⟨Z1659,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1659,Z1659⟩,⟨(R (R Z2400 u78 78) u106 106),Z6498,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3071 64),Z7126,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3528,Z7298,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R (R Z4646 u63 63) u109 109) u127 127),Z1023,Z1023⟩,⟨(R Z1946 u46 46),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2647,Z6776,Z2647,Z2647⟩⟩,⟨⟨(R Z329 u79 79),Z3719,Z7436,(R Z329 u79 79)⟩,⟨(R u121 Z1265 121),(R Z5150 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2051,Z6068,Z2051,Z2051⟩,⟨(R u53 Z2759 53),Z6911,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4125,Z7630,(R u4 Z554 4)⟩,⟨(R u96 Z1427 96),(R Z5332 u109 109),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2223,Z6308,Z2223,Z2223⟩,⟨(R u121 Z2936 121),Z7038,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4364,(R Z7833 u46 46),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1735,Z5528,Z1735,Z1735⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6588 u46 46),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3105,Z7160,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3566,Z7337,(R u4 Z157 4)⟩,⟨(R Z1097 u30 30),(R (R Z4706 u63 63) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1966,(R Z5817 u109 109),Z1966,Z1966⟩,⟨Z2693,(R Z6814 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z366 68),Z3762,Z7466,(R u68 Z366 68)⟩,⟨(R Z1314 u30 30),(R (R Z5191 u63 63) u127 127),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2068,Z6146,Z2068,Z2068⟩,⟨(R u53 Z2809 53),Z6932,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4165,Z7671,(R u68 Z590 68)⟩,⟨(R u94 Z1474 94),(R Z5376 u106 106),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨(R u57 Z2953 57),Z7065,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z875,Z4406,Z875,Z875⟩,⟨Z1797,Z5566,Z1797,Z1797⟩,⟨Z2482,(R Z6660 u46 46),Z2482,Z2482⟩,⟨(R u64 (R (R Z3287 u32 32) u63 63) 64),Z7185,(R u64 (R (R Z3287 u32 32) u63 63) 64),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3594,Z7371,(R u68 Z173 68)⟩,⟨(R u94 Z1120 94),(R Z5058 u87 87),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z1995,(R (R Z5859 u63 63) u127 127),Z1995,Z1995⟩,⟨Z2715,Z6854,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z424 65),Z3806,Z7503,(R u65 Z424 65)⟩,⟨Z1358,(R Z5232 u87 87),Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z6192,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2879 64),Z6968,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4197 u87 87),(R Z7719 u46 46),(R u14 Z657 14)⟩,⟨(R u15 Z1565 15),(R (R Z5411 u63 63) u127 127),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2290 u106 106),Z6438,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3014 57),Z7093,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z935,Z4505,Z935,Z935⟩,⟨(R u4 Z1831 4),(R (R Z5679 u63 63) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6728,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z7218,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7232,(R u1 Z12 1)⟩,⟨Z958,(R Z4513 u106 106),Z958,Z958⟩,⟨(R u4 Z1838 4),Z5689,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6735,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3633,Z7383,(R u65 Z202 65)⟩,⟨Z1134,(R Z5070 u87 87),Z1134,Z1134⟩,⟨Z2004,(R (R Z5868 u63 63) u127 127),Z2004,Z2004⟩,⟨(R u53 Z2724 53),(R Z6870 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z436,Z3830,Z7519,Z436⟩,⟨Z1375,(R (R (R Z5257 u63 63) u87 87) u127 127),Z1375,Z1375⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6220 u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z2897,(R Z6978 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z4230 u87 87),(R Z7728 u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5419,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R Z2316 u46 46),Z6460,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3039 121),Z7107,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7275,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R (R Z5749 u63 63) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2609,(R Z6760 u46 46),Z2609,Z2609⟩⟩,⟨⟨Z264,Z3686,Z7414,Z264⟩,⟨Z1221,Z5108,Z1221,Z1221⟩,⟨Z2024,Z6032,Z2024,Z2024⟩,⟨(R u117 Z2748 117),Z6895,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z523,Z3877,(R Z7584 u46 46),Z523⟩,⟨Z1397,(R (R (R Z5306 u63 63) u87 87) u127 127),Z1397,Z1397⟩,⟨Z2210,(R Z6278 u46 46),Z2210,Z2210⟩,⟨(R u57 Z2924 57),(R Z7018 u46 46),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4297,Z7800,(R u15 Z721 15)⟩,⟨(R u65 Z1698 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2406,(R Z6517 u46 46),Z2406,Z2406⟩,⟨Z3088,(R Z7141 u46 46),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3538,Z7304,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4670 u63 63) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1951,Z1951⟩,⟨Z2663,Z6784,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z339 4),Z3730,Z7453,(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R Z5157 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2056,Z6090,Z2056,Z2056⟩,⟨(R u117 Z2780 117),Z6917,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4134,Z7655,(R u4 Z563 4)⟩,⟨Z1435,Z5352,Z1435,Z1435⟩,⟨Z2230,Z6330,Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R Z7049 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z811,Z4374,(R Z7843 u46 46),Z811⟩,⟨Z1761,(R Z5547 u106 106),Z1761,Z1761⟩,⟨(R u64 Z2460 64),Z6618,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7167 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3575,Z7344,(R u68 Z162 68)⟩,⟨(R Z1102 u30 30),(R (R Z4719 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1972,(R Z5833 u109 109),Z1972,Z1972⟩,⟨Z2700,Z6826,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z377 68),Z3780,(R Z7475 u46 46),(R u68 Z377 68)⟩,⟨(R u94 Z1326 94),(R Z5201 u87 87),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2076,Z6158,Z2076,Z2076⟩,⟨(R u117 Z2833 117),Z6938,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4174,(R Z7683 u46 46),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1499,(R Z5390 u109 109),Z1499,Z1499⟩,⟨Z2264,Z6404,Z2264,Z2264⟩,⟨(R u121 Z2974 121),Z7073,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z888,(R (R Z4417 u63 63) u127 127),Z888,Z888⟩,⟨Z1808,(R (R Z5576 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2491,(R Z6692 u46 46),Z2491,Z2491⟩,⟨Z3321,Z7193,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,Z7239,(R u1 Z16 1)⟩,⟨(R Z968 u87 87),(R (R Z4549 u63 63) u127 127),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1854 68),(R (R Z5701 u63 63) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2576,Z6740,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z212 65),Z3642,(R Z7388 u46 46),(R u65 Z212 65)⟩,⟨Z1151,Z5077,Z1151,Z1151⟩,⟨Z2009,(R (R Z5872 u63 63) u127 127),Z2009,Z2009⟩,⟨(R u53 Z2735 53),Z6875,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3839,Z7536,(R u14 Z453 14)⟩,⟨Z1381,(R (R Z5275 u87 87) u106 106),Z1381,Z1381⟩,⟨(R Z2158 u46 46),Z6234,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2906 u128 128),(R Z6988 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4248 u87 87),Z7779,(R u15 Z709 15)⟩,⟨(R u96 Z1638 96),Z5443,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2321,Z6470,Z2321,Z2321⟩,⟨Z3052,(R Z7114 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R Z7283 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z4618 u63 63) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2623,Z6766,Z2623,Z2623⟩⟩,⟨⟨Z277,Z3707,Z7426,Z277⟩,⟨(R u96 Z1226 96),(R Z5130 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2028,Z6040,Z2028,Z2028⟩,⟨(R u117 Z2752 117),Z6901,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3889,Z7599,(R Z541 u79 79)⟩,⟨Z1418,(R (R (R Z5312 u63 63) u87 87) u127 127),Z1418,Z1418⟩,⟨Z2215,Z6286,Z2215,Z2215⟩,⟨(R u57 Z2929 57),Z7024,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4310 u63 63) u127 127),(R Z7813 u46 46),(R u15 Z725 15)⟩,⟨Z1713,(R (R Z5505 u63 63) u127 127),Z1713,Z1713⟩,⟨(R u15 Z2414 15),Z6522,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3098,Z7149,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,Z7317,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z4681,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R (R Z5801 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2668,Z6790,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3737,(R Z7457 u46 46),(R u4 Z346 4)⟩,⟨Z1288,(R (R (R Z5171 u63 63) u109 109) u127 127),Z1288,Z1288⟩,⟨Z2060,Z6106,Z2060,Z2060⟩,⟨(R u117 Z2784 117),Z6923,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4147,Z7660,(R u68 Z577 68)⟩,⟨Z1444,Z5358,Z1444,Z1444⟩,⟨Z2235,Z6342,Z2235,Z2235⟩,⟨Z2946,Z7055,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z843 65),(R Z4392 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z5558 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u64 Z2464 64),(R Z6638 u46 46),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u94 Z3204 94),Z7175,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3583,Z7362,(R u68 Z166 68)⟩,⟨(R u94 Z1110 94),(R (R Z4727 u63 63) u127 127),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1976,(R (R Z5842 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2705,Z6836,Z2705,Z2705⟩⟩,⟨⟨Z387,Z3786,Z7480,Z387⟩,⟨Z1338,(R (R (R Z5207 u63 63) u87 87) u127 127),Z1338,Z1338⟩,⟨Z2080,Z6172,Z2080,Z2080⟩,⟨Z2865,Z6943,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4181,(R Z7701 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2274,Z6418,Z2274,Z2274⟩,⟨(R u121 Z2981 121),Z7079,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z911,(R Z4473 u106 106),Z911,Z911⟩,⟨Z1816,(R (R Z5585 u63 63) u127 127),Z1816,Z1816⟩,⟨(R Z2501 u128 128),Z6715,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3335,Z7197,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7259,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z4557 u106 106) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z5713 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2585,(R Z6744 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z219 65),Z3651,Z7395,(R u65 Z219 65)⟩,⟨Z1182,Z5084,Z1182,Z1182⟩,⟨Z2013,Z5974,Z2013,Z2013⟩,⟨(R u117 Z2739 117),Z6884,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3860,(R Z7557 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1388,(R (R Z5285 u87 87) u109 109),Z1388,Z1388⟩,⟨(R Z2162 u46 46),Z6246,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2910 u128 128),Z7004,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4253,Z7785,(R u15 Z713 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5463 u63 63) u127 127),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6482,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3062,Z7123,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,Z7294,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4633 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1924,Z1924⟩,⟨Z2639,Z6773,Z2639,Z2639⟩⟩,⟨⟨(R u15 Z301 15),Z3715,Z7431,(R u15 Z301 15)⟩,⟨(R u57 Z1239 57),(R Z5138 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z6052,Z2033,Z2033⟩,⟨(R u53 Z2756 53),Z6906,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z546,(R (R Z3970 u63 63) u127 127),Z7603,Z546⟩,⟨Z1424,(R (R Z5326 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2220,Z6302,Z2220,Z2220⟩,⟨(R u121 Z2933 121),(R Z7031 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4314,Z7824,(R u15 Z731 15)⟩,⟨Z1726,(R Z5524 u109 109),Z1726,Z1726⟩,⟨(R (R Z2448 u109 109) u127 127),Z6580,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3102,Z7156,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3550,Z7329,(R u4 Z154 4)⟩,⟨Z1082,(R (R Z4692 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1963,(R (R Z5813 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2677,Z6803,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z353 4),Z3756,Z7462,(R u4 Z353 4)⟩,⟨(R Z1311 u30 30),(R (R Z5186 u63 63) u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2065,Z6122,Z2065,Z2065⟩,⟨(R u117 Z2789 117),(R Z6928 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4152 u106 106),Z7665,(R u68 Z586 68)⟩,⟨(R Z1471 u30 30),(R (R Z5372 u63 63) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2239,Z6366,Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z7062,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4402,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,(R Z5563 u109 109),Z1789,Z1789⟩,⟨(R u64 Z2474 64),Z6648,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R u64 Z3278 64),Z7182,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3589,(R Z7366 u46 46),(R u68 Z170 68)⟩,⟨(R u94 Z1117 94),(R (R Z4731 u63 63) u127 127),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z1984,(R (R Z5852 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2710,Z6851,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z418 65),Z3799,Z7490,(R u65 Z418 65)⟩,⟨Z1347,(R (R Z5227 u87 87) u109 109),Z1347,Z1347⟩,⟨(R u57 Z2086 57),Z6184,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2876 64),Z6956,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4188 u63 63) u127 127),(R Z7708 u46 46),(R (R Z651 u79 79) u109 109)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R Z5402 u63 63) u127 127),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2285,Z6430,Z2285,Z2285⟩,⟨(R u57 Z3002 57),Z7087,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z916,Z4496,Z916,Z916⟩,⟨(R u4 Z1825 4),(R (R Z5662 u63 63) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2505 u128 128),Z6722,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7263,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4577 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2601,Z6749,Z2601,Z2601⟩⟩,⟨⟨(R u14 Z243 14),Z3677,(R Z7407 u46 46),(R u14 Z243 14)⟩,⟨Z1205,Z5095,Z1205,Z1205⟩,⟨Z2020,(R Z6013 u46 46),Z2020,Z2020⟩,⟨(R u117 Z2743 117),Z6888,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z3873,(R Z7574 u46 46),Z493⟩,⟨Z1392,(R Z5292 u87 87),Z1392,Z1392⟩,⟨Z2198,Z6260,Z2198,Z2198⟩,⟨(R u57 Z2917 57),Z7009,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4273 u106 106),(R Z7791 u46 46),(R u15 Z717 15)⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3072,Z7137,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3530,Z7299,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1947,(R Z5783 u106 106),Z1947,Z1947⟩,⟨Z2649,Z6777,Z2649,Z2649⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3721,Z7439,(R (R Z332 u79 79) u87 87)⟩,⟨(R u121 Z1268 121),(R Z5152 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z6074,Z2052,Z2052⟩,⟨(R u53 Z2760 53),Z6912,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4127,(R Z7639 u46 46),(R u4 Z555 4)⟩,⟨Z1429,Z5333,Z1429,Z1429⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z7040,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z4365 u63 63) u127 127),Z7834,(R u15 (R u14 Z762 14) 15)⟩,⟨Z1736,(R (R Z5531 u63 63) u127 127),Z1736,Z1736⟩,⟨(R (R Z2452 u79 79) u127 127),Z6592,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7161,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3568,Z7338,(R u4 Z158 4)⟩,⟨(R Z1098 u30 30),(R (R Z4708 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,(R Z5819 u109 109),Z1968,Z1968⟩,⟨Z2694,Z6820,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z367 68),Z3763,Z7468,(R u68 Z367 68)⟩,⟨(R u94 Z1315 94),(R (R Z5192 u63 63) u127 127),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2070,Z6150,Z2070,Z2070⟩,⟨(R u53 Z2810 53),Z6933,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4166,(R Z7674 u46 46),(R u68 Z592 68)⟩,⟨(R u94 Z1475 94),(R Z5377 u106 106),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2243,Z6382,Z2243,Z2243⟩,⟨(R u57 Z2954 57),Z7066,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z879,Z4409,Z879,Z879⟩,⟨Z1799,Z5568,Z1799,Z1799⟩,⟨Z2484,Z6664,Z2484,Z2484⟩,⟨(R u64 (R (R Z3288 u32 32) u63 63) 64),Z7186,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3595,(R Z7373 u46 46),(R u68 Z174 68)⟩,⟨Z1121,(R Z5059 u87 87),Z1121,Z1121⟩,⟨Z1998,(R (R Z5861 u63 63) u127 127),Z1998,Z1998⟩,⟨Z2716,Z6857,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z427 65),Z3808,(R Z7508 u46 46),(R u65 Z427 65)⟩,⟨Z1363,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1363,Z1363⟩,⟨(R u57 Z2095 57),Z6198,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2882,Z6973,Z2882,Z2882⟩⟩,⟨⟨(R u14 Z663 14),(R Z4198 u87 87),Z7720,(R u14 Z663 14)⟩,⟨(R u15 Z1567 15),Z5413,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2291 u106 106),Z6440,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3015 57),Z7096,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z938,(R (R Z4509 u63 63) u127 127),Z938,Z938⟩,⟨(R u4 Z1833 4),(R Z5680 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6729,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7221,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3378,(R Z7234 u46 46),(R u1 Z13 1)⟩,⟨(R Z964 u87 87),Z4520,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1848 68),(R (R Z5692 u63 63) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6736,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3635,(R Z7384 u46 46),(R u65 Z206 65)⟩,⟨Z1135,(R (R (R Z5072 u63 63) u87 87) u127 127),Z1135,Z1135⟩,⟨Z2005,Z5869,Z2005,Z2005⟩,⟨(R u53 Z2725 53),Z6871,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z440,Z3833,Z7531,Z440⟩,⟨Z1377,(R (R (R Z5267 u63 63) u87 87) u127 127),Z1377,Z1377⟩,⟨Z2138,Z6222,Z2138,Z2138⟩,⟨Z2898,Z6979,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z706 15),(R Z4236 u87 87),(R Z7772 u46 46),(R u15 Z706 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5423 u109 109),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2318 u46 46),Z6462,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3040 121),Z7109,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z7279 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4588 u63 63) u106 106) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R (R Z5751 u63 63) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2610,Z6761,Z2610,Z2610⟩⟩,⟨⟨Z270,Z3691,(R Z7419 u46 46),Z270⟩,⟨(R u96 Z1222 96),Z5111,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2025,Z6034,Z2025,Z2025⟩,⟨(R u117 Z2749 117),(R Z6897 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z529,Z3878,Z7586,Z529⟩,⟨Z1398,(R Z5308 u87 87),Z1398,Z1398⟩,⟨Z2211,(R Z6280 u46 46),Z2211,Z2211⟩,⟨(R u57 Z2926 57),Z7019,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4301,(R Z7804 u46 46),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2408 15),(R Z6518 u46 46),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3092,Z7142,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3539,Z7305,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4672 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R Z5789 u109 109),Z1952,Z1952⟩,⟨Z2665,Z6787,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3732,Z7454,(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R Z5164 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,Z6092,Z2057,Z2057⟩,⟨(R u117 Z2781 117),Z6919,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4141,(R Z7656 u46 46),(R u4 Z564 4)⟩,⟨Z1436,(R Z5353 u106 106),Z1436,Z1436⟩,⟨Z2232,(R Z6334 u46 46),Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z7050,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4377,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5548 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2461,Z6622,Z2461,Z2461⟩,⟨Z3158,(R Z7168 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3579,Z7347,(R u68 Z163 68)⟩,⟨(R u94 Z1104 94),(R (R Z4720 u63 63) u127 127),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1973,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1973,Z1973⟩,⟨Z2701,Z6827,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z378 68),Z3782,Z7476,(R u68 Z378 68)⟩,⟨(R u94 Z1327 94),(R Z5203 u87 87),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2077,Z6162,Z2077,Z2077⟩,⟨(R u117 Z2835 117),Z6940,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4175,Z7685,(R u14 Z609 14)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5391 u109 109),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2267,Z6406,Z2267,Z2267⟩,⟨(R u121 Z2976 121),Z7076,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z890,(R (R Z4418 u63 63) u127 127),Z890,Z890⟩,⟨Z1813,(R (R Z5580 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2493,(R Z6694 u46 46),Z2493,Z2493⟩,⟨Z3325,Z7194,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,Z7242,(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R (R Z4550 u63 63) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1857 68),(R (R Z5704 u63 63) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,Z6741,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z213 65),Z3644,Z7389,(R u65 Z213 65)⟩,⟨Z1153,(R Z5078 u106 106),Z1153,Z1153⟩,⟨Z2010,Z5958,Z2010,Z2010⟩,⟨(R u53 Z2736 53),(R Z6878 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3840,Z7537,(R u14 Z459 14)⟩,⟨Z1384,(R (R (R (R Z5276 u63 63) u87 87) u106 106) u127 127),Z1384,Z1384⟩,⟨(R Z2159 u46 46),Z6236,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2907 u128 128),Z6989,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4249 u63 63) u87 87) u127 127),Z7782,(R u15 Z710 15)⟩,⟨(R u96 Z1640 96),(R Z5444 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2388,Z6474,Z2388,Z2388⟩,⟨(R u64 Z3057 64),Z7115,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7284,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R Z4620 u63 63) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R (R Z5766 u106 106) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2634,Z6767,Z2634,Z2634⟩⟩,⟨⟨(R Z279 u78 78),Z3710,Z7427,(R Z279 u78 78)⟩,⟨(R u96 Z1228 96),Z5133,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2029,Z6042,Z2029,Z2029⟩,⟨Z2753,Z6902,Z2753,Z2753⟩⟩,⟨⟨Z543,Z3890,Z7600,Z543⟩,⟨(R Z1419 u32 32),Z5315,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2216,Z6288,Z2216,Z2216⟩,⟨(R u121 Z2930 121),Z7025,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4311 u63 63) u127 127),Z7815,(R u15 Z727 15)⟩,⟨Z1715,(R (R Z5507 u63 63) u127 127),Z1715,Z1715⟩,⟨(R u15 Z2416 15),Z6524,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3099 u128 128),Z7150,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3546,Z7320,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z4685,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R (R Z5806 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2669,Z6791,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z347 4),Z3738,Z7458,(R u4 Z347 4)⟩,⟨Z1290,(R (R Z5177 u63 63) u127 127),Z1290,Z1290⟩,⟨Z2061,Z6110,Z2061,Z2061⟩,⟨(R u117 Z2785 117),Z6924,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4148,Z7661,(R u68 Z580 68)⟩,⟨Z1447,(R (R Z5362 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z7056,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4393,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5559 u109 109),Z1773,Z1773⟩,⟨(R u64 Z2471 64),(R Z6640 u46 46),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R Z3205 u128 128),Z7176,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3585,Z7363,(R u68 Z167 68)⟩,⟨(R u94 Z1113 94),(R (R Z4728 u63 63) u127 127),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1977,(R (R Z5846 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2706,Z6848,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z389 1),Z3787,(R Z7483 u46 46),(R u1 Z389 1)⟩,⟨Z1341,(R (R (R Z5221 u63 63) u87 87) u127 127),Z1341,Z1341⟩,⟨Z2081,Z6174,Z2081,Z2081⟩,⟨(R u64 Z2868 64),Z6944,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4185 u63 63) u127 127),Z7702,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5397,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2275,Z6422,Z2275,Z2275⟩,⟨(R Z2998 u106 106),Z7080,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z913,(R Z4481 u109 109),Z913,Z913⟩,⟨Z1817,(R (R Z5586 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2502,Z6716,Z2502,Z2502⟩,⟨Z3337,(R Z7198 u46 46),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7260,(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4561 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z5714 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2598,Z6745,Z2598,Z2598⟩⟩,⟨⟨Z228,Z3671,Z7398,Z228⟩,⟨Z1186,(R (R Z5087 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2014,Z5984,Z2014,Z2014⟩,⟨(R u117 Z2740 117),Z6885,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3861,(R Z7562 u46 46),(R Z490 u106 106)⟩,⟨Z1389,(R (R Z5288 u87 87) u109 109),Z1389,Z1389⟩,⟨Z2189,Z6250,Z2189,Z2189⟩,⟨(R Z2911 u128 128),(R Z7005 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4257,(R Z7787 u46 46),(R u15 Z714 15)⟩,⟨(R u96 Z1649 96),(R (R Z5465 u106 106) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6484,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u64 Z3069 64),(R Z7124 u46 46),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,Z7295,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4637 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z5776 u106 106),Z1937,Z1937⟩,⟨Z2645,Z6774,Z2645,Z2645⟩⟩,⟨⟨Z304,Z3716,Z7432,Z304⟩,⟨(R u57 Z1242 57),(R (R Z5147 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6056,Z2038,Z2038⟩,⟨(R u53 Z2757 53),Z6908,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4121 u87 87),(R Z7619 u46 46),(R u4 Z548 4)⟩,⟨(R u96 Z1425 96),Z5328,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2221,Z6304,Z2221,Z2221⟩,⟨(R u121 Z2934 121),Z7034,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z758,Z4346,(R Z7827 u46 46),Z758⟩,⟨Z1729,Z5525,Z1729,Z1729⟩,⟨(R (R Z2449 u79 79) u109 109),Z6582,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3103 u128 128),Z7158,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3563,Z7334,(R u4 Z155 4)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1964,(R (R Z5815 u63 63) u127 127),Z1964,Z1964⟩,⟨Z2679,Z6806,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z361 68),Z3758,(R Z7464 u46 46),(R u68 Z361 68)⟩,⟨Z1312,Z5188,Z1312,Z1312⟩,⟨Z2066,Z6126,Z2066,Z2066⟩,⟨Z2806,Z6929,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z587 68),(R Z4157 u109 109),(R Z7669 u46 46),(R u68 Z587 68)⟩,⟨(R Z1472 u30 30),(R Z5373 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2240,Z6368,Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z7063,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z864,Z4404,Z864,Z864⟩,⟨Z1791,(R Z5564 u109 109),Z1791,Z1791⟩,⟨(R Z2476 u46 46),Z6654,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u64 Z3281 64),Z7183,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3591,Z7367,(R u68 Z171 68)⟩,⟨Z1118,(R (R Z4732 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1986,(R (R Z5856 u63 63) u127 127),Z1986,Z1986⟩,⟨Z2713,(R Z6852 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z421 65),Z3801,Z7492,(R u65 Z421 65)⟩,⟨Z1348,(R Z5228 u87 87),Z1348,Z1348⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2877 64),Z6962,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4189 u87 87),Z7709,(R u14 Z653 14)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨Z2287,Z6432,Z2287,Z2287⟩,⟨(R u57 Z3003 57),(R Z7091 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z917,Z4499,Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z5669 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2506 u128 128),Z6725,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3352,Z7203,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z7265,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4581 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R (R Z5737 u63 63) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2602,Z6751,Z2602,Z2602⟩⟩,⟨⟨(R u14 Z248 14),Z3680,Z7408,(R u14 Z248 14)⟩,⟨(R Z1207 u32 32),(R (R Z5101 u63 63) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2021,(R Z6016 u46 46),Z2021,Z2021⟩,⟨(R u117 Z2744 117),Z6889,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3874,Z7575,(R u15 Z512 15)⟩,⟨Z1393,(R Z5296 u87 87),Z1393,Z1393⟩,⟨Z2204,Z6269,Z2204,Z2204⟩,⟨(R u57 Z2918 57),Z7010,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4281 u109 109),Z7794,(R u15 Z718 15)⟩,⟨(R u65 Z1689 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,Z6510,Z2402,Z2402⟩,⟨Z3076,Z7138,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3531,Z7301,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R Z5784 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2658,Z6780,Z2658,Z2658⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3725,(R Z7440 u46 46),(R (R Z333 u79 79) u87 87)⟩,⟨(R u121 Z1270 121),(R Z5153 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,Z6076,Z2053,Z2053⟩,⟨(R u53 Z2761 53),(R Z6913 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4128,Z7640,(R u4 Z557 4)⟩,⟨Z1430,Z5334,Z1430,Z1430⟩,⟨Z2225,Z6316,Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z7042,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4366 u63 63) u127 127),(R Z7837 u46 46),(R u96 Z803 96)⟩,⟨Z1744,(R Z5534 u109 109),Z1744,Z1744⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6594,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7163 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3569,(R Z7339 u46 46),(R u68 Z159 68)⟩,⟨Z1099,Z4713,Z1099,Z1099⟩,⟨Z1969,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1969,Z1969⟩,⟨Z2697,Z6821,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z371 68),Z3775,(R Z7470 u46 46),(R u68 Z371 68)⟩,⟨(R u94 Z1319 94),(R Z5193 u87 87),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2071,(R Z6153 u46 46),Z2071,Z2071⟩,⟨(R u53 Z2818 53),Z6934,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z595,Z4167,Z7675,Z595⟩,⟨(R u94 Z1476 94),(R Z5378 u106 106),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2245,Z6390,Z2245,Z2245⟩,⟨(R u57 Z2955 57),Z7069,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z882,Z4410,Z882,Z882⟩,⟨Z1802,Z5570,Z1802,Z1802⟩,⟨Z2485,Z6666,Z2485,Z2485⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7189,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩⟩,⟨⟨⟨Z175,Z3596,Z7374,Z175⟩,⟨(R u94 Z1122 94),(R Z5061 u87 87),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2000,(R (R Z5862 u63 63) u127 127),Z2000,Z2000⟩,⟨Z2717,(R Z6859 u46 46),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z428 65),Z3809,Z7509,(R u65 Z428 65)⟩,⟨Z1367,(R Z5247 u87 87),Z1367,Z1367⟩,⟨(R u57 Z2100 57),Z6200,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2891,Z6974,Z2891,Z2891⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4212 u87 87),(R Z7723 u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u15 Z1570 15),(R (R Z5414 u63 63) u127 127),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2292 u106 106),Z6442,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3027 121),Z7098,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z940,(R (R Z4510 u63 63) u127 127),Z940,Z940⟩,⟨(R u4 Z1834 4),(R Z5683 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6732,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R Z7223 u46 46),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39978 ok39978)
