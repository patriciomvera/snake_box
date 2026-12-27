import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s20520 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 113261777895476) (lf 286731) (lf 286731)) (node (lf 33538124849165) (lf 6936642381429482881036) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 7674701321951836094524) (lf 131405532684431) (lf 131405532684431)) (lf 9224480056518695862450)) (node (node (lf 5436088337) (lf 8486466156383682871372) (lf 5436088337) (lf 5436088337)) (node (lf 797232803100295312) (lf 6936696425724523053070) (lf 797232803100295312) (lf 797232803100295312)) (lf 137453719216338) (lf 3293449)) (node (node (lf 50031738707979) (lf 1022435872601735188) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 846759197344481302) (lf 1548349) (lf 1548349)) (lf 62129454243913) (lf 3260753)) (node (node (lf 10773132750418941878306) (lf 1022413883576811558) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5436416071) (lf 14764720154) (lf 5436416071) (lf 5436416071)) (lf 7584211023) (lf 7896044219945569435678))) (node (node (node (lf 1646737) (lf 7896134307331279798330) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 972854491231764492) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595473) (lf 7969930296323065118788) (lf 132505178595473) (lf 132505178595473)) (lf 7986798679)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 990900779202691086) (lf 33538930286629) (lf 33538930286629)) (lf 52232641437727) (lf 3440925)) (node (node (lf 18144022454295) (lf 124809334931478) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150149804) (lf 990883187553255446) (lf 138551150149804) (lf 138551150149804)) (lf 1080992018976014504) (lf 3318163)) (node (node (lf 6912598055) (lf 1022435875017654328) (lf 6912598055) (lf 6912598055)) (node (lf 15638077641) (lf 990893083829141536) (lf 15638077641) (lf 15638077641)) (lf 17114718383) (lf 8486529181489698734110))) (node (node (node (lf 5167751181) (lf 117661569302606) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943849737030778894) (lf 6936768482219049484300) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1531287650483863572) (lf 1711436586065756220)) (node (node (lf 118208171548823) (lf 1022408384273760268) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 1044916484389945364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 843875) (lf 3375405)) (node (node (lf 34636696838159) (lf 124808529051674) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650795946142) (lf 1044917583902130198) (lf 139650795946142) (lf 139650795946142)) (lf 1958115) (lf 3285391)) (node (node (lf 7046766629) (lf 124807321206846) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 8560226086891635212320) (lf 1679437) (lf 1679437)) (lf 16175177905) (lf 112161729380396))) (node (node (node (lf 113810124955787) (lf 138553095848026) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715618958) (lf 666610811921399822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1108004270019068054) (lf 17114718399)) (node (node (lf 5972959257) (lf 1022405085873045518) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 7010609506107596963860) (lf 1531963) (lf 1531963)) (lf 9003056068993060733092) (lf 3473723)) (node (node (lf 10805829777) (lf 1022435873407041568) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 120958090608666) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 3473789)) (node (node (lf 3154485291) (lf 124809335472216) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 990896382766727206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111830139851395718072385586) (lf 8043699246124900122670)))) (node (node (node (node (lf 1335435) (lf 126455917625396) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 666609716973174796) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656526) (lf 7969876248729490063420) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8389566517)) (node (node (lf 11879456911) (lf 117661569302606) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 990879888481452046) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14832853197) (lf 3211535)) (node (node (lf 4093911067) (lf 1044959918052671508) (lf 4093911067) (lf 4093911067)) (node (lf 68723570860077) (lf 120956345597974) (lf 68723570860077) (lf 68723570860077)) (lf 13282160193960348811304) (lf 3539285)) (node (node (lf 99517413499043) (lf 120957419937830) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 6493992592248802672672) (lf 7047028805) (lf 7047028805)) (lf 7449927727) (lf 117658348077086))) (node (node (node (lf 109962438312080) (lf 9298140900131284402234) (lf 109962438312080) (lf 109962438312080)) (node (lf 8707709976289488486540) (lf 6125039685380314759180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8855378520966094717072) (lf 1044956072983199812) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17114783959)) (node (node (lf 1220629) (lf 125358956118106) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 6936651393026784149524) (lf 103916265447603) (lf 103916265447603)) (lf 14832836817) (lf 3211553)) (node (node (lf 18144022421519) (lf 124805307432986) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341883) (lf 7231970436092025864214) (lf 8523341883) (lf 8523341883)) (lf 892971) (lf 3457381)) (node (node (lf 95668787273890) (lf 1022424880169648188) (lf 95668787273890) (lf 95668787273890)) (node (lf 5167996995) (lf 7969840204539308245024) (lf 5167996995) (lf 5167996995)) (lf 62129856913489) (lf 8043591158634331406380))) (node (node (node (lf 112711552868493) (lf 131955220676686) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 990893082486964236) (lf 105015240155303) (lf 105015240155303)) (lf 48934106488855) (lf 16980549821)) (node (node (lf 117657945956498) (lf 1022421578413490188) (lf 117657945956498) (lf 117657945956498)) (node (lf 4228325399) (lf 6936696429023057936404) (lf 4228325399) (lf 4228325399)) (lf 1859747) (lf 3457327)) (node (node (lf 88521357582479) (lf 15234482202) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161584323) (lf 846764694902669338) (lf 14161584323) (lf 14161584323)) (lf 1859787) (lf 3391859)) (node (node (lf 11342766245) (lf 1022435875822960708) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 990888686051000356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132506789224625) (lf 6862999539014284247086))) (node (node (node (lf 927828394321764490) (lf 1867876) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 62125695672337) (lf 666610816484802574) (lf 62125695672337) (lf 62125695672337)) (lf 1549287205854838808) (lf 2072817)) (node (node (lf 12416393367) (lf 124809334865934) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 846758100114833428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 108203214782563847118798886) (lf 3547567)) (node (node (lf 2885984291) (lf 137999447474208) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504451858498) (lf 936852081955274778) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7315497005) (lf 3383707)) (node (node (lf 11611234467) (lf 15235514462) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 8560118009296671146032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007251) (lf 119858445107246)))) (node (node (node (node (lf 1597603) (lf 117660227125306) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 7010438364923710062604) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843418185) (lf 990906279847919676) (lf 62127843418185) (lf 62127843418185)) (lf 16980549861)) (node (node (lf 14026940557) (lf 125358150811726) (lf 14026940557) (lf 14026940557)) (node (lf 483379) (lf 6936768483318561112078) (lf 483379) (lf 483379)) (lf 138553297944780) (lf 3326223)) (node (node (lf 2214764557) (lf 1022407285433204758) (lf 2214764557) (lf 2214764557)) (node (lf 8389107757) (lf 6125039690877872898070) (lf 8389107757) (lf 8389107757)) (lf 132506789404873) (lf 3277145)) (node (node (lf 125906229469349) (lf 1044959919260631078) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 7010510433512864399392) (lf 13490512069) (lf 13490512069)) (lf 16175194343) (lf 139648580960286))) (node (node (node (lf 1812062219) (lf 113263388508236) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 7674566187574735667212) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 120960238469200) (lf 6107619411) (lf 6107619411)) (lf 1007707)) (node (node (lf 10201768082) (lf 138553766936676) (lf 10201768082) (lf 10201768082)) (node (lf 103916265447589) (lf 747678904554307604) (lf 103916265447589) (lf 103916265447589)) (lf 14832771233) (lf 3195173)) (node (node (lf 52229017165839) (lf 124806381305882) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 990895282181341206) (lf 8523341855) (lf 8523341855)) (lf 811051) (lf 3424615)) (node (node (lf 126455515504802) (lf 138003474776124) (lf 126455515504802) (lf 126455515504802)) (node (lf 13758980291) (lf 990896382364074016) (lf 13758980291) (lf 13758980291)) (lf 13577312605488510992464) (lf 113261241024556))) (node (node (node (lf 112161729912970) (lf 119861129461846) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015105904783) (lf 990895281510252556) (lf 105015105904783) (lf 105015105904783)) (lf 119311441748119) (lf 9335178535360133824700)) (node (node (lf 1677910037) (lf 124809334849548) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544167936022) (lf 720657310548230164) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 107598678076771388835266596) (lf 3260721)) (node (node (lf 87971601760398) (lf 1022408385615937568) (lf 87971601760398) (lf 87971601760398)) (node (lf 1613893) (lf 120957016735770) (lf 1613893) (lf 1613893)) (lf 1663147) (lf 3252619)) (node (node (lf 11879653541) (lf 1022431477910601798) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 990899681167441956) (lf 121510062301381) (lf 121510062301381)) (lf 958563) (lf 117659421818926))) (node (node (node (lf 1140973581) (lf 138553901154406) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 990874390923231246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 50033349713947) (lf 3416479)) (node (node (lf 14563877013) (lf 1022405086275698708) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 990900779605344276) (lf 105016045559979) (lf 105016045559979)) (lf 128108608413863) (lf 3293511)) (node (node (lf 12013838499) (lf 1022418281489170468) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 1044938474622779418) (lf 127007486173379) (lf 127007486173379)) (lf 16980484325) (lf 3506559)) (node (node (lf 12550791339) (lf 5903597691702104670220) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784527) (lf 990899681972748336) (lf 52232238784527) (lf 52232238784527)) (lf 2023635) (lf 102266661453876)))) (node (node (node (node (lf 598033) (lf 1523770) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 792710503452590092) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226405969936) (lf 990906279982137406) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2023543)) (node (node (lf 1543675923) (lf 119861129461846) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 7010609502809062080526) (lf 12550824099) (lf 12550824099)) (lf 69825364451407) (lf 3277079)) (node (node (lf 1279055281669750804) (lf 1022424877619511318) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 139100905971885) (lf 7674566193072293806102) (lf 139100905971885) (lf 139100905971885)) (lf 1080992019110461608) (lf 3440987)) (node (node (lf 1026919682362613922) (lf 124809335144496) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14027399365) (lf 990888685782564896) (lf 14027399365) (lf 14027399365)) (lf 17114718439) (lf 113260301500446))) (node (node (node (lf 11476787339) (lf 131955086458956) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 8560009903114404757516) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 127558113624158) (lf 14698569923) (lf 14698569923)) (lf 2056411)) (node (node (lf 1237015) (lf 1022399588180606988) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 936830091722440724) (lf 103915996881045) (lf 103915996881045)) (lf 1777825) (lf 3162407)) (node (node (lf 52228882915351) (lf 124807320944666) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551768223) (lf 990899680227917846) (lf 140200551768223) (lf 140200551768223)) (lf 1941731) (lf 3342697)) (node (node (lf 3825541159) (lf 1022431477373730878) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 7674737335355692335136) (lf 14698537163) (lf 14698537163)) (lf 16175194289) (lf 131952938975276))) (node (node (node (lf 9961448981879765196810) (lf 139652339056726) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 7010555477762724118670) (lf 990900779068473356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 118211661586583) (lf 14093884496544902398014)) (node (node (lf 2214797333) (lf 1022398488803180558) (lf 2214797333) (lf 2214797333)) (node (lf 12416614552) (lf 6936768486617095995412) (lf 12416614552) (lf 12416614552)) (lf 130307497435301) (lf 3227961)) (node (node (lf 104464276177038) (lf 1130507970812559392) (lf 104464276177038) (lf 104464276177038)) (node (lf 112163609419970) (lf 855775192826560538) (lf 112163609419970) (lf 112163609419970)) (lf 8389533805) (lf 3375485)) (node (node (lf 15637815465) (lf 1022435876628267088) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 8560081975002093977638) (lf 121509793800333) (lf 121509793800333)) (lf 974899) (lf 1425454))) (node (node (node (lf 2214731789) (lf 2064508) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849705) (lf 855761998686928910) (lf 132503030849705) (lf 132503030849705)) (lf 12765696388194831515674) (lf 3178761)) (node (node (lf 3959676955) (lf 1022420479438716948) (lf 3959676955) (lf 3959676955)) (node (lf 1126004373065261234) (lf 1044956069761974292) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1908841) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 124809335046180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278210) (lf 120959567183898) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16980484269) (lf 94568603549726)) (node (node (lf 6862972516324592599178) (lf 5903624713299868942348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300559) (lf 990895284463042616) (lf 114912858300559) (lf 114912858300559)) (lf 2056371) (lf 131953475846196))))) (node (node (node (node (node (lf 286739) (lf 117659824472116) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651596) (lf 7674512144379207122956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071971074416656582) (lf 7969849227131725791292) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2007157)) (node (node (lf 5436219409) (lf 125358016593996) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328744) (lf 7010483402019495477262) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 137453719216330) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 124809334915092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124085) (lf 855766396733440022) (lf 4094124085) (lf 4094124085)) (lf 62129454227529) (lf 3293521)) (node (node (lf 10773348923201055662114) (lf 1022418281623388198) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5973286983) (lf 127558113624090) (lf 5973286983) (lf 5973286983)) (lf 7584210991) (lf 102265185058846))) (node (node (node (lf 1384601) (lf 113262180548666) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 120955674509324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948557) (lf 8560226106682844512324) (lf 16174948557) (lf 16174948557)) (lf 974951)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 990906276760911886) (lf 33538930286613) (lf 33538930286613)) (lf 69825364418591) (lf 3490077)) (node (node (lf 18144022454287) (lf 138003474464790) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 990888685111476246) (lf 1564735) (lf 1564735)) (lf 909421) (lf 3342687)) (node (node (lf 10847144907794660253730) (lf 124809335210040) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15638143177) (lf 7010609512704666730528) (lf 15638143177) (lf 15638143177)) (lf 16040714415) (lf 95669054717996))) (node (node (node (lf 9887797121270329483274) (lf 119860592590926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318524510375) (lf 7674638245168773726220) (lf 97318524510375) (lf 97318524510375)) (lf 1761367) (lf 1711436586065690684)) (node (node (lf 118208171532435) (lf 792710506875322380) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 6125039689778361270292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876195) (lf 3440941)) (node (node (lf 52228882882575) (lf 124809065988122) (lf 52228882882575) (lf 52228882882575)) (node (lf 4765294659) (lf 747685501624123418) (lf 4765294659) (lf 4765294659)) (lf 2056431) (lf 3457393)) (node (node (lf 3825606697) (lf 138001460740158) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 120957017243680) (lf 44535388872717) (lf 44535388872717)) (lf 132507057660081) (lf 8412679162496524402732))) (node (node (node (lf 113811198697611) (lf 139652607492186) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 5903624714399380570126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076770979996205891734) (lf 1148555360443678910)) (node (node (lf 5973155865) (lf 1022413881966198798) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 7674692292762348781588) (lf 34638710399003) (lf 34638710399003)) (lf 9003074083391570215076) (lf 3506491)) (node (node (lf 88521290481808) (lf 124809335013408) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 96763331870746) (lf 56630687948871) (lf 56630687948871)) (lf 7315693613) (lf 3506557)) (node (node (lf 3959791659) (lf 124809066037336) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 990899681301659686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669) (lf 7896134300734210031662)))) (node (node (node (node (lf 1597579) (lf 131953475846196) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 8559955859918876213260) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416623758) (lf 990899682778054716) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 958565)) (node (node (lf 14026940559) (lf 9298122896727891165262) (lf 14026940559) (lf 14026940559)) (node (lf 434227) (lf 720654012013346830) (lf 434227) (lf 434227)) (lf 16980353243) (lf 3244303)) (node (node (lf 1812111373) (lf 124804636295190) (lf 1812111373) (lf 1812111373)) (node (lf 8389107771) (lf 82469680529430) (lf 8389107771) (lf 8389107771)) (lf 13282160193960214593576) (lf 3424599)) (node (node (lf 125905692565667) (lf 124809335062566) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 7674584212968361459744) (lf 5973352521) (lf 5973352521)) (lf 8523735119) (lf 119857371365406))) (node (node (node (lf 1138699) (lf 8486529196882861523002) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 6493974566855176880140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 990906280519008326) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 204821) (lf 126458467762266) (lf 204821) (lf 204821)) (node (lf 101716973740181) (lf 7305586274501646270484) (lf 101716973740181) (lf 101716973740181)) (lf 1810649) (lf 3244321)) (node (node (lf 34636831121431) (lf 137999446966298) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216705583) (lf 7305757412386998288406) (lf 69823216705583) (lf 69823216705583)) (lf 909411) (lf 3506533)) (node (node (lf 1035923583082487970) (lf 1022431477239513148) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6107537483) (lf 990895282852429856) (lf 6107537483) (lf 6107537483)) (lf 62129856716849) (lf 102266124582956))) (node (node (node (lf 94567664820362) (lf 1687630) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318524477583) (lf 7010609501709550452748) (lf 97318524477583) (lf 97318524477583)) (lf 52232641372183) (lf 16980484317)) (node (node (lf 117658348617879) (lf 1022425976460066828) (lf 117658348617879) (lf 117658348617879)) (node (lf 3825524759) (lf 7674566191972782178324) (lf 3825524759) (lf 3825524759)) (lf 1876069) (lf 3178801)) (node (node (lf 105014166282391) (lf 16845094938) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624729795) (lf 855771894291628058) (lf 13624729795) (lf 13624729795)) (lf 1859755) (lf 3424627)) (node (node (lf 11879653543) (lf 124809335308356) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 990893084097576996) (lf 114912724082829) (lf 114912724082829)) (lf 16174948529) (lf 102266258800686))) (node (node (node (lf 927837190414786698) (lf 138553766936676) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11215841098488869093392) (lf 675618011176157198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564384969) (lf 17047716080)) (node (node (lf 14563877015) (lf 124804099981326) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 8560136008302017871892) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 108203214782563297027211302) (lf 3211591)) (node (node (lf 3422855203) (lf 1044959918857977888) (lf 3422855203) (lf 3422855203)) (node (lf 118211393167559) (lf 972880879511109658) (lf 118211393167559) (lf 118211393167559)) (lf 16175177957) (lf 3408255)) (node (node (lf 12550774955) (lf 16846127198) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 990895283926171696) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 125356003328046)))) (node (node (node (node (lf 106663500726410) (lf 119859250413626) (lf 106663500726410) (lf 106663500726410)) (node (lf 97318390243469) (lf 990874390789013516) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 990910677894496316) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16980549813)) (node (node (lf 11879587985) (lf 8855473096552094679118) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 7674638246268285353998) (lf 12550840499) (lf 12550840499)) (lf 52232909938767) (lf 3162391)) (node (node (lf 4093911061) (lf 1022408384944848918) (lf 4093911061) (lf 4093911061)) (node (lf 103916399665325) (lf 6493974572352735019030) (lf 103916399665325) (lf 103916399665325)) (lf 132506789388489) (lf 3342681)) (node (node (lf 125906229502117) (lf 1022418282294476848) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 990883188224344096) (lf 14027399367) (lf 14027399367)) (lf 17114734831) (lf 7896125284738862252062))) (node (node (node (lf 9597722763) (lf 117661435084876) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 7969714092754625363980) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 1044956073788506192) (lf 14698602707) (lf 14698602707)) (lf 1007675)) (node (node (lf 98966248267922) (lf 138553901154406) (lf 98966248267922) (lf 98966248267922)) (node (lf 103916265447573) (lf 792714901499101204) (lf 103916265447573) (lf 103916265447573)) (lf 1810593) (lf 3227941)) (node (node (lf 52231030448159) (lf 124806918242330) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015911243935) (lf 846759199626461206) (lf 105015911243935) (lf 105015911243935)) (lf 614443) (lf 3457383)) (node (node (lf 1384489) (lf 124807186989116) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 855771896439357472) (lf 14698520779) (lf 14698520779)) (lf 13577312605488510992432) (lf 117659287601196))) (node (node (node (lf 112161729937549) (lf 131955757547606) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015105872015) (lf 846753702068322316) (lf 105015105872015) (lf 105015105872015)) (lf 135804250415303) (lf 2089087)) (node (node (lf 2214797335) (lf 138003474382860) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 8560009907512451268628) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 130307766132901) (lf 3309873)) (node (node (lf 104464343359638) (lf 1022413883174158368) (lf 104464343359638) (lf 104464343359638)) (node (lf 55530505183301) (lf 87967238717466) (lf 55530505183301) (lf 55530505183301)) (lf 9224444023323630321834) (lf 3449251)) (node (node (lf 12416524453) (lf 1022435875957178438) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 990906278237306916) (lf 114912724033677) (lf 114912724033677)) (lf 958547) (lf 119858445107246))) (node (node (node (lf 2214731791) (lf 1966192) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526761) (lf 675618015739559950) (lf 97318524526761) (lf 97318524526761)) (lf 12765696389844703002698) (lf 3449251)) (node (node (lf 12416458905) (lf 1022407285298987028) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648939) (lf 990906277163565076) (lf 103916399648939) (lf 103916399648939)) (lf 9076870068535266394310) (lf 3342663)) (node (node (lf 11476983971) (lf 1022420480512458788) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 120959030247450) (lf 127008023044291) (lf 127008023044291)) (lf 15906676941) (lf 3539327)) (node (node (lf 11745452171) (lf 6936615359831718608908) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 990906279042613296) (lf 52232104501263) (lf 52232104501263)) (lf 2023603) (lf 113261777895476)))) (node (node (node (node (lf 1188989886728962064) (lf 138550948364346) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 103915460010125) (lf 828739301008424972) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 990910678028714046) (lf 14027448525) (lf 14027448525)) (lf 8523800679)) (node (node (lf 1812127763) (lf 9298140915524447191126) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 990895281644470286) (lf 12550824083) (lf 12550824083)) (lf 52232909873183) (lf 3293463)) (node (node (lf 1279055281669750796) (lf 1022425977131155478) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 103916332548268) (lf 990879889018322966) (lf 103916332548268) (lf 103916332548268)) (lf 8855486620552901755048) (lf 3473755)) (node (node (lf 1026919682631049378) (lf 138003474677808) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564270277) (lf 792721501656055840) (lf 14564270277) (lf 14564270277)) (lf 16040911055) (lf 8043744273325080887326))) (node (node (node (lf 13624270987) (lf 1671244) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 990882087370522636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14698569875) (lf 2056379)) (node (node (lf 5838725143) (lf 124803965206540) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 972858889278275604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1712289) (lf 3211559)) (node (node (lf 34636696870927) (lf 138001460477978) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015844126878) (lf 990906277297782806) (lf 105015844126878) (lf 105015844126878)) (lf 2056429) (lf 3359083)) (node (node (lf 7046766631) (lf 120959030550590) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 990900780410650656) (lf 13893197963) (lf 13893197963)) (lf 132507191877809) (lf 1409068))) (node (node (node (lf 9961593097067841052682) (lf 125358956118106) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8781505959783715651750) (lf 990906276626694156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135804116066455) (lf 14093884496544365527102)) (node (node (lf 3825410069) (lf 1022399588314824718) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 990888684977258516) (lf 101716906541208) (lf 101716906541208)) (lf 9003074085041039229124) (lf 3359035)) (node (node (lf 1318945) (lf 1022424878290599968) (lf 1318945) (lf 1318945)) (node (lf 1026932878649893058) (lf 120957419438106) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7584194637) (lf 3391869)) (node (node (lf 15637881001) (lf 124809335406672) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 990893084231794726) (lf 130305886822541) (lf 130305886822541)) (lf 811091) (lf 138550143057966))) (node (node (node (lf 3288473613) (lf 2080894) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 120955808727054) (lf 132503030849681) (lf 132503030849681)) (lf 104576584825607806998102042) (lf 3211529)) (node (node (lf 6107160603) (lf 1022424877485293588) (lf 6107160603) (lf 6107160603)) (node (lf 1126004373065261226) (lf 720658405899059222) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 62129454243941) (lf 3457359)) (node (node (lf 1351717) (lf 138003474579492) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 120960238354458) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906480301) (lf 95668115193886)) (node (node (lf 1417261) (lf 6124985642184786214924) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 990896383974686776) (lf 114912858267791) (lf 114912858267791)) (lf 1859795) (lf 1474612))))) (node (node (node (node (node (lf 1161964990027153418) (lf 119858847760436) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 90673421238057828838834188) (lf 7969660049559096819724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 936862535504150670) (lf 990896384243122236) (lf 936862535504150670) (lf 936862535504150670)) (lf 8389566565)) (node (node (lf 9731956877) (lf 126457528238156) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328720) (lf 7305631307199385174030) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1126020867820241098) (lf 3195149)) (node (node (lf 2214813717) (lf 138003474448404) (lf 2214813717) (lf 2214813717)) (node (lf 68723570860085) (lf 891795194289274902) (lf 68723570860085) (lf 68723570860085)) (lf 62129454227497) (lf 3342673)) (node (node (lf 10773348927599370633253) (lf 1022424878693253158) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 5436416069) (lf 127550328913946) (lf 5436416069) (lf 5436416069)) (lf 8523735143) (lf 9297996769550045495326))) (node (node (node (lf 1646745) (lf 117660227125306) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 76972122390540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948553) (lf 8560262135479863541828) (lf 16174948553) (lf 16174948553)) (lf 974935)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 120955809284110) (lf 31339638464533) (lf 31339638464533)) (lf 69825364353055) (lf 3522845)) (node (node (lf 34636831121435) (lf 124804636852246) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228341807) (lf 792716004097916950) (lf 4228341807) (lf 4228341807)) (lf 893027) (lf 3514795)) (node (node (lf 96218610196643) (lf 138003474743352) (lf 96218610196643) (lf 96218610196643)) (node (lf 1663051) (lf 7231970441589584003104) (lf 1663051) (lf 1663051)) (lf 9372026984762097385646) (lf 98967589650476))) (node (node (node (lf 95117487743115) (lf 125358150811726) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155307) (lf 990888684440387596) (lf 105015240155307) (lf 105015240155307)) (lf 52232775721031) (lf 14020088513050675347516)) (node (node (lf 86871620378770) (lf 1022413881831981068) (lf 86871620378770) (lf 86871620378770)) (node (lf 9002857885867424645268) (lf 6493974571253223391252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892579) (lf 3457325)) (node (node (lf 52231030431767) (lf 15235514394) (lf 52231030431767) (lf 52231030431767)) (node (lf 13356277955) (lf 792721498568917018) (lf 13356277955) (lf 13356277955)) (lf 1958091) (lf 3482023)) (node (node (lf 7046832169) (lf 1022425980218163268) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 1044923081460269088) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16175145169) (lf 8855464070661142249516))) (node (node (node (lf 113811198828687) (lf 126459138850916) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 6936642382528994508814) (lf 1450033) (lf 1450033)) (lf 1108004270018969750) (lf 2089213)) (node (node (lf 10268893333) (lf 1130507969604599822) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 7969840197942238478356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 57731273252903) (lf 3522875)) (node (node (lf 1335331) (lf 138003474546720) (lf 1335331) (lf 1335331)) (node (lf 12027664488512367419458) (lf 120958627545114) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 8389501005) (lf 3539325)) (node (node (lf 3959808043) (lf 1044959922616074328) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 990906278371524646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056437) (lf 113261375242286)))) (node (node (node (node (lf 1335443) (lf 112162668904506) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 6124994649384040972300) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071970524325265550) (lf 882808887366418492) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7852564533)) (node (node (lf 10805715085) (lf 119860592590926) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 990882087504740366) (lf 3959857203) (lf 3959857203)) (lf 139103053766861) (lf 3260687)) (node (node (lf 4093861909) (lf 137998775828502) (lf 4093861909) (lf 4093861909)) (node (lf 4094074925) (lf 1044917583901573142) (lf 4094074925) (lf 4094074925)) (lf 132506789404901) (lf 3178841)) (node (node (lf 125906229436579) (lf 138003474595878) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 990882088712699936) (lf 7047094345) (lf 7047094345)) (lf 8523735087) (lf 1294366))) (node (node (node (lf 1006739467) (lf 125356808634426) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 6789122472035066576908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 712787) (lf 120959567380550) (lf 712787) (lf 712787)) (lf 1024123)) (node (node (lf 434197) (lf 138553095848026) (lf 434197) (lf 434197)) (node (lf 103915996995733) (lf 990874391325884436) (lf 103915996995733) (lf 103915996995733)) (lf 14832836769) (lf 3277089)) (node (node (lf 52229017165847) (lf 124805575901210) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228243487) (lf 7674692293861860409366) (lf 4228243487) (lf 4228243487)) (lf 909387) (lf 3359079)) (node (node (lf 126455112851618) (lf 1022435875286089788) (lf 126455112851618) (lf 126455112851618)) (node (lf 6107553867) (lf 846764697184600096) (lf 6107553867) (lf 6107553867)) (lf 62129722695761) (lf 102266124582956))) (node (node (node (lf 112159850864778) (lf 138552290541646) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015240155279) (lf 7674692288364302270476) (lf 105015240155279) (lf 105015240155279)) (lf 103367511432038939215151126) (lf 16980484285)) (node (node (lf 117658348609682) (lf 1022431474018287628) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228177943) (lf 7969714097152671875092) (lf 4228177943) (lf 4228177943)) (lf 57731139018789) (lf 3211569)) (node (node (lf 105014166282383) (lf 127558583386138) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161600707) (lf 936836688792256538) (lf 14161600707) (lf 14161600707)) (lf 2056395) (lf 3473779)) (node (node (lf 12416524455) (lf 124807723860036) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 990895283120865316) (lf 112713566560397) (lf 112713566560397)) (lf 8892402629997261095088) (lf 112161863598126))) (node (node (node (lf 927837191354318991) (lf 139653278580836) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 91882494582086001678942224) (lf 5903633721598635327502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14564384921) (lf 3195139)) (node (node (lf 10805780629) (lf 1022399588717477908) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 990896381558767636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 131407277777095) (lf 3227975)) (node (node (lf 11208532131) (lf 1022408385884373028) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 120958896013338) (lf 127008023060679) (lf 127008023060679)) (lf 16175177933) (lf 3441023)) (node (node (lf 11611234443) (lf 127558584336488) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784583) (lf 846773493277622320) (lf 52232238784583) (lf 52232238784583)) (lf 2056439) (lf 8855473078959908634670)))) (node (node (node (node (lf 204817) (lf 126456320278586) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 720652908340920332) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901283135817486237712) (lf 972880879913992252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16443547829)) (node (node (lf 14027071633) (lf 126457662455886) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 990888684574605326) (lf 12148170915) (lf 12148170915)) (lf 69825364451415) (lf 3211543)) (node (node (lf 4093911053) (lf 1130506870629826582) (lf 4093911053) (lf 4093911053)) (node (lf 139100906021045) (lf 6936696430122569564182) (lf 139100906021045) (lf 139100906021045)) (lf 132506789388457) (lf 3359067)) (node (node (lf 810742502202319010) (lf 1022420481317765168) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270279) (lf 6936768493214165762080) (lf 14564270279) (lf 14564270279)) (lf 16175194319) (lf 112160789856286))) (node (node (node (lf 11476770955) (lf 119860458373196) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 990879888347234316) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 120960775340120) (lf 14430134467) (lf 14430134467)) (lf 2072827)) (node (node (lf 12080816274) (lf 1022395190134030348) (lf 12080816274) (lf 12080816274)) (node (lf 101716973625493) (lf 828743699054936084) (lf 101716973625493) (lf 101716973625493)) (lf 1777873) (lf 3309861)) (node (node (lf 17044242358287) (lf 124807186710554) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866543) (lf 990896381692985366) (lf 140200551866543) (lf 140200551866543)) (lf 109412288176133264657432618) (lf 3260777)) (node (node (lf 2751782949) (lf 138001326522428) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 7674728328156437577760) (lf 13758980235) (lf 13758980235)) (lf 16175194345) (lf 119858310889516))) (node (node (node (lf 1171471) (lf 1753174) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 990896381021896716) (lf 131403384938639) (lf 131403384938639)) (lf 119311441649815) (lf 14093884496544902529118)) (node (node (lf 3825410071) (lf 124803965763596) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 990882087907393556) (lf 101716906541208) (lf 101716906541208)) (lf 134705812644037) (lf 3424565)) (node (node (lf 104464343359630) (lf 1022418281220735008) (lf 104464343359630) (lf 104464343359630)) (node (lf 6778626117) (lf 1044923081459761178) (lf 6778626117) (lf 6778626117)) (lf 1941613) (lf 3187075)) (node (node (lf 15637749925) (lf 124809335324742) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 6789194543922755797030) (lf 121510062301325) (lf 121510062301325)) (lf 974947) (lf 126455514972206))) (node (node (node (lf 3288473615) (lf 138554572243056) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 720654007852548110) (lf 97318524526737) (lf 97318524526737)) (lf 12765696389844703002650) (lf 3514795)) (node (node (lf 14563942553) (lf 1022408384810631188) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 990910675210141716) (lf 105015911276715) (lf 105015911276715)) (lf 9076870068535266394278) (lf 3440973)) (node (node (lf 12013854883) (lf 1022421580024102948) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 104459913379866) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909) (lf 94568603549726)) (node (node (lf 12550758563) (lf 990869992742436876) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 120958090985520) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056419) (lf 117659824472116)))) (node (node (node (node (lf 1253521) (lf 139650460008506) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 846753699786342412) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595533) (lf 120959030509630) (lf 132505178595533) (lf 132505178595533)) (lf 8523800663)) (node (node (lf 10134659219) (lf 8486529212276024311894) (lf 10134659219) (lf 10134659219)) (node (lf 837768498751226002) (lf 990896381156114446) (lf 837768498751226002) (lf 837768498751226002)) (lf 69825364451359) (lf 3326231)) (node (node (lf 1279055281669701644) (lf 1022431474689376278) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 138551150198964) (lf 720658410059857942) (lf 138551150198964) (lf 138551150198964)) (lf 1049465172316979368) (lf 3490139)) (node (node (lf 1026919682631073957) (lf 1044959919931719728) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15638012101) (lf 7674674284960909033504) (lf 15638012101) (lf 15638012101)) (lf 16040911023) (lf 8412679154799943008286))) (node (node (node (lf 909820592747806859) (lf 138552156323916) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 91277957943850287122169870) (lf 7010510422517748121612) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 5973254165) (lf 1711436586065756268)) (node (node (lf 10256777031044749778962) (lf 1022405085738827788) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 9002857885867424759972) (lf 120956211380244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 120960776274080) (lf 3227943)) (node (node (lf 52228882915343) (lf 124807723647002) (lf 52228882915343) (lf 52228882915343)) (node (lf 139650796044462) (lf 936831192174034966) (lf 139650796044462) (lf 139650796044462)) (lf 1941707) (lf 3457387)) (node (node (lf 3288670245) (lf 124809335259198) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 990906277968871456) (lf 14698504387) (lf 14698504387)) (lf 16175177961) (lf 138550008840236))) (node (node (node (lf 9961593105864873607183) (lf 131956025983066) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 8781442908838841073806) (lf 990910674673270796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1108004270019068102) (lf 115457101795695841518534718)) (node (node (lf 5972893717) (lf 124804099424270) (lf 5972893717) (lf 5972893717)) (node (lf 12416516248) (lf 7969822183543728963604) (lf 12416516248) (lf 12416516248)) (lf 9003074085041039229092) (lf 3391803)) (node (node (lf 1297054836638023696) (lf 1022425977802244128) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125357748953282) (lf 846773490995822618) (lf 125357748953282) (lf 125357748953282)) (lf 7584194605) (lf 3416479)) (node (node (lf 8560118009301034123428) (lf 124808529166416) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 8560118003799113007142) (lf 130306960629901) (lf 130306960629901)) (lf 811059) (lf 139649654702126))) (node (node (node (lf 5435957261) (lf 139654889193596) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 78071634018318) (lf 132503030833321) (lf 132503030833321)) (lf 121510733439179) (lf 3227913)) (node (node (lf 6107389979) (lf 1022425976996937748) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486450858) (lf 747680004065935382) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 57731273498697) (lf 3178833)) (node (node (lf 29140078338083) (lf 124805576376356) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575865442498) (lf 114355518177306) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9298240007367613317292) (lf 95668115193886)) (node (node (lf 24741897609229) (lf 6493920523659648335884) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 990910677626060856) (lf 131405666967695) (lf 131405666967695)) (lf 1859763) (lf 138550545711156))))) (node (node (node (node (node (lf 1204363) (lf 125356405981236) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 990873291277369356) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781587041621250719886) (lf 855787289602146364) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1024117)) (node (node (lf 10805715087) (lf 139651667968076) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026295952) (lf 7674566188674247294990) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 137453652033738) (lf 3162383)) (node (node (lf 2214813709) (lf 124804502634516) (lf 2214813709) (lf 2214813709)) (node (lf 4094124077) (lf 936831191234068502) (lf 4094124077) (lf 4094124077)) (lf 13282128667113555558440) (lf 3424597)) (node (node (lf 125905424130211) (lf 1022431475763118118) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973286981) (lf 6125057710773940551712) (lf 5973286981) (lf 5973286981)) (lf 7449927759) (lf 112160789856286))) (node (node (node (lf 1646761) (lf 8412697184591615311930) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 1044912086343434252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 120959433162820) (lf 16174948497) (lf 16174948497)) (lf 17114783975)) (node (node (lf 945853788350218387) (lf 8486529214475047567450) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025196665124454420) (lf 5903633724897170210836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12913288357382309134366) (lf 3178785)) (node (node (lf 52229017165851) (lf 1044959918186889238) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341791) (lf 990893083158052886) (lf 4228341791) (lf 4228341791)) (lf 893003) (lf 3424613)) (node (node (lf 127005338427555) (lf 1044959920468590648) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 7674692299359418548256) (lf 5302231115) (lf 5302231115)) (lf 1974385) (lf 7896017206044386557996))) (node (node (node (lf 112711552835723) (lf 126457662455886) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 792710506539778060) (lf 97318524510351) (lf 97318524510351)) (lf 52232775720983) (lf 16980549853)) (node (node (lf 963857191877664914) (lf 1022420478901846028) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228325415) (lf 6789122476433113088020) (lf 4228325415) (lf 4228325415)) (lf 1859779) (lf 3408175)) (node (node (lf 52231030431759) (lf 16846127130) (lf 52231030431759) (lf 52231030431759)) (node (lf 13624713411) (lf 828750296124751898) (lf 13624713411) (lf 13624713411)) (lf 1958059) (lf 3359091)) (node (node (lf 7046897705) (lf 1022431477776384068) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386380) (lf 990883188492779556) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175145137) (lf 126455380754476))) (node (node (node (lf 783713206245908618) (lf 131956697071716) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 62125695688749) (lf 990873291411587086) (lf 62125695688749) (lf 62125695688749)) (lf 1108003719927611542) (lf 2089201)) (node (node (lf 10805780631) (lf 1022431474152505358) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 990895282047123476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 108203214782563847118798918) (lf 3350935)) (node (node (lf 2617548835) (lf 124805307940896) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347394) (lf 855787287454646298) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 8389500973) (lf 3359103)) (node (node (lf 11745468587) (lf 14764761182) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 990893084902883376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007267) (lf 9371873826633658515502)))) (node (node (node (node (lf 1597587) (lf 113262180548666) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 6936651388628737638412) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 8560172059089269456956) (lf 62127843434573) (lf 62127843434573)) (lf 958517)) (node (node (lf 11879456909) (lf 9298140911126400680014) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 990883187016384526) (lf 3557187619) (lf 3557187619)) (lf 16980353229) (lf 3293455)) (node (node (lf 4093861901) (lf 1022405086409916438) (lf 4093861901) (lf 4093861901)) (node (lf 8389107765) (lf 6051252714582900473878) (lf 8389107765) (lf 8389107765)) (lf 128108608659625) (lf 3227993)) (node (node (lf 99517413531813) (lf 124805710594086) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 6494001599448057430048) (lf 7047159881) (lf 7047159881)) (lf 7449731119) (lf 138549069316126))) (node (node (node (lf 1812045835) (lf 139650460008506) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 6936696424625011425292) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 8560262142076933308496) (lf 745555) (lf 745555)) (lf 1040507)) (node (node (lf 99516071190675) (lf 139652607492186) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 720657306387431444) (lf 99517816152213) (lf 99517816152213)) (lf 1810641) (lf 3178789)) (node (node (lf 34636831121423) (lf 124805710135322) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341871) (lf 7969840199041750106134) (lf 8523341871) (lf 8523341871)) (lf 909355) (lf 3408231)) (node (node (lf 126455515512999) (lf 124809335242812) (lf 126455515512999) (lf 126455515512999)) (node (lf 13893214411) (lf 8560136014899087638560) (lf 13893214411) (lf 13893214411)) (lf 62129454063665) (lf 112161729380396))) (node (node (node (lf 918828891648401546) (lf 139651802185806) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131404458762415) (lf 7969840193544191967244) (lf 131404458762415) (lf 131404458762415)) (lf 119311441748167) (lf 16980353213)) (node (node (lf 1253401) (lf 1022435872064864268) (lf 1253401) (lf 1253401)) (node (lf 11437512784544570687510) (lf 990879888884105236) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 107598678076773038304280644) (lf 3244337)) (node (node (lf 105014031999119) (lf 1022407286104293408) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 972865486348091418) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2056363) (lf 3539315)) (node (node (lf 15637749927) (lf 1044959921273897028) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 990896382632509476) (lf 121509793849485) (lf 121509793849485)) (lf 974965) (lf 113261375242286))) (node (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 6936651389728249266190) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 52232909905947) (lf 3326211)) (node (node (lf 12416393365) (lf 124804502077460) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 990899680093700116) (lf 105016045559987) (lf 105016045559987)) (lf 135805324288199) (lf 3260743)) (node (node (lf 11476967587) (lf 1022413883442593828) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 103360401735706) (lf 118211393151171) (lf 118211393151171)) (lf 16175177901) (lf 3473791)) (node (node (lf 11745452195) (lf 127558583386206) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 990896383437815856) (lf 44535523106831) (lf 44535523106831)) (lf 2023651) (lf 139649654702126)))) (node (node (node (node (lf 335889) (lf 131953878499386) (lf 335889) (lf 335889)) (node (lf 130304812916909) (lf 747674506507796492) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396716465226540187664) (lf 120958896291900) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 138554908639412)) (node (node (lf 1204243) (lf 139651802185806) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 990893082621181966) (lf 12148170899) (lf 12148170899)) (lf 52232909938719) (lf 3227927)) (node (node (lf 4093812749) (lf 1130507970141470742) (lf 4093812749) (lf 4093812749)) (node (lf 139100906021037) (lf 7010483406417541988374) (lf 139100906021037) (lf 139100906021037)) (lf 1080992019110461640) (lf 3391835)) (node (node (lf 1026915284316102818) (lf 1022431476434206768) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638012103) (lf 7674638256163890004000) (lf 15638012103) (lf 15638012103)) (lf 16175194287) (lf 8855364983772758523934))) (node (node (node (lf 13624254603) (lf 126457528238156) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 720652912501719052) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1044956074325377112) (lf 14430134419) (lf 14430134419)) (lf 2089211)) (node (node (lf 12080840853) (lf 1022398488668962828) (lf 12080840853) (lf 12080840853)) (node (lf 134702591025301) (lf 846758097832853524) (lf 134702591025301) (lf 134702591025301)) (lf 14564335777) (lf 3326245)) (node (node (lf 34636696870935) (lf 138001326243866) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 855766398881218582) (lf 140200551866527) (lf 140200551866527)) (lf 1958125) (lf 3309929)) (node (node (lf 3288670247) (lf 1044959920737026108) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 990899680899006496) (lf 13893198019) (lf 13893198019)) (lf 16175194321) (lf 125355869110316))) (node (node (node (lf 43433863553039) (lf 138552827412566) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458745999) (lf 990899679556829196) (lf 131404458745999) (lf 131404458745999)) (lf 135804250415255) (lf 14093884496544902529086)) (node (node (lf 5972893719) (lf 1044959917515800588) (lf 5972893719) (lf 5972893719)) (node (lf 12416614568) (lf 990883187419037716) (lf 12416614568) (lf 12416614568)) (lf 128108474179749) (lf 3424567)) (node (node (lf 855771900802154638) (lf 1022420480244023328) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907840311491) (lf 120957285203994) (lf 125907840311491) (lf 125907840311491)) (lf 7584194661) (lf 3219847)) (node (node (lf 12416589993) (lf 124807858077766) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 990888686185218086) (lf 130306155323533) (lf 130306155323533)) (lf 974931) (lf 131953073193006))) (node (node (node (lf 5435957263) (lf 139654083887216) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849709) (lf 846754799297970190) (lf 132503030849709) (lf 132503030849709)) (lf 12765696389844702937114) (lf 3383707)) (node (node (lf 14564139161) (lf 1022413882368851988) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 120956211937300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076870067985174806694) (lf 3457357)) (node (node (lf 12013887651) (lf 1022425978070679588) (lf 12013887651) (lf 12013887651)) (node (lf 963883583378350274) (lf 120959432949786) (lf 963883583378350274) (lf 963883583378350274)) (lf 16980484301) (lf 7895981169550786134046)) (node (node (lf 12550758539) (lf 666609712409772044) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 1044956071641022512) (lf 114912858300615) (lf 114912858300615)) (lf 2056403) (lf 119858847760436)))) (node (node (node (node (lf 1384593) (lf 8043699252721969889338) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 936825693675929612) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948559) (lf 990900782826569796) (lf 16174948559) (lf 16174948559)) (lf 1040503)) (node (node (lf 12013707411) (lf 125358687682646) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 855762000834707470) (lf 1482805) (lf 1482805)) (lf 69825364418639) (lf 3195163)) (node (node (lf 1302559) (lf 1022435872735952918) (lf 1302559) (lf 1302559)) (node (lf 138551150198956) (lf 8560009908611962896406) (lf 138551150198956) (lf 138551150198956)) (lf 1080992019110232232) (lf 3539291)) (node (node (lf 1368103) (lf 1022420481854636088) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 7969822190140798730272) (lf 14564335817) (lf 14564335817)) (lf 17114718415) (lf 8412697169198452523038))) (node (node (node (lf 1155085) (lf 139651667968076) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 990883186882166796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1531287650886631492) (lf 14020088513050675347516)) (node (node (lf 118207768879251) (lf 1022407284762116108) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 81370168901652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 827491) (lf 3309863)) (node (node (lf 52231030431771) (lf 124807857881114) (lf 52231030431771) (lf 52231030431771)) (node (lf 139650796044446) (lf 120956346155030) (lf 139650796044446) (lf 139650796044446)) (lf 1941675) (lf 3506539)) (node (node (lf 3825541157) (lf 138003474792510) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 936836689732173856) (lf 14698504331) (lf 14698504331)) (lf 16175177937) (lf 139649520484396))) (node (node (node (lf 113810124972175) (lf 1785946) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651726) (lf 120955675066380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 972895731106496662) (lf 17114783935)) (node (node (lf 3825475609) (lf 137998238957582) (lf 3825475609) (lf 3825475609)) (node (lf 101716906541208) (lf 990893083023835156) (lf 101716906541208) (lf 101716906541208)) (lf 8707908163813707907236) (lf 3440955)) (node (node (lf 10805829785) (lf 1022431475360464928) (lf 10805829785) (lf 10805829785)) (node (lf 125358017388738) (lf 936845484885409818) (lf 125358017388738) (lf 125358017388738)) (lf 8389501029) (lf 3441021)) (node (node (lf 1400875) (lf 1044959922079203408) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 990895283255083046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987) (lf 7896125293534955274286))) (node (node (node (lf 3288604689) (lf 7896134317226884448332) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 6493974567954688507918) (lf 132503030833297) (lf 132503030833297)) (lf 1126020867820241098) (lf 3260681)) (node (node (lf 50031738740763) (lf 1022431474555158548) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 792716001010728982) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 57731273498665) (lf 3244369)) (node (node (lf 55528894341157) (lf 1044959919126413348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 120960775290906) (lf 1646665) (lf 1646665)) (lf 8523751535) (lf 102265185058846)) (node (node (lf 26941055082509) (lf 6789068428839538032652) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 120958627856440) (lf 113813078204559) (lf 113813078204559)) (lf 1728691) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p20520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e2268c4bf09a105fe2b4817e9a1f131c6874cf9898a33e2577c41d15dd338e0f38ce2991b07246464c8b811e322a64fc5a3193d32b62c58cac85b318e416c4c898c723222643c63b190d31f60e48c7c98db073c63646638c6e198a241c6390905120631c848085ff18ec17f44878c72121a242c639090905e62648178869f131c1a744f7898a13da26ec4c309b9138626184e089eb131427a44f3898a13ca17bc63b05ed0be631d82f885f718ec17d42fd8c760bf226fc4c309bd138e26184e28ca318d432848298c5a20a2668c63919a1347603380391a3700ec2a9434d86f6131c1a686009a33152c0fb81f50c02345e21a843700250fde1fb8d1586960de2689c03b00d120a63188633105134461dd80610079343e1ca839b069d3436082811114452bbe2ca8a57875e10224f8ca7513e2042c53146db95de2ddc0858a568c4718b436d44e98982162431181a109d1342e302855f0c7f18b431f46c58e8a1b12684c3ad187d341e0858928988f2d14562810b14552d0e2ca841f081519063168640958707946234a29968628a40858ac29a0b081c2a94c918862125423a476799221d9a37dc7450df5340e24a8654943b1bd4517810b16911bd6082811114391b6e37a86da889f113c3004d018c66079419282e499ff1b243704cfd836a264267dc247049a0bfa67cc59109e91ca63a2872899ef16142734cf58c6e18ec126833c99e7057438087410d5919f63a8867d003533ae20b8ce999d2006a3aec01b19d60602393c7270ea61d7a386c70d0d271d5434947498eba1d242f04cf1813202f2633c63718cd226e07580c4884f109c01446d78ea61b5a447c60d0e971d4c3a585e08e1f1d4438746878eaa1a1a445c88f1116226a447c495093e223a342c7570d0933be04a802899db006c0c18ceb8d6219ea674c67d0ea21bfa359c7510d65339e045802899cb03dc014471d8c3a125421884750e3a1c94371877105d214bc32e488b8932222a671c27719c3165c12f4cdf987e181c293863c99bb06f40c04cdb85360a6465946e58dca1ba438f42d18c4a0b4266cc6e90dc91cce3a28732992b18cc1948c9499af14f429b8403096a117a3b3c7670db6195e31786570bb20b9266acc570eb10d8e260836299a7186c2c2865499a315242fd848485a302ec1684c9780820d541e4475b875e0f7a39ec299053632d233fc67f00351b663a886d88e2f13c428e46778cee195229ac73d0a6919c6338875a8cef18c43b3876b0cee19c43ac8717192e149c3214ccf83e2154a666c63b03e20cd42d086630be60bfa660c06508111c2e660870a8e2b1da438a4ccb8c7607dc17e465b8b16196a664c59518ed196630f8658998f18b43b3876b0cee19c43ac871708ee11d429385d30c790a1631d83370cc50a0e142801f0505119631d82d888bf11942f8845e998b1634317861f065e195a661c5950aa533063a9876c997f0eec1db8012997b18bc30d85850cad32ee262859b06ea18ac27b4ca7875e329a0d5c4c5099206aa39dc6770e7614d2322c6450a6a1d643b4873a8ceb19d438e4cb9893218bc2e7863d0eb219dc38a87670bad173e24c83ad0b1618bc2e785d30caa31542394cb78eba1c5a65ac3bf077a004a659c3b50762004a658c65518ab315438b424984920a1a398c7310ed932be26384c9002532b630e849f0ca932ae3b086f78e8a1bda654c55d081e0e9c02083c6994f15ec63b4ca58afe328e3178656994305d40d84c9f80ca07c4199825e993b130c2ba8c76993732443b347318ea61cc2275c1e104ce08ea1b1c36309d5326629a871b0e8a1cf264bc63108e6174c3204c9585220b9232ac62f0ca9324e38a8c918ed21d62364c7450d91323e0d4859d035932360d4859d18c119fe3a0867e858b0d141bc42bb857617ac1624c8b842a012a644c43309010286050809f0c01321e14982f6990b165c029804b0ada00dc0f98552990717cc2ff845c99030e0c1c58bb898ff03bc0144c6d89e20e5c6364c7d82da065a63dc1cb0392089263cc39107260f7a63bc63b03d6154a63ac59b18e70ebc2a94b87836e06f45c34c718676168419f4c6f83ce15ec1d985528d9b1b341354c6d835a00441bd4c6b81e6058a634c3970051319e31d833e98cb086c0254c6385620b52366c6cd0d631d5c3584c61839205b40d64c5f8492316a62ec1cd0051316e0e581ae8deb19dc3ac86448dbf18b436d86e30cee19d43ac871d08ea11dc2e985270c8919ce0f582fc82ff05fc18686728a5318bc30f83310cb9149629286450eb219dc36d874705ca14c42f045258a4a14a42f082e50e961d4c36f46c3813a02d223fc63908fd19ce1aa860b008212fc26887270ce61b0c37a8205840a14cc1e4473f8df214d433a873e98b3168c2064c43886618e46218487077a0de262bc7690db53156338876a987730ec2434c5386de004a102c56904093146317832b0b1a079432d8c4905d1313e0a9824d02a1136e26184da8baf18bc2c583ad0caa175c2394c4d8c7210cc23fc3b908fd312e31c8c4298931dac36ec75d0db908160208204988f0a3417245238c5e1c5438b86770ce21d643b5863d0a461952622c6870eaa1bf2621c3b905b310cc24342d785b2008c16b4c41853206b261fc631085e11ca61ec7690ecd30ee21c843b0025146600e80230511145e28b80270a31) (ReplayFast.packedGroup 6 0x1c5e1cb871682eb05d414e4dcd81d6373238bc1cf0e2d38861a2835c9c3f0ee4204445988b2116c3004e1d8d56057270dc1cd0359386604e80e50191385e047804a9c2b0a640fa82f69c2713dc69884f29c23138c0ea84da8b8715ec11545bb8b8616ec2a94e0b8e7a382a707ce0905f938361d984890905382e70482fe8e7b17fc39e4e098aa207d40fb87448a4710bc24c85229c0f187c6514e058cea1dc46564e039a6e1952700c63d19261da26ffc59f050914060e085008e4b1c943ac473d8e7a121a6fec43308b937ee1ba862b08b9340e30e8d029bf315d41144c75898a31d23b9ccd90ee6328a39dc3b305b11cae0e882808df3328c29782e48d831cec36046838a6a1a0a267c4cf078a1be43954df781d237d60ed82dc8eb7106c3ad4df38ab2181c31e4df18be60af26f7c5f305f918fe61e8ca2860b1824182863e9acb15d46b24ded801a001c05f8db09bd702846f040a5814a028c3004de980660214025804d0dc2019c6f3c3af0b4637626f2c00d029235221f4c5370a8a0f8a1f0c3e90a7a0f821eec3dd079e154a6f1c29903ea0bf26f0c0ed0161377e27281a285b703a40e682da98e70d741ac857318e5377603e866e9bb714fc2a883e48d3b1854271440b8de61a72202c40508151ae62cc86628d5f19ec369826c8a03059c28081a30d721abc33785030305363e0118d8e94af167c52b4dd98af635f2450c4fb114133b6079872c8a03140427d8cec9baf009c1434dd58a7a15441124dd38af2184c32843d787960f5c2a94dd182e206626e7c1c90351373622a80c89b97135c1ae4dc98d6a1a6a370c033010a01a232bc633189214d4370876f0cad31262ea85dd194631241724dc7806a02440264dc58772121a6e1cd171b6211740618c529b830cf4032833e9b7f10cc2304dbd80ea01cc5cb4dbb8062016a53fc08100ee29fa6dcc59508111c861c589de8e071c843814db781de0b0a6dac91d088e27726d9c025004e0b726d6c01f1b591b9e07482dc894f129c373869c9b63345c23047398c3632f439887389b5f17cc2ff84609b5b007416e4dab83ca08f26d4c02505b91d3e1c8874e9b4f059c0c04da58426065a6d1c303061a1eaa3e1c55f0ace1f0a674c2fd19d20be2384c11d0d4a1c226d0c0f1016d367e0f582fa851f17ac17e417d851e05f41534d9d85360bf26cdc08d00a5366607380ca9b2f021c0364d95810a014a6c9c1c10cfd36461888d218c0e3482268c56109a1363e00e82869b1b0eac1e44d8b815a110232cc7710cb108fe0cf823e9b1315943214d87803a02c26c2c59b0c560dd42794659866219623a0c3050e81360e30386409b03079c1144d7f83ce097a6bec1e70aa51f162af85670f8935ee21784749af3168419a866289a30d542684d77997e154a6bacd1905f935ce31586008a5b106c1d7859b0a5935c62b98d6f8c2a136a6b6c033002535ae2b3863c8fdb16343f6471d81fa1c72695c6091a5535a607280c49acf0a4c17e4d65832613726b1c62b09e9358614982f88ea3163c3a84d5f83ee0bea6aec30f0c121902340c6810eb1356e2a882289ab30a4417346df8dbe0b9a6abc0eb019535562b981969aa713e426e4d5181e60b726a7c0f905cd353614982be9a9718a4331421d843a154a6a4c0e70189351e0c9857509c5149e293863c9a8b168c2a94d4383d60bda6a0c2930c0133a60f88340882b33a420a46058abe181431e4d3f83d6321a69ec03500952b0e0c482248e8f10bc291470b87662b0a296c3750805148e30384738e8e148c239876b0a591136385844c9a771ba437f4d39987a11cc296c52d0ca934de64d863e9a6b166431384f709e6073c2904d338abe32e2698c1cf035134be15580b29a5b32dc2394d2b861e18fa694c7490ed5349e0f8826299ef15c467b4645874e1912692c1f105ed1d4e2b087529a47324c31f4d218ace18fa3a3ccb70ce21d1a67dc6930cdd33de30884da99bf106c1d784029923159431e4c3f83ca30fa631cc930c7930fe185863f19aa0ba261dc08b00d92b0e24484848c8b18b40f2830b0c89146e0ec851a8ed30eb423947578cf61b4c1384755886612123a9c355099d1d460f08534880b1514202474f868a0dea3a6c3ab187d19ce31d86728a4b18b4292471d8c661c723a3c62d19bd1d1631c8c3a8baf12642eb47438c7633ea37ac1130de91d063198ac28e73130467b47358c5e3242275c58309d5196631786588e5b074c63142e98c660ba2267c4bf099d139e26084e68d031da434047258ed21cb2380c7410e691b463a086d08d1b1d0434646ef8e821c02376c7410ddd1af63a886bc8d2f1d4434b46e98ea21bb2352c6e90d491be639286f88d471c9435145358e8a14d2391c7450e851b563a986d48e0f1d4c38346e78dce1c8a39bc6e70e711c4e37387128e0b1b9c38246f38dce1bca390c7210e6d1b4e39086d28d7f1c8435f46b58e421ad2336c7570cd91a7e3ab869e8d731d5435c45e18e9e1782341c74d0bc11a063a385e080371a0c00d467b8d02006a33cc67b003519be33c801a800b19bc002466d8cda001268fc3550ac2182c1e4803f045605ec268465b8c5e196a172c63305c90bb631982ec85cf18cc17342eb8c660baa31ec62d0c79190e31686428cbb18bc32e44778c6211da23dc63108f511ce318847288eb18c423a44798c62)) (q (ReplayFast.packedGroup 6 0x39c6774d418c76350275ac3a7078934ae695828b0d013ace26384c50bf617bc22e8eb187260de2130c0ed02c50966130854704b13abe2c1823c9c4715c47114ead8a7e1942755ceab07bd062e0c58178887310e4242403d83da00f2755c57b00960f82754c67f0e231c442344ea786b23a3c1a384029d4b15ac26e4ea380e22902750c57309b933ee67d80bc9d3f08342a94e8b87da3a2a74ec023003e058a74dc3d700993a661c2867e96bb041c5ae4e77806239da56cce9915b139560488e5489df13bc1bc422d88863912111c2230a7e08b274ccb95020a2d7207bc0f705b93a5e1ce835c9d2b0e5c1bd4e9387b20132748c08d00953a3e1a2839106b13a363148e6e9d170e041b2405b805a01c402d4e89806602140264e87813a053c0634e858dc20ccc63d4c6983aa31a20b8c17105393a0e05080b09d030e041f684129cff076c28e4e7d825a391273dc59b09e939e601a80370aa5372e1ce8dca9cef0fbc02d4e75829237a2739c34309ca0d9a738c08500950ff6046802887f30fe41fe85529cdf167c3314dd38632374a1a4c34906bd395e1ff84010aa5393e22480bc879702441e58037009d392e0ff80429c87008c01284f10a3d364e06b838f1b2538a6005806a99fb002403349f783b6074c26e49df80fe3872123c039048e01aa4e7c2b705bd26de01880588deb1bd44fb8109140126b67218115021222ea115c2250456023c02649a9936e04244a6499f80e6239a4cac5af12bd25fe151890e92e723c406e8960910b13ec44248a3935a273c1c289de905b38a467e897e8543171c28b419981c20364480406380c60664725899f054220b2450c0850066019a416c5791c9e131c26185e70ca20d740fd88a311420424257882c9143253449e8931071222842d784af128120b64db8995135626b42d788a08543395c2fe854b1c9e0bf426384c30af2179c328899f06ba392c0cc806304260a844db893512e626a4266882d01fa122c4544e579c96066403185790bce393c328854b04520a84721c935020e231a4cfc37f004a0084725819900c615e42f38e4f0ca2152c0fd88f91146037c4cf82291c8604244a68931038e01fc73283d51cae2502721c0df06fe00844db8995038e01fc721804d07aa26ac72bc5af0ead390e0128da9800e02c24cfce4f033223e40128e4b00c615e42f386510bfa0a8449a8107118e084c15e80b68543228c2fe84c3098e179c08a81091176253410988ed057a24b449e82a1099a201a451c99f021224ca450c8a10386265408489309143037c45081091c862652450c0df1c8624c20ccc1990af2179c72784ab0ca1066626384c303320d7c2bc85e71c9e123c328489f8986131c47648098986131445188a1113d0a8e072809d0161066603185790bce393c3288e570cd217f426184c90bce066415e818f1b4a12cc73141998986132440484b312aa255c15182a111e2253c6d481989cc30ce4331480989661314261851712d6130c26288089caf018c2bc85e71c9e19442a581fb045212cc4aa896112b6254c0718e57070e070c2d38e6112be020c3ab4e618986398272bc4c31cae39861ea883b06aa21a272bc4c50986145c4a9896b12be16bc4394da98046063c05b406380c6131426181db1b52147272ac3d5009936de16b8db705b938a60e081bb12d926b61c68389138d1d760b3875c91f323e4089810911dd23e647c81051269018e2bc85e71c9e1944259866900c523ce26184c706bd118e03c80811199018e2bc85e71c9e19442a580631c52089411581d708c603bc16e48ed87b20d7a231c5fd0986131c2f382c31caa0b7c07b80e908c60f641ad44638bde17ec23184c31c7226b447e890911da23ec48088f30892133444f49ad822626a421e89ac9c5315e42f38e4f0ca212bc71482b51c9e395c1098e609cd702241268286933b044c4ce4e578af2393c71482b500c6179c32884c3098e123c255835f1c7238a415a8e5703a6131426481ad1cd6224e2a085490806224c4834e6b887a397271cce3911e1018e2bc85e71c9e19442a584af00c639ac1128e6d856a38a2735c5791c9e179c32884af00c639a60778e6783ae0b72732ce47016131ee019806a80c7131426380631b660de247bcc7b0359018e2bc85e71c9e19442a0854911ee075c247840901120a1c031804d1cc33984731c957117a043c4944e618dea23e44cec115116d23de2bc85e71c9e19442a588f7045126064c0899d036e26424c0c1c50376260247bc5410a9210240428033091e0132449c4c5121223fc47b88f50b5e23f41f684e51125397e08289489cbb256c082893c9cb7257c08289409cb3007c00e82de9caf240408289429cab009401382de9ca7039c0a581629ca303b405b480b89f621ba404c809100e13ec4054e4f8c9e19a47174e4d8d0e0162725c4c3098a19a428b4e49873238da714c4c3099238a2723c0070099391606980bc9c8701fc3ab4e418bde17ec230405f80be102271fc4c5099206b271ec53308f138ee26184c903aa066271cc95b087a258271bc4c3098e0d7271ac3d107320d6a719c2cb121d38c6242885e9c5f1314261851710de21a443984fb13d938b607780b69c57258c46881071289387633e8e1c9c53074c0cc4e2784ee0cf24f1c9d713c611244924e258e3e33641734e238c2219426b2c6151ac9) (ReplayFast.packedGroup 6 0x97a3aacd4b0a8a1d527aac3ad1ea93ea62a382289f4f15ac26d4fa58ade089a7d1c357069d3e862c584a50ca93e7e2b782289de704cc6694527996e19c42938ef29f3b1d8c6ae4f9b86161902784c7151af51f163e2863c86933c241a484869f3318a43004f759eea0b6279bc2ff1a3f17cc3314cb18dee1ca425f85611e6e347a3a6ccb10e993bc60f3856f04ee3bc27cbc4991a113e5624686509f27165420e85cc8a5718bc2954747892a1d1a7c8c06515dd3e3e2c68ca28c7f163431f87589f1b19c43204f8b8c72165c63745e198aa1da2295c52b0bc21d2c66c876d0df114ae298852a9e9f31546bd4ccf8b2e333a66ac49d0e8d010e0168071008510d62cb8cd483df11842fb85fb086e10d40f74dd78042375a631cc631e9d3db67b682fe9f130cdc56d4edd883a3b727c3c50d0b993e16314828483df07bc2a94f838ada10747964f81875e0f8a50ac11714293ad62cc84f29afb15e40318d7c8e7f1cfc75a4f7f8c5239820c6c18d0d3939862d08e60945f28bc5d383c317493df62cb83409ef7345c22c80a69ef339e40284ecf8eb21c5478d842f0ebe1c1c3b086f71d9e36327bbcc930c093dd676a8f738a921802292c2910c0e14927b8c38f1d513dbe20d84bc9edb07ac1904f2b8bfe3712175cf2b05d53b5614a8ed48e3310b438c4525885a14927b5cbad1ed312cc60b4f6785fe0bec14983209ecb0e3433e4f63821628d27b0c3551d693d7e2d184089e1f106c7874f5d83e20ccc17d4f5b85263b7a7acc3a70a693d5e09a8aa48c8b15942c786449eab163c29a45258c4a14927a9c0fd1e3d3d462a882269e9f126c68444eb834213aa7a6c6291bf93d2e2ba84de847f166431386b909ea0c8c11f471989821c627a4c01d1c8d3d1e05080b49e8b0ee424141ef83e607bc0094f43881e3ad27a0c3b9198116a61aa860b097e0eac2ad87290dee14d43a985a907891b9637282e888f311e429982e89e77160479d4f3f81fa3c6a79ec0250046148279dc40f0b6108ae0828b648327064c799800b04553ce615181529d9f042c22047198c421d2a2eec2951d9d1756217858303ca18cc2ad8f1b193217542ee87189e6f077c29a4f358b3e3c3238cc6330e321c7c3a58cd90a620bb2798c39b06b13c7e21783ad08f132661d58c989d9f07a47674f0d875e3c7a765c1e71e1a15ec0f384c3192a064c7654f0d898615d464a8f0d1e651a7634e8f3109b93cce64a8d651e630e741ac4f2f88363cb61d783e49e57177429a4cf98c5633e2794c0410ad2080a793c023003a0a0264ccc991e352c4e5cd8b4502722c4a792c5690a693c8e0eb82809e4307ac149831305f934fe1898d3e88f70eb423d4f1f8836102278ece090e7a0bf256dc2ff0a8e154433185f1090d0f6e56d8b61021629121e6c3cd07b6154a78dc42f1e253c660568ae69e2f2d945d0810714913c566c78ef69e270eac23c4f119cf20132787c3af19813c361a385529e17023c0294f09868e0d7a783c5770eb53ab675682fc831b06340094a4194822e52777cee51dde0d6276cc3331db12d765a2810f145529065ae8a409e0b0e2c781c01b0e0a104a780c4dd09c20e441a2857306b13bfe010802502c53bf65cc8adb020a2d8277dcadf16ca042c524437386e6004a77cc545090d3bde04981629deb009c0d64ef3885e11e2778c2291d1235fa457ce8f09b60e5c70848a58a1e074426e4897915e225c24988a49c23384428f84da9ddf3b94013839d032a1372776ccb307c93b160078ec49dd7008c0e680b105813ba604482889dcf01940aa4ee589c638440ca4ee384ee327a770c56d0b2a0ebc57784031ce238841f14cc18b46330276fc1f106660bfa76ec3af0ada2bbc73883e49a5b340c21884951a5a1daa76dc67508ed3afe2478ebe9be3178c6f84ac383d22b0a76cc1f1190d3b5e1d984829dab17fc14b8cb5090d3b4e240848308760efc0094ed19b6e0af2767c18902f13b360f582249a6f076c2904cd583ce15bc2a94cc98ade0ee466446c184ce078436082028e8334dc6514427884a109a182c30519aa1d02274c4fb09d13af614683031a9d35d631d8d749a3318ec68c47738c3e1dca75dc38b1d7935a61c78eba989302746b4452b8a563122763c2911d99381e2bf8e069cef01dc73b4e4b80f6392a739c3891ce5393e06b8e4e88730ef421c49cf81de273a6efc1bb1bbd03ae0758ec69d0b02147424e8781ca3a1a726c6291af1369e0da8da69b4b07446d24dbd80ee36f253fc08314fd1f162ac87c499e30344678426f80ea09bc72686ca9ce300cc7384e218722388263dc08518f5351e1cd8e368d73189c35c4c958c2a351a1fbc39307ed32360b68c8c858b0e44162477386521dcc64a4ecd83c60ca41724eb9852e3ae2765cdd9079a089a6c0c2771b013b2662a865c99cb075c6724ec788ae032215bc0ef016e0adc7414ec586b23a841ae4ec38716020c3374ec18122014a75fc5770ca135be06b867c9a3706546b781968307059c0c14247811201ac1238d1a9d7b0fc42094ebb838e038c33e4b2f8ade1732594cc4508250f461e88b29070e2cbc1c284b5165934d669a8516965709442a943d187a22cac1c08b2d070612d459746d18da21ab21e8c3d1165a0e2c59784ab16613ae614a801287a33a3c1e88b309b9f05b46e74eb78b2a0ebc2b6855299df))) (q (q (ReplayFast.packedGroup 6 0x1d1e6be833c8ac73e242f985ff0ac519462bc86508e7f0b642a28d4a8e5f302c573843d18251626162845e8477162411d428f8af20c5c0f5828f0ca119760918a9e8a5f14bc32e447b886211ea394c3af1ebd0dee1c9837a86c718841b147278c723dcc243471382d218e421986291ee914ae216861d0a5510361dd806108191c1e24d84768df31314261851c89eb13d43ac430986123b1a35bc3291c0d196630f86f884770c9468081a119fe08ea322c1d5032d188e14c81f505fd161e0b482c3057e074c6a843638b0e0d8a309c64d1aa616ca239c431092a187423942a78c1e02b415346039b3a02d22f2c6750cb10ade0b482bd056e0b0a0e4c1c91dd516a61d78fda8ac73be4331455f872e0de22abc58909cd11e625f84788a6715bc6c041f982de07e2281c5030ea514262a883de8a0b124c12045038e4e3f7227acc3d198913a6679841889a31c5469c44798ac61d4221fc36f08050f261dc8db8833f334c4374169887e21ec1e48479033e05a430a8ee11095067e7fd885f1ffa34cc0cf4479879211e47fe819f0abe05a42f384d1109613d41918d3f10320cac3ec8f8b09d113d6268884b1ffa067c2af84f310aa1cec274ccb910bd13467fe819f0abe05a430185e90bce17942ca8de7194e1f6440c832b187e03f4709447f97d62a6c11a8bde87933ff40cf872f1076067c0b48ffd08fe13a439484d102f60d5437b855f0c5a12fc42587bb0b160e9c2b78f59079213d40ef803f1fbe1f62274c7291ffa1d4c27c819f0d92157c31681690bce165420f87bb0ade2cbc13282770fb213d41d284e889eb163425f84f5196113a62c68c770812206402a832b1b5511fe0cf87291ffa13443a981c106aa1bdc2af862d02d2169c25f85e909d211fc28186f70a6a0f141e48585071a01f42848703082d140e1d283ab090e217a27ac3130e262062274c6f7074e3fe4792447f8a663fe223cc76b0ce23ff4302819e88830d5439f443f8cce05a2142cd231a1108fe18583290c4505a60b486530c2619aa0fec61d0e8d05a611f884b03fa05a443d8285033e3ff42f385e31cde167c7868055064621cc21786050ec21d64364871518ae10fc40c8ca7066a1eec3ec81e104ce3aba21fc0ff061611e2142c2850f1908fe142823f0f1909062178e00847f3ff40cf855f0c06318c0fec1690bd2384a0cfc61310f105a630988791ffa180c0b4887303fa067c42f41fd8abe20ec4258355192232ac7a1419f90e63ff42af887b0bd2178c2cf8e6f08fe0c8c30287610e521bdc36484af1076387c1aa875300aa13e427d886f09ea067c12987d90b0608fc12085af0a660f120b4c28510e63ff42af86031eee05a43ca83551e3603f476787831b223c843bc41699f2a3ff4302829f0c06125c41d875f0e0e1d8437b8729085e157c31683550b5213443a98d8d088210fc0b485050a0607f406e81810d6e11a2142c87b0bc639847fe86130c0621cc43c85570fb20a144258e6f1bfe0c8c40c81e505220c2c7a742859ffa155c3098879097e180c2f485e309d221bc2cc8285103207947f5885f0e16191441d4feb8c5a12fc7aa872f8ec21812274cffd0c2621e47f5872f09d1384e385885e86e30dc47094ffd8c2a21a27fdc5e90e153fbe7a084af08fd3c6e78d8c931fb91d9e2c681e506560c2c3b38f9a9d93151c3314735892a3b2439a47e7875a3fba2c0c5810b061f9a458c4fb11613fe60fe83c89fef167c2014ff5872a0dea7f9c0930511196e252865a9fe3108c1f04fef8b1634b27f6c57f1a593fae33886048e930a2c30787489937326c7ee4243839605cc12181a88ebb06d43ae4fe9805a01627f3c45308093f962b684230b99332e665805099b716e473c4ccf8ada3b7c2fe8cdb199d35160f88d44840b01042b586150a1a136c26e835102f608127f1c43109261da27f0c0511ce23b0401b84089fbf09dc1134ccf8c76333a7cdc6071f3536e620f8db89d7701dc75d4f878ad63e1a279c61d09e5134630584d09fbb181c64847538c161d4a695c6091a55356600f85208c47188c6ac4ecb8b2e09dc7654eb58c4e3ad27edc41d08053f661858d009faf05cc0d84fd580a20efc16c4c5980ca316239fc3a70e7d353e14883271a9d3f4e1a884f919ed34061488d0085cb07941724fd18772122c241416d82da09727e7c277165d3f361a2835a9f9715fc2d84f258b163c92637c639098a16746374f878b223e1a6bbc5951aed3f2635f81a29eb315947ac47138c6616340f285348d6f1c4c35b4fc78c66078c2ae85349afb18d46be45e1867a0552288c511093217827e2c1e70b2e09dc12d4fc38b2e0972789c0fd1e253f0624f88508a23162c24c865c89e7162c24f865c86db1444315859106da13ca1abc57319660d5c0094df983d637e26b9c6391daa35ca1abc35707bd3efe0f082671e513ef60f58280831b18540c64d7d8b4635f26b9c4c51ae50bb614882ec9f7718ec17e85fd1d6d3d3e31182e48cab127407d8f4f0ca93ee66c880fb1e133c243ac4f9581f635ea31ec5590c7935ce2198d72891b0ecc2468f950bd212123b9c1e30ee53ede05280cc8a4b0c2c2924e3d9c7a0bb27dac0b51f670a6c17c4f25874e3c927d8c1cf035d3ebe39a8c5598aa340a7d6c57f1a053b8620e8ee085d70c1c0f1855d05d53e562bb8f949f5701942d18cc10aa2) (ReplayFast.packedGroup 6 0x26f200ac0b9002a006404483eb07f627144ea80bd06861a643768364850f01fc04088e309fe265c0198e551331022647d8d4711f6130c2638e97050e0d6c144828709f606ec1af835b0112348c47a811111810a2614484c309923694691898086bf0a1c1ad8e6d0513348c416428791f6146c04484c3098e0a1c47685ad119d0a1e47d84c3098e34e447d851b1b020224348851b11f63604390835b09f6141c1af808901c21724410873700361c14083893f1b0222647368e3712820084013841907de24b446e85a70b5e24c414481ab050e07ec497822f0a01226647f83ed120d1cde04480e100361c1439b4821913e23ea2e4c51b11f6360439085070112038426184c700361c142e488ed0e6f23ec6c088cd11963a0446a435f8112038447d8d810986131c1af83d908c6006c3828413119a041c4a0469180de0bdc23180331d25141e6a988fa89f713ec34888d689f723ec44f851a86b723ec28d84c3098e1cdc283835b11da235a1adc8fb0a361cdc283808906b6360439084c3098e0d7c71083c107b2233c4668081091e122441082a3133a13ea410c8cb119e22e42248ea88e6f152c2618539098a13240d98737038a071c0e081bb132625c44c1819718c623da39bc1b3098a13244d381b9035a2642283c5070d230224083894c8a0f02241ad88fb0a36360439085070b5b041c4a14507811201e447d8107022a360426184c706be0f042478489128213ee26184c500363aa438287370832104c2d684fb0a0e22ac459860b0a0913ee45884fb0c0e22a424982848b930444044451b91f63924044815b097909ae368826a89ff01fc03c88c487370384069891e86b7038406f89a085ef02044cf408991f602241cd835b09fe351c699808702c6146c2f785410a9217ec2a585fd098a05340a482f708c21d3c49e84bb080625144ed89d5137a27a44d783ed05c6208228dcd33010e17bc2a08549098614e42638163029a12ec331851b130a3abc60545c39132209407e89328a3715242618539098e19ac0318e71181513fe259808886b70d6c04484b311d102261ad88fb0986131c4708e971c9213fc6a3895f0986131c044807d117a23b425e40898a3606ac4a880890b92132426385c3117a00cc009809d121e0b2c73489548b87257c2e1895512a20a8c71945c392d60e344a781c112a21a4433d86bf007e059c2a581d718fe0e444ae8ddf11e608bc16a85c305011a466a3896101ae25fa2e4c5c9197222f22e4ce8907b2258a28dce490986132427f8da518c6398a27fc5410a7226542e68872882b0fec1624407805a09ba1e9c5410a9210221cdc4ff11f50e6626184c50b92146a130c08d04c10d6e47d835b0732227c4b14399925201542a085490986131c45e8cb900e2043c6a3896312ae25846c0839b1a1232044af840712ba0d7c74b895507de0f044b580e308290d6e02a88fb0a8215241ad895b1a8e36041cd8407138e0e64151893d123221021ccc8fb00aa256c1cd83d3138e15246c08541080e1a4447d8d811a8e240408588cf119a0e6446a490191f636046a388ff120e24041ccc3ef0731271e1cd8d470bde17ec22e46919196042c47e439b9b0215042a484c507350f4e47d895b1b02250402a893f07de24fc2a488fb1b0215042038d47128617bc2fd845d12920e66222884086b7015447d85410a9213141cc835b07371024162435b91f60f4c1cc84c3098e12cc4e3839b06b60f044a2813d13aa276c03b8e770d221c1474049c78986131c1af83c113c2251409e89d513b63aec6228e7687a7130c26388ed13d10e6626184c707320f4a4e2c9e913aa112c490495b985a38da48cc91913ba0fbc4eb493d93c624f42228447123524f64e9844b123d13fe26184c71d2d105626184c5112a224427d84ff082924661f883f313a123ee4e5895b127a397447d82a3139a049c7678919138a1a4c35384af138e02040ae4ecf9cba3b3c47d4f1b813602f277cc22706413bae11b826e9da702746574da99b52012a1bdc4c5098e0dea4e2c09b138a02f2767c0d30546246272ececf1cb9256e259895a830307fc0c041ab8396092c0d544cf8ac2133a767c4b3139527262728329102919e603e8678938b110c26284c7088e112c4e48ff513893b1e10d8e709d5f00cc6454e3586521f2a471c07300fe238a6dccdb90242048c46d4e1f829a058a709c4c50992072c0d64d8d9b1a2552703c5fd1dbd379e04382609b73243c09a88e09b57073c0d64d9d9226249c272891a926724bc48582cb1265363671989509aa7130c71049e59aa62572390c721071e0e344ec47218e4227926c0c4c3098e38d26a9c95109ca25aa69cc3c106bd34ce0128e3685ab03bc16a4d23898a132470d4977938a13344bb4d09856638b2683c81d061621f267fc325103933ce1d18cf2997332e4477c111020e23ba679c1d90df1339e48588dd025224a265ccd0711e132c60e581aa92df06fc0e1896e8e0f0eb438349858a8214e425d85cc84e3070c03f827087a70f4c1ad496d92da13344c24cab81ce058a2afc4c5098e157a631c4c3099208440e88196932b25ac4ca8952987f25e426689ca985b15242618539098e0e64605c3e506bd2a7e1d583ad10610e7e1cf8ce68f071f4c13387b48ef33db417c42d585660b523afcc31154a0fbc6164753883610123a8c4391da5)) (q (ReplayFast.packedGroup 6 0x3f43b886e305ce177c1cf82e90bb214ba210c6e51e3d017e210805e869f0ec41a748b59aca22cc1ec8d709167014402980071b0d22c60af81610051113625180bb089a22c20d0c32f034122c625185288a23187428848ab8c86324c7f148a98c0e13d2398c1af0362009c00883788b27163439a425f8786284a0d0c1a104bd13ce2c98f7c86c718dc7cc427b8bf20a6c14c81eb1aed097e1b1873109e5055e2ca841f198201942a8825f168609e413d836b0052057c0608156914f17ec2f885f70bd23eda05fc0bf0046009c05880b7001e06441ae46c18b061b0244fc5611ec11cd630e87348483181c12042858c0e0a120e4c1690391227631d8d448a4f181c2934563866e158a44cc48f1e0d16062bf8580911f01c47f4488182d23532415c1691a810af60b482bc858705a416142bf82d20afa30bc1690c2d0bae31982ea8d83157436048218c5a34aa40ac6311931064e2ba81928f8b38dc639469d8c623d5230ac6150d391e860e189de8f3f0c4418787a489eb13d4648479d8616353a3c9c3171c451d0e13b8e70858305a41604737824202f2390c0991c9d1bce0778d2e8de301c433746ed87ee16ea28fc021003e147a27bc0650b460ccc693440d8b4618ac1ba84f718b210340d38cbf1a2e030c23346eb893e12943cd428981e20a2235fc237046a2f8235dca95151e08cc54e469180ea01ec4fa45c981ae03545fe45c381ae02f22d6c55107c5146e0888105143108ee0f2823a8a0f15a464b44ff887a309a27dc3ab1a5912a625f888e88c72b34519810b169d11262ac8642881704f409a8b1c87df2a2c09c8a6c87432e2c5e084cd17690e7e712847487332b3c7b18b5086f728045648107156d0da606f8adc86cb18a46df435f8c0e1f12135c26b02b90d6e1c88fcc85ef0a6c76f42e381160e4c1fd8e2906f10a266d0828782d23a0a05fc023004e02dc05881691d89006631a863b0639005e1048d3c800b0054002890f003202241a885490a7212ec48e807711b6005c7444005800a12ec00c80bf01120d442a4853907be3a244ed807711d102fe259800480af0854190401789660f7a002c019002a17ec2fe84c3099202fc00a892901360a1c00a8929003201bc26184c900e6238403a803112a636941ad894f1c2600141bd83931c8233946c64005811200544ae834312d6005c4a889e502ce001433686f30d7639cc02b81a2850f005400c80071caa258a05fc95f00ee020c4708953035601cc6d28eaf014e02fc2fe85e7057a02bc73340bf9c5a3632039c4c9098e35b200cc073002a006405f84b70952258a05fc07d002a12e44af40198bde17ec2308073002a02fc00c828905c60a1c48784b112410b8e4b084b113c10a2604483510a9214e425783e6850f01ec03880150112130c26284bb11c2254c4ae835b035611244f2888106aa227200cc07300f601c403e801501120d442a4853907c6257c48e88e7132e27640d5828700322772143c987029a0b344dc40bf80e601ec038807d002a02241a885ef0a9217f42fa8539098a179c1bd834d07c6257c48e88e7132e27644ee80bf003300644a040bf93b224744ee84470356009c2a485fb0a9617f40a682ff090e35442e14073802a22f425988d08033111c04484c302721e741aa8792802b0064044807900e60a1c00a8463116a0d6c0d588d7118202fc465834309ca0a2445c88bb01360484171836908163912171c0bf1196112c46a4289802a01e41438073116a06ac460846306b6235c05f88cb09ca02242f785fb0a9617f426184c511760a2407282f7118e0bf440a82e31192053c743845d11aa0e7c09381d10f42133445f42f7802a01e41438073116a06ac460846306b6235c05f88cb09ca022426184c518c622fc2668864851301e400a81019176041445b40158102005414382f71d5e26ac0848940802b01cc00a84af11d102fe1fd8364802b00cc657828703560d6c26484c31b4a01bc2fe8015017e01ac117874305120d941af8097011215242fd84c512162444489891b1b3a39540b383431bbe205424281010d750d9626284c71d610d7e01982871da6322c47c4289850e00cc00a835b051102fe00a8033050e0d6c05f8289924e25347698105121102fe2648287098636941ad8033195e025c00a83eb07f60a24037835f024e02fa1afc1ab011217bc2a0854b0bfa1314497892d121624fc739816707321394378866305fe24e440a86bf10f60cac6ef40bf89920a1c2618da506b600cc6578097002a0fac1fd82890bfa179c2f785fb0e4e06ac037808906a215042a584c506ca0e6433182ff06be21ec03380bf12da13344bb89c912e902fe1fd8033195e17bc2fd84c30f3e12543ce845d017e106c1cf82731b290e660a7824d00cd0d9672a892086bf00cc1f583fb0bfa179c2f785fb0e4e056c2a0854b0cc6054c17f887b1da60d7c08288fc86bf00cc6578097050e06ac26484c31b4a0d7c08288f486bf02241a184c509ca39cc40a86eb02020ca44ba41018112130c2628167099a19b408088a6851317f42f385ef0bf61c9c14381ab00de02242a584c3098a263c4be8949124a275c4f7816705120d0c26684e51ce61e8445386eb029e19b417f810110550d6e1d083988513047c0928067049a270200ac033195e025c72a8287035601bc4c5894502420054035824d059a) (q (ReplayFast.packedGroup 6 0x9260e5824886d303641b4405f8b2a017a04fc09f0de51cde06987368dd7126437549ab811a26aa0c1c1b5030516a61d88fa28ad316542d4419583a60652102c5690409184e3088612947300347bd49c382d235ca482c905024e04cc49d4905938604944a54275920a09d44b242858ab20a12519c13114f5273673c89cc946301fc0408bf294570a8c0a84a2795e22de40858a58943f27041f889dc943b08bc19e4a1b89e21cc250ac40507a6113a48dc91b154d282e16482c71641281e2f785ed139b27340254a038aa205e465f4a018436319400f8196912f223444b49ff86a2022412b8251079922364468499092a2222446cfc111191b46368815c93fb27a414e89eb1bd1277e4ef8b7a93f32f145cd85af177d27be5a28b550b5e2d3213ac105128d09ce13a82730051279660b8b8102122f0a47cc9e511f22b3c0848abc91f3279408988f893cb2b9c5d5810516d9278e5c08af7020a2f0a14eca5f1702041c5e14177936204244a3417182e20a740bb822493bf2d842d78b82916f036456f403d877600f20cec8b70339277653389f5021629ea4dec9dd137a049c0968b0893bb2d4458d81391785221644288829357391c6f043f387e630aa100cbf7040229124cbc31f063a086c160494d929a265a1f9c3f3154523be4778107020a27fa4adc95b157226ac5a6495b92b626ac0838a0292b7256c56545db8bb62c4a100cbeb179208045f849d7860e0c2c3de49d39d720b0a26cc4d90aa527460238933139905ce0b981a8939b15ec10785528a37146c62349019b72339a114c57b045123d648088f493972a54591813516c12726029837a938f04240828aea91ff17cc05348bf842a3c2a2e9c253117d0e662e983988d7f2dec579810517791aee72d88fe84731afc35d823917dd27167b3831e93832bcc52d810b16f526f65c08121167d26e6738859f0812295c1dd80508b5b14fc2d6498f9a8e267a4c3c293199526164c2898714a2041c5b649878212261a45ec8bd13722b0228dc98f0a36041c4fe49b98222289a4d5c1050222287a4d0c1f700d5267e29c854907bd22de45b82be8deb38547d986f4916f22dc15d423984722f5a499c5fd0bf624ca4cec1e90e8923e60868b5091cf23e44734997963e2f1409c8b54932b3854009450390f220ec2818868927f0a54160492d929a24fc2edc92d025a04845b14217842e34122e9cd0d157a041c503437b8bb60dec2e98a15155d263e28d8ab291df286c0888ab4917b04140838a0a820332e445e88ef0201261e08a8a22930b2eac51a810f16a11afe35f86ba93030c0c187881a92ff011c0248eaa92fb0ae411349779d5601324bacae3020a2da24b6c53d1ab5257629b8fa8843b2b4c51c810b16a9082e105821c92b7042c518495783b23ba247dc8fb0f7516862d0825c843f087c74f49558a7a3d42152c2a5159525465df8a8707e62ee2152cb9d054a2e2a485c21105051dee485877a9017202c434494f836606bc467490b80fe242a3bdc90b010601ec51847758ef6099c3ba494d929a04840938b40929b2c340968b84928304e458c493f8b5e24ba49cc2c9059a2f6a284c53f0a1124ce0538cae91e3021401988f10dc124be4978121024e2cf2498c13114d524be5be812d160d240603f890091eb23d4480492d95fe049c592412b824204ac0968b74925318dc32f82ef0c0123d604188f4923b072c014491b854a2c3a489c8f303220d6a1b4c8c506d124466388b2b067507460e881d70575242e48580790102290a485ca2b00fa2e5a484c085005124066de8a7f152523f60e881d7058123ee13387d891eb01d454345d98bb21ebc20787b08bb3169c13385d9081e1f3a479c391005123c6730806a91db0cbc3ee48e7925223c4086895691c714e42a483e291b7053c62448d781c61d7246ac8d517ce06f45e548d5837e070c5e448cf919e23540e281b717b923564678bd503762fa2467c1b9038e070c5ec48cd838e3d9237acd5f0025113630e844c8bb70dec08a86f48ba7043408789f886f728741bd440b87de102c090812714e50fbe2e9840b07dd174e53a8afb02862d4a2c7c14d1b2d14d62b381e10c5a0eb42c785db0a6a1c6c3b087690ba635aa2edc5db0ba23802465c517072e0b1470848c9868a320a2d8ce0711390f162ad87230dee0f147e985b0918f183c6c544758862125c23a465998ae30f414883290cb1231606e80e101c62b1a3c8c7890f2212543c547b7840e085c72b440b8246102a3a4cbcf17f60a94576471f97622bb40828b728b570d543a487b685d7297c5c0810b15ed078e020855d03c60eac79f80fd0e361c7c37b86c519b20f1c79485ab05d5073e0e780288f43037c3d042e781fa0c0c76d82e685db078c17644cd981a2ba421e8c148403080426687b69183111c2ef48bf99fa06a245dc0fd1f5d04a6585812914f922e60b48293062a3ab245bc295032d1fb621983628e9301040568a068a57183c146852a8a1b31f42868c6083ab07540ed82c089a313443ac450d8a1a3e9a365c5850afe1fb20cac2b10329062e0f4818a800301d436786cb0d661a1c66e800100b11cae0eb81d304451c3604982110e550836048820d0dcb39e474d46e380f619fa2efc0d708d21c342e1432f865e38d22ecc83904ce1f32297c1531b8205421cfc1d105790ba63a4876a85cf) (ReplayFast.packedGroup 6 0x14943a0447b8c0e32b47c6876a8843181c427842110fe13d43f144218842159441844218c0e0f142c687e4878f26741cc43c58c3a1d02181c311061e1ea2146c8190962199443d84b10cd212c40f28855051a03f47d7857f10e50a367e8885e84070c1c3b9417f82fe216a0f2c4b10cca12c40f282030cd2205a101c1e5103a079410188250afe340c3b58cb71f2e208a101c1e5040638344094203896207944118811093e15fc656876f0dee080c406840f074e156c1e38c31007e12ec14e42038dee122c40f83a7081e0f1444f882683c3157413381e1040507962588665096221ec18181e5051a108442a428d8afe210c45d888883cb21ec334887303ca122c6e987bb060e15fc3b941e5860621ec0f2828d10aa15fc45d885e83c70c1c0f1428d8916212c146831b091a11ea146c48b08f631bc385842b0ff62154437828d0c1e127c2608a6a88f715fc31987fb10aa1a0c146860f0c3a32b421685311a5111063f987b1106205fc4224421893e32b43b58cb708f6217a1e2c40f078907960f28302865719a443b43038cd221ca0f2c5810a56079418187dd0b021a02181c87b0656110407e873508420c041818ebf02d21fd2220c65906020c0c75f81690fed079629581e50fde160432887e907563cfc38d86750dee1dc4220840f113e0f143f544419f5a1f8a0f2c5810c66079428888870ab6213c4318441074e103c7a983c50e3514460f28581065614442ad885f01fa17542e888148a230cac41a8831106610bc2884421865607942c98421111119463f088bb0fbd14ae295887a888320fc427886d081e12fc220452b8b02383424586510a561f62328c48b060619440b487fa8a5714ac6e98483074a195c2ae855b0f5d14ae19581e50a561a0e319883b0ff62154216855b074e0a34307861d093e279c341452b8fe614ac42046df90623efc3d846818fa61f3c54987d08ca30c0418386510f75196644b8c5101fa217a32bc1e50656195a312c2a306f512c643c86250962199c40c88550cb23c3c34046598dbe39842f88fef0cb11b7e42a86818d021f6232cc855061621cc22487590e2a20ec516885e896321ec40c86250962107c36f8f410cb11b7e3b387d88cb3215438e885e8a4b159441944b18cb2207432c862510b2341c34087dd1e1e20fc6c487590e2a01942928f3f0646218c7a08f4509620552340c3250a49196632c8817169e214a32cc819061619642ac830b0c85189631286670d021b7c43e881b10c2215c445884d1c0a11ea36fc6810dbe20bc40988110fce203a36fc87b061621c407e871d0dbe210238ec30b06521c72438c68110bd1b7e24c829106521b7a340c68110f106860d088708d03206442a887b1c1a187418586810b16127c41d856513ad1a0618588310cb23622312c87910aa20643358b550522189443784c10d012d5635c83230a490d1e7998c95001600441a38744952731545494b4f8652149232cc6590eb12a4e249847a933b12bc4ad495584ee338c7e284351d1231844aa47698862124c5a7876883db0ee454981ed13392d3e33a8f9c967b2cf46514b47999217ec6e24b418c1213d2594c077165236ea2d8c3af0b612cf61918e0a966f1824239447b81fa11ea516c4311e251a063168607085a1a047cd48ef91de28b2595c31d06f52c96029804b15d60f741e6856d006e0f7a58fc2f701652b4e0f88fbc95832b04084810d15a52b06560811316a9271e5b889c7175d2c762d18f10834f069c65f4b198e9e16b258acbbd16f6041c52d4703871a142c381841896270e64327837a958f01942d182731afd062618e831f052a0624160420b84160b02516cac7145a042c5a34a4b96ce2b840858a4a876718e429e854507663c4257fcb4902722c5253eca7d15fe2eca57dcb071696051457d4b0f872e390c0e748e381120d444714141901621ca09bc137153a2cd409a8b72826f050453d813714e11cae3958223056a0b7a28ac5150a2600a2585c0a700252b7629e85450b9929f657f8adc924b0e3c1c58c328cbb24f439b8924824b29f4092865c94fb2dd40978a7c95ff2bfc0958b0b02662c0a586c53f0a8e1732583c139027e2c5a57fc12502422cda4cec639077226745494af39daa0afa578c1b717bd2bae0488ec11a7a0f5a56ecb53026e2c7255bc0211ab12ad666d8e1683f3154c73c81f8954f185c3004173839a05ca54ac3ab1fd91e966d183070f49275e3038e028f3f1e7c3de830d0ff91eae4eb87ab0622206a542c5b715092a4e2b78cc2946f251c368c965020e234a138c27100fe1b42512caed16e6042c52a4a0994122b4451b810b16a528265128abf020e2822512c111020a289250acfe714292a1e59f8f5717010f2e1e58a858b7e154a0a0c13b02822c22541c35b1f0e0b1253fc381070a307a12ec25d173201ec51a425d80fe01e452241a5834a0972539c27f064129b6199828284ff09f413f802894d718bc30d8d2919a5299e2b68f9294af0dbc2b449f98b9e19043ac8715187a175a203c237080d27be160832092d30ed4035495987e20fb45424245848a093c2a94931827a2a0a14cc299052a0c6a476c1db01ed102e1978cff11d90fbe1c2875c8253102c1f78129025a24c24a0ce7102b11cde04d873692570ebc7fb4905920a25a4495813f12b11bce4f789f90b5e250213dc5fd04f5))))) (q (q (q (ReplayFast.packedGroup 6 0x260447c84af015a2ba45328ae307e2212a1f4c48300aa18a435c86630e7e05542a388f106f60e6418e84ab095e0bfc64182c507d21242246c48300aa18a42468337063a12540a888f106f5125605b80b51b4237b2246c15309071fec02a84830c5237fc24644838ff6120c19b848d8cca0c744c08e5109663c62241c6650906015431486630a8e14dc35c84b30972123436182ff0bd6320c16288cb09b602b40a08af8891b18a425c84610bfe1de2241c66505ae015435c8f7f13020c7425984b909061b0c78c448388be1cc45988bdf05962fe223dc1eb0af225744b68552802f023c00b83dc88f3042c5734473977a193c5d344318b2e3bc220ec10b15e90eb62bb85b080ab0154187c665034108f66d187a50fe1081620e859503d6329c47182151f7507864c087f106161ff20bfc17f1069077e1d6862f1f2e1c6c36281df10ce11e43eb41df83c21f620bfc7b502fe1fda02ac28d034201541028f1d0cd208f425981611eba077c43d888d08e6366c187843088e73afc72885eb05d634f417e423d83be3d7478e8669050621ec446823d061e0eee5f68b9b02122d8a11ec48f13c908160d0828d00aa21ec11e815f040a193c33481df077611cc748800701922504536888d17e911ce446843185d611ec5fa43bb82be19a40ef83bb1d22001c064894106660f1647d88728777223472882ea861f0c3c1e2423d851a068402a864f0cd2077c11e86c3077610c4239447b8506146458f44738d86054a218c873066629b447d842197322d840838a44877739c40a8430f8b1a0c3a11ec1a1162639c40aa81a10c9e19a4439828d066629b447d8efc84572e841158ade840b193c3268649060219a40ef863b1c1a382c2408cd109060c8c19985f10a8a3d1c7bc82eb162621cc25d814d10f6187c652876f0d8a1f6450f86de83bf0c5c78e831710f619a41478f5d091e0f142c6885f153e108202ac28d034208147e883151db23c8443d861f0cd20a4c18a81691d7e22e417e82f9095e077c2a385510646102402a823c822b2d740848115143108f61e2858d1f1e1dbc364823d061f0eec3c18267061d0eee42983bb10b908160d0820505190ede0a983038d862c4a17bc4bd1b420e62102c3031fa219a417b8431040a0eda218c577091e106c44c8f2d0e9e39c43a942f78cd20c0c7e88317051e123c1db82f7066635f470a8cbe876f21ec365885f10aa13ec41d43038cd2166c7e8863b076e08141418431078a0c0c42f44318b3615dc247841b1e1a31d47388dda860721ec2c68fe1061e0c0c42983bb89f620e2181c30310750ede43d86690b3613147e883170af2329c63b83b7077610c41e282f706662652218c59b098a15e463b83a51fa2163442f84219a5a2152181c2670c6201044618a470606125418687f4878b1f743eb87d10fa62a543e6430f8f7e1ecc27d87ae834321e414681a1034e0cdc33383c51a7e08146ff85ef0c321ae42b1885f0fb234fc333859f0c7621bc21083af083624ac187855306c2321c2aa85730602050432187250aad1086260862d10e61eec41d831106050f160d381a1051a37fc2f983370ef10c3e20d892b13722c620d3c1a710f10c0e02083ab0d8109e62ca8e7115de3f820d3c28d034e0a4c76f828d034e21ec79082790fb2187c2c68855092a19dc18887ba84f3187c14987d910be382c1818d83064618fa102c33300ca327c27b81cb1fe605520d3c879034e0684146866b040a21ec13c87fb0c123574239842084f311ec102860704f22144795852484f30c3c13c83231c16217a187ce0d10bd09e613c8585078a159c2b28835168e1eba13cc7d509ea20da102c3331dc6327c27b832104f2310469241a783420a34335841f040a0bdc27b81a71981081614681a1040a21ec2468431061e108432044318b3613146538430891b182440144318fa21fd45a08832840b19ac43d81fd08620c8478e82050eb230f466287d288632d1c42f44218eb230f466287d0834321e40d0828d199a06841468337084210c469f88550cce12343dc88490fae124c29a448d8ab2212c3dd8311115510c614681a108422154218866710e510c62ac8431091a181c282448d8ab20cdc35c8801112a130431088208843158c42f430f861e0c443d343e5884615b41f243038602383a102c3031aba34843d441a18342127c0d0828d0842081442788591fc619d43b18f211b221efa102c1a1051a108479082050f622104188848c840b0eb44fc858b062234b43d941a188420a34258829310fa215c430884d195a383476f8e0f0ede3c8441e87db06021bdc36287bd074e32a40d0850710ea081443544b190f60a34210829309621342288cd211b121f02268c4d10a4a144418083111c1e1ed2292c8511c1a3b7c41988a90fa11446656876b0ce234843dd44d19086383476f883111521f3a258c4211e420a32246cd210862187424a84d088430a342468421093f21f442b87e7109912361468421091a0c3c3f987ff0fea173c239448d851a1084246884f0ffe1da442c448d93f21fcc59b884088431084180847b1e3a218223dc301061e3c743fb442190f21084706847b10c63834246876b0ce23574402447b8842383442144218842218c23d842110a232b43b586711b1220d2246ccad10a111ee42184219c160c8c199842110f6181c2c5847b0c3e) (ReplayFast.packedGroup 6 0x117c0a4840506ad012e022803d048a0f743358e2300aa12e425d804b0a2e05fc65d8375081a34c422f8de50809012e02a817f1b0a388c0a0804a82ff0edc57b84ff186901861f08cb312fd012e57c8c37087a30a201ec24509720154025845f05320dac458837507ba19ac326864902be12ec02283931e5e27044578e8f0a2e1b6c1738061062e00f40a680650816289201ec45f06de0dac0ac803d067a05fc2d181e704e60692030c05508be0dbc1f5831b07420534030862302fd0e8608f89dd0ff616ac0568b2915790e4e02a8245053212e4025845f00320e4c7388e8908020ffc4e84393848a217c21783dd0cd6193400c81610976056c0ac83d307260c5c19e872916390e4e01f830100a622641a887fb015a1c24463439196120b2c5ad4299808a091425d84b9009605d61ee80550886047c1db8c3115ee30d459f80990716177a025c055048a0f7433586490032057c25c84bb008a05240a5804b080a0f4c1b5845b08b205d4512839106360a641798d111b850e4618b8ac7081505d602a8245003212ec0a4804b07a60f743358649080a11641ba836b0296030c0b0815f008a217c1ee82d70cd60e4410d8215062e2b1c0ba840b04722dcc3a480fd0f910e4618d805305320eb414181b104721f62025c04507ba012c147c3b705d5012e1ee8045048a0154335814b051e05240618649003212ec025821500c60c5c205825902ea11641abc84b076e1d7a147c3b71839012e122805502960f74335864d0c9200640b0815f097212ec022831b009634f4029800b076a0bfc1e083df0bfa320c1c883cd11e60b141ae859d091a06cc26588a5076e2fd46188c39010623ec38141879d1e0e441a288f3058a0d741ab850f030d0916122804500aa12d4147898511f21b0c24a8e4102a6054422f85ed0c5639c474483f705c6095c6ec428f848a12d402a804507ba0a3c36184951c82054c0a8845f0bda18ac045839307f619ac20a83f705c610a432683e704ae2732147c245096a01141ee839913c602441d0828f1d12106c1dbc3b710bd0a3e4f1839902aa217c43d849910963dbc0268053006e0a3c3a34187830e3a821c6cbb1020e2952122c045097a3684122839886e7114c2274245808a12f46d083dd06e623e445f8215191619ac1418019131e15dc73883b5048a05521b9c045097a36841b982d704550dce1b9804500aa12f46d08efd01be070c35f8081074223e432489e30c6a0f7408f885f10f61264425838d077607ec1478a1d04d50eee18d8e7105de28521c6cda107ba055438f8ee71ce20a3c205438987120fca1b9c3a1008a0f741c68055097a36844f1837302a239c4147885f1b820ede425849910f50dce061814f1b9a10141b9884a871b015402284bd08da11ac6d089e30d7e3bf40a981550106030c6e68e8912120b5c1e081b3071a08aa1d0c3dd0cd50e365678bbb01b60e041f68f0287130fb41f88aa086e725644a842e785ce14d4617838918410da658784f10a3d04460888a05020e2aea088c111020a28821a7c34f13f6041c558434f8222041450b432b89822d12186c3e909f50a961d082a5100d0c0e20982e787160e32127c369118a156a06cc2c501b20f8c0108d14847b06c40d78009003e01aa0efc6a70d5a1a4c37780bd07a2104c596417f9a2e370c47f801282e32ea42768b6a81c311641a740d99f0225a41f1404587ba19ac06c8063076e1b0c02a80c10186191c325864f0c6a12bc2558531060612cc744847302aa0c8c022833301c205c422c84050656217c3fd8873153e212c24c840f05ce2032070c08f049e3c42022c3230cd60cf46f181eb05fa320c1b0804510f616041ba884b10e6103c41d40459d1e138c67b88af18d201141b940d980aa0edc16b86c307ba19ac323864b0c9e18d425784ab0a620c0c2598e89023e01440298f0b08e60554473800b001239e4010801f00de3bbc64783590a42233c0bf8333047a12c406c80e11c3905fe0298021003e1484028800b06b20c8c785803f067a332c641836110f605fc2b38375088212643dd83bb03be176418687f88acf05045608739181e20dc1aa8864876f14c418184b31d120542195c84f0656103c41f430387ba12cc335830300aa0edc1ee866b0c8e192c32784ab0a62117c1b08e8f0ace12547da86031bc618ac19181eb1dca21ec2c0c1410e7221ba1dbc3dd0cd612cc18183dd0956015422f866b0966159c24a80b7016a0edc0a8862b004a003c6e083788acf0f7433584b3162514c61ee85308ab72e7c06d80df15990e361c2838d1849155e7548f71070e308a29ac387071e308a298c48f0cd514ae02a849503c20cf42058ba316ce04145704525844e317c0bc451993ee3882283cc7b0bc114167b58a8116920fc459440d981b22b2406e8ba881c30e2c1c28c0881b3038406c8ae4896312c456444fb92ea2e9a27bcaa91602042c50744ed820e293a268ca4d16d2041c5d3447387d211ca260c10d158912c65d2843d175111ee031847a88e725d4239449f8816292a246c4ed0b490fa61f4810902262ae21f4cb4d021a2b2a1eec66700aa0fa462583dd0ff5120e56089c687bb199402a862907d237fc241831d1302125478c859f1d1a18a431b84ab095e1244786814f00c20dec6d88933137207a41ee43e98ff6199424686c309060fa419b814f063a)) (q (ReplayFast.packedGroup 6 0xf7422f866902be394417583b71f060dac7538a7304fe0a9202bc04701b2015400c8c89007a17041ee8077029619a402b80e104f21e7c1db89b3136a2ad2070c2771b3e07842058c0480ef015401e80470032036472884b9012632241ee866902be015c03b879f1362040203bc45f041209f413f807705f623cc1b581e101c104062e0879f135e2ad203bc27704fa01dc19e40d9803200f402385cb05ee015400c8c89008e00f41ee81a50d86278c47c88bf042a3b741db40198966006203bcad31bde01da00cc1cf007a011c2e085b907ba015406c837b14122c4c080801906420c7410b82770956077c06180c114e60db410281550ef209ec1234205840e08441778c5f0a4a280c65a83b683bf054422f87b7048d0366023803d07ba01540d280c103be055406c8e711d1209fc1b5856883bf073c01e80470b8216e433481df0c76005c02b88e683bf00f402385c107ba015419e831d03c209dc47383a104f22ad41db89b4802f023c00b41a5989e054c0d28150839f01541ee803d008e1b0c627815302a2368422f85c10b7233d419e84950bde091c72b81eb1e4e02da0d2c0d91ce23a24102833c81b31d0c63d4017802e3c42023c03d0cd2036402a8c89008d061e49c8a0b164d05fe5fc8beb153629440bac1c3080d05b60b680df116d05b65d080db159d011e06c803d07ba01540ef81a5064215bc0b684b90976057c0b0817501861b0c0a587790c4617ac13d8c83051e0c840238a8302fd011e023818700c105d60b6816102be12ec25c803d03be069419081eb0ade03641ee805508be39440ba822705d631a41db8595165d05d602a81df007a0694190816d097212ec0af81611ca20c5c22f856f043605d42ca827b06d62cbc3bc81cf029a280c204417581b205b425c84bb1ca205d20b6c03d034a0c842b781df01b20f7402a827101861b0c4f183b7083e09ec25e87791b9a05b2138c03d01b20f7402a815102a609c414e83b7083e0bda138c56f1d123a143ad8a57075e299c2ca8c9d1d2d09ae04886e4834b077c06c805504d612e425d815f04e21b0c0a58d9f034a0a963cf872e84e3015422f80770be618ac3bc82fd029a151c2a881eb08121e7c16280b70e5d09ae02a898511f21b0c24a81510be619cc738407788c201dc2ff8d7483df0e445b241df863a078406c8beb03be036402a844307ba2fac5b681ef180a305c25d840b1f560eda0f7c11f0296053419e8b31153608bc04d8075136e1a2c34b85c30972304a0efc31d03c22db401e85a707ba0154221898511f22eac361807f16621cdc34d86d302a2054c738833d03f608bc1298af104d906d65fc8b65021e29220b8c07f04d503660b8848b01b105e6219845f02f2118206cc17100aa0b641df83bd1896036401e85a7023e06d406186c3002612cc25583c705ae0dec504851b11de093c190831d109607ec31183f1029e09c44f841b585b210cc25584af08be11841e68adc82f318ac621416d829e2d0a06cc0d9007a0154744816d0c9e0c8410d820f063a12cc25584af02a2055406182ef066606d423283c9077a0efc56e801302f2286c7d8862b1bf906d60b6864f01b212420b6c0d91d120f7402a84b302a2055406181711e3a0e8416c8cb5067a15442a2816d1ba905c606c803d0cd21242070c3b70999036607084b3095607bc01e85c511c619a402a873b0b6a0f7406c86c306f62824190831d194e0eda06cc03d0b8a238c33480550e7616d42b683dd02a2117c0b88321063a333c65380d90c5612541c9417180aa117c1cb815302a21dec1e08443023e0dec24a80b5016e17b4315800f001a025c01180cf06f236ac28e83eb1f021f146e084d703d61e7c0b881df02ba06d47828ba683df12ac259803d0cd203841e783d9007a16d42b683dd00aa07bc06182a500320c841228047195d0a9602a83dd007a15b42da81ef0d861cec47382a5099a0edc7c8856904f2329c22d852a854b07841d6879e83df05440a980331ce202140f783ad18ee3a1450384c91b8507be22f833d1b82079c0f7855f07a1038625980e1007a15b4152866908463f9458685970b220f7c3618c8d1df20dea152c3d5007a299c2b685cd0b2e31ec47a859107b203841e085a7023e12ac0a8835705ce0b6c6e7894f049e137c33e86ab0dfe10640ae82a481c312cc1f086c3007a15b40708597199e17341ea8b131655038602a873b07c21b0c01e8a6707ba03841c9c3b7141103861ee803d0cd23f942a0854309560f84361805505ae093c4678423161a030c53383c10b4e047c1ec8c7b0a0e0b9c0aa83930642086c17780471e9605e40098d170c2e03821c9c8f5061a0e4c274850487271e7c0fd84e907250f8601e856d07c2165c25785cc87c312bc259803d00aa33e41efc03d0ada299c02a815118f60364255845e87a317b42a943ad8c760eb4766425984b23f1473843cd8c560e5c62143bb94862d7c0838b96875b38ec10f439387261d5c19543a18e763f521c9c757172906d65c38b8f036a2e221bac54907650d5e3618150807b015401e8c89007a0f74245866a869f0fc4675431b869e28a2122c20f0442154a01ec2451ca200f218bc4370536029a14ccc530809069617c88c90de901de2f185e908c1012e03b83f11b750116528847916d900f6022803d048a0f743358e2300aa12e425d804b1c42) (q (ReplayFast.packedGroup 6 0x1d146e28d1302521e320cacb6f1ed6041c529412b9166325455b8f3d0735017653e805d15f604ac581413394fa2bec0958133041102262488089007b065401e87130cd506361df80c303190656248828d011f158c335408989220224219866b1e9a0da40ca8f1d0e7e0cec002837b090e3a241d98551011e16820cac301092213e4625887310f211243b087230ab220ec79d884a82830dec74480cc82771e542078798824b04cc57d40cd819a049409f8133028e29d2092c0cd024a2d4c09d8a8a819b03340a0893116950506093813114f103360928bb2814f3c844c3408989220334044837b15e636b46d98053192a34da044c0cd014e19ac248831f192a145c79e86270b3200140b486390112075439382dd08fa082a066c0a7063a0dec031878c814f12440538f1d000a0c4c14981690cd618e46668e0b1c120a0c330892908fa154c2be84d3058236b402983c50a35029e2488f1d0cd613e424883211c16029c33083b9193a140a053c78d00c628244ad88731096103c250883281131cf476a831c80e7086478540639d1204a40658f49019901760938b06802b088c1004005800a02241a885490a721314263806313da065400a899f0eb6108c0ef8140802b022400a800500ba234403980a7000a00544a28e5101120d44261810f135e0ae461f8882814f0f0c25d89da80c700140448351032a018c4cf80a6832b12e400a40a7898a130c28b85a7000a02244f0838700ba234403189db078601f420c86ff000a0174468808913c20e1c00a80a71bc2394404e89451242043c6b789af1a120ae44d181bf12f1029e00282f680c712ec00a405d811200144f080151356018a00ac0a7096a00140448351133e029c26284c712c600540ca805d072a0de41e98e891c55017600289e90a9227b404489db070a150429c89d508060d0c1f681990b4e199c2e68417040e21ec37f86fd09ca1ba4343898b1d1632c40d584a3045e01744744199800a276c1f689ed01120d444cf84c3098a21cc442835511210656044800513b60e1400a84c3098a33cc28b83a31332169c3338e7f0df221ec4d181b313d2037c3d084a519d5029e053866710f600142a485fb032a107c24289e91d6622320cac0050979050600289e9098a130c28b89ed13c217bc2fd845d13aa111440440a7800a38ba039c00501122784031c43d1205001625784ab09660014031864f060d018e245848f00c6193c473401b82923122002c4b300e6029c15180a700360edc2f785fb0a9617f42fa84c30a72131426485e7000a0d9c230819502820a846d28e69057a23dc0dd866f0d2602dc05a8025012e0d3449e8d8d072639f448f8f71124d050600d854b0bf617bc23085fd05fa0a342fe85e70bf617bc3938541098614e426281990b9a05040e741998bf617bc23085410a92130c26284c70a2e3a543338403127a21ec370836e832b17ec2f784610bfa179c393854b05fa13142638e7112020f4c0a8837d127a1ddc3cd878105de03f449a40a791ce006e00d807391c615242fd84870921006e00d82a3033601cc2fd85ef08c2029c0ca88f1034e1b820cac3c10bf617bc23083670a8217f42fa84c5098e179c1f58cdf1d2a0d340138e3f06ad029e2fd85ef08c2131426383cc80e717ec2f785fd0bce1c9c031401b8bfa006c631821506420a94039401b8bde17ec2fe85e7014e1c9c24883c10bfa150429c8997032a169c2e6832b04360e441e38199076e006c38284190d7506562a585fd05fe0f1c0cc83b70bde130c26285170cd60cdc6bc88a1129e006c382808906a21aec1d083ad07e20c0a053c4c9032a17bc2a085fb0bfa14e42f3872709220f0403980a71bee1732053cd23078e06641db85ef0986131428b866b105a1b9c01380a711e20fac78186ba814f131426185171a4602241a884c707a60de471c8893020a10f44a140738bfa17ec2f784c5098e029c2308073079b054409483d306fa24f43c441bb879a071c0dd8982879b269c0dc89908337130c264821b0572066a1e3c01512be020c4a9439b891239921c8c39112de06f44b8436787360d9a1dbc089070a0e1c4ec4199833225ca1d6c9671cbe241a1d0c8dd11c2041446c436f898e13141e9837d06de21021c9c9670cba25221c8c96f1325018e459806309210dbe48c86eb11d50d5e416835686cf258406b890e86af0014044835111463c0c4ec8db50aad065610d8194865717f426184c90c8a27ba183c9ad1cc50bde4a288d10216240a10fc01902c507e610f81f882ef05dc4b242ef860e0c443c242db80520db40d642a591fa1b9c160428f9b9e24fc0d4427d801a02c213dc00104d909c618f89c505263b7c4d0424781f603e4409423b820e28fa10eca5d083a2dfa108c21105920b1c5068afd020e2c42108c209059628f45c8810716b1045608a8a4084132c5c50881071605081e1c083671a76105a102c0fd0f15044e56c832b0212044c55941df98f20de20e7c9a912d5069668c82fe822311ac22f41018c3e21ea070c1eb1a790366088846280ef22f410e4057844239e4122834b002501563d687a304761f1a023caab020a2c1200cc04701b2015400c8c89007a172c1ee805700ee0304361814902960bac33483b7080a0dac1b7815714e609fc37a840b0f3e292a03bc057008e036425c80550032322401e85cb0b72) (ReplayFast.packedGroup 6 0xf63c68879004200f400340479be6066c6c1403d807a199c4398df30eb2315c3ce8818807b011c3338055093600f202ac66701f6149c3638873000a393442587d90b3e14b41968ca710de13ac3dd403d8c0e03ec7dc8d7b0cea1d8c6ae863d0079011e023866701f61c1c33a87630c0e18f44394047808e125c42a40478cce0154420800501f6047c2cf8f35194e011c09587c31e12190a02ac00501f6047c23a884b0cea167c79a8763194e0d7c023c0050c6e37a41d7892b0b3e15cc44e8e571a3a0f8c0fa801f003a1d3c0d486271cf613547418a088043008443c404181f612742f28d7a8043001c244885f10f60084425861f0a450086003848910be008443d800700be1dac338876f0e6614b4020866b0ad20d84023878d00323c3c437861b0b0a139c27c8a6704ca181402a8d6510d101563d58d2100a9017e29680410cd614b4023878d1e1e102c30f80ce808f00142b4836b14ae16542b683af0c76329c2a9878d1dc209e40fa81f70b5a006402f8eb9002605a451c80af0a2a02fc014404181f61274663819e807b1ee479087f8804b05a414981a48043001c244887b10f2217c0fe8854800f00f400384911d1e3d340108563051900860028007092200f47478f4d0c6e0d240a08359004201a40128041008e15d418e837b1e2219840dd4041863e2722012c49102820d641ce80250692199c02088b50162011c21d8dc5027501a6747849102820d641ce8eb5004e00941a486370e7a3c747048e0b199a36cc065865f0cc206bc0348077064232740c583bf08fa2c2a03bc00510560b0423e84d880d300141438040800f21e42488069000e00640d389c310f619ac044811880d300f47478491000e00640d3808f08ca117c1a481410ad60632003c0070f19014e2cb8fce808f0d1c1a44007800a00f408f866b0b4e12441a484cb0ad605041ac8021004a009c1bf839d00a63ccc02382df00ee3a2402683b30252001c2438433018d014e0a0813300a601a426583210c2a0ae4158807780ee282406c824f11de071c43d850b09461c043884141801600441de874480c7047c0318863092e216205ac4a51085010605a80b7001e00941ac403d8082199c01e411b848e03e6102877e808300f40208019034e12444e180f9023604be0448878823701040d3803d092200644e180f910f621e408cc0050c7204046c18759187a315c08c8f411096162c651832312aa1eec184881881f300140d384330032382c78e882b06460c04189861910f214443ac8c3d01f221ea08cc32f019d03e665e8ca3019e162c1998157108d033e65e8f8f0fa9010601e8041092221e4180830b10f6033c3d58607101a0cfc21884f50f95033e1808f1c80831e3443c80cf092221ec6c18759187a010407c8c4b1032212c70583230cb50106067849110f6360c3b186a30eb230f43b086fb1076181c2b2812f0232046c056803f008228bc3dd8313047e2062097c433028221bc3158dfb1bfa212c1b084a50b160e9c32d812f07e905067798cbc819f1e34067887b10aa1874425883b10f2326c7d0413386023c743d540cf8f1a001401e84910c7207b41e48e8910f6033c18f87ab00d3189403440cf800a371421d859507720fac31c85a71c12154c2e085bd05ce033c2518854819f1dec50482a30162176c4a680cf038a33ac4978bbe82571ecc1888856822715bc0f3827712fa14ca031c0630f210226185881880e7091c4a54069825a0652031c49d0946214201ec03d10e5011e15180b7016a0074003843b1b8a01a4094403d807a0a8c2488047011e0a341b2866a808f022401e866b092218e43c68005054604a46f481330cbe06ac0118287016d00f64398491007a124433580470e26124433580470e7e1244044866b008e18e43308063063a01ca031c0050cd6198431484910866393416c873d1e3a14f41b183210c2e044c0cc84de808f02240238191025619ac35c878d00c6050403b831f1aca202a095c089008e064433586610cbe00140b484910c7201cc76a8727063e11f408982170255064633584910c720c740c881bb82821e320c8c66100e5011e2488089008e382c002829302d219ac31c86610cbe3824300847d114e154c790857d09c206440d5878c808f12440448046815b02b43fd4047800a0b5c33586391c16333439e8f1d0cc2197c190811301b201dc504895b11de16bc28d88550ff6363c48582171bae111c22280cb12360ef41dc8377008d044e0028639048a086c23e8f4b154d01ce241830d06f6005c2d78073022506ae4a681291cd6176c49686f283370c2c40b4199921604ae4ad812b00ed05e660083f11531005e002837b061a120c00b85af022504ae2d7851a81131244044812b0546117c1cb81788257022424886390cd606640b4812b035632540cd859f07720c3c204895703760c7c00283b90c723b546e285f11cde0adc26989108377124415184f9000a18e46668f1d1c120c042a9855503760f142ed41bb90e61dd40dd85110f1d06ee3b087230b66160c3be419b8922066c04781e4833712440cc813b8546066c18f87ab09a2065409d812d95fe049c0968b00827704ec43941ab800a145c79e86271d05066e0028ed502d20a8c31c8ccd15b63c84141865f1d060074036812910e61dd409d83ba83330a8c05b80b50032007400680070876)))) (q (q (ReplayFast.packedGroup 6 0xe6408589dd0002024c00f8b09012a016c04c821d096e09b204cc10b015200fc1cc80930002007c5848099021602a401f83990126000400f8b0901e6045c022872d16ae2774038822919e21a646c98df51705007e0a5801e8133042c0b34095821602a401f82290d161a5c678809502ce087204ac0a9007e12e41cc4093815200fc1cc800113ba042c77d80931ca62c2404c868b012a12e410e4099815200fc000839901b60bac00c810b1df6024c7298b0905962d6c4ee802d00e208a402c805b045e287c147809903962d8206dc10b007e02a477d83990002024c7298b0913ba08a40b180f5043a025434584bb04f1025608582cb16b601c4114803f01521a5c6b48cf10e42068a049c03f01523bec06d8399022e01144ee802d00e208a40858093012a0f6c4e08161030609945ad81ef046a366444784430d16031433e821d070211545134265815200fc0858117008a060c4e080db13ba01c411482790d161a1c33e88cd04ca3b0c1c08b8316120874513845518d909e601f89dd00b609b650f8b8084cb036c0388229021600fc05486970cfa233467883810347068c5c1423789e22e0a000c0a9007e277413c803f015228941148117008a0e6408580f3050e058c00c829f05622d5c0008e6716c10006079807104ca08dc0de81ff000209b425d8282850f00fc1cc80f300e2024c04a8e5907b60a7c158823716ae06f40ff800104da0a0e6fa89de84f300fc0548a25045227741cc827902c21e3213cc0a9007e0e640858efb05922c2407382c716b6036c114816300320a7c13c8b61123a072c1bf828f045e3d6c447828d0d16110c235870f08d2087213cc1c3046e223c34586d905a508a601f80a904f22774038822884f3047c054803f021609de1cc80871d3a058c63580e71df62c2416582c916b6174c5124229823e042c054803f07322774114821d096e0bac0a18a1f1612366422a8405109508a6054803f02162774016839904f2047c06280dd84ee2c22062c0a9007e0e6474e8eff01ba042c073801f018a33bc77b8efb001e27041ed81c31ee208a45c18685087a1b6c1ac8dcb0782392c5ab42798886047c05d8d99161109de01f80a9021609dc4ee41a3944e110c63641838732070c0de8efb19da2d5a04cc0a9007e0e6408584b7043a09dc085809916b600b4038803f01a202a40c186990d261a3402c805b045e0fac6e78b57037a364c3788b830706286c5134183821633c40b3c447170102660168071015200fc08b80450732042c04c80d1036e08d41658efb01e609e4447868b0d1e1a24359867d0da61a143968b571c9607fc0b381830346369c136866d06a6183420883a9099d09e6085827782862e020e0ca1314aa0b24524401f8dce007c63541a382ce06dc03a81c10a021b3c35786b30d7a060c27e81a28383070403a82350a0209b2139c297057908a606e838b0cf1012613981e70af608a41128049031e00a2135c23f1911095e04d88c0849f08fc45c4077841e01da094c9fd13c602a409442478b360dc2122c23f1ba501a62a3853f011601a211fc4af096612ac0e740899966022210cc5a70cca082442542178972117a0f2c33703c908361c4875e8123199c106404f8122013a106c6650411082e3338209841221ca0f4c1691d72008201ec57b03d200f2104c87904120a4410587d906160c941728cd90eca37ca105cf7f061d082640c859f1f0a0682103c60f0e310816229818a83271c6c3b785d682432ccc0908bac825304a46248192814b35246cc86290149078e0f184571aad038e1c580e30cf50806156802083fb002c1a5897683f33a240448e7083db054c0a88c7b04a2095c03b40eb81d6114401041e3814a226a098c131034d073e00384bc8263006445c828c8247048c53d8aa5024e2a22091c1cf024604c45c041cf978604f45a8419383262b44531813d155d064e0c98a6902462afa0c9c131024e2982092c15102a60ce4035406380c61e4202eca7d024a017208ac1691da1011e2b78046814f32fc21f8012802f0ca44094007800e122c42f80070cca005c003848f1075005e0038669039e029c00381e3003212bc18c8579051a123c31a887b10e604042bf874d0932212c08a852f067a0a8c0f3840d0b46064c28b801683c7029c3dd887303c6206208ac15302aa0a8c7448b12814f001c0e78019062a3b64334848f1e42029c14183c50229073e0038665039e19a400341cf800e073c245848f107e20d424787871072127407d857f1af619d43b88528839f001c245887b10be1e341d5849d01f6179423b4007895e001a0e3c31d02260c7a002c00504d5015e0028056838b00141b941bb800a09120d7c005164906ae0028aea8353001454241a5800a07e20cfc0050795066e00289cc833300147884195800a1fb20c8c0050419063600286ec831700141444157800a35da0a0c005086904ee0028eb682670014415412b800a39e208cc00507f103660028e74819f001474140cb800a395a063c0050b7502fe0028458814b001405240a1800a37a2047c0051bd502260028dd880ef00141eb4069800a347202fc005014101560028c84808f001463b403d800a154a010c0050c01001e01080070912217a010c8790042015401e828d0cce3dfc023875918ae1f647ec881880ab008401e8019066e0c3c012c6290049) (ReplayFast.packedGroup 6 0x1262f985ff1d72119c23084b70079005600180011ce2006469f8c7b0092005400f40498006054c0008e710036083c744857b137e032c024405f81e62cfa01ec34503f9006e0008e710006367c00d80a10c72046c4a3401b800239c40018d9f00c2006c02f803d0c6e102c4df405f8002018400d8c7b01261004024c217003d00f67448c7b075e39c400c81691b3e15ec0198085007a069420d815f0eb6337c00f88f3014e1464139401b80f200047448e710006024c00d854d00d5006e7388e890af6006400d81e702d200cc0fc808907620a5c03f80ed00be0124013801f0c5606b408a821304b501fe00c829713a60afc0c78d5080f300047388e890a86151403080d900d7057c00c857b009231e4088801e80c3000c79c88f880372b0c12585dc802b3a342054003800239c40198085003600640a6814f1ba63c8400a833d00d6000474480850006006c0a68e710032053c08f857b00ca094c126825113fe07b42ee806100f2089447c82b5031e02bc014837f00fe020c0408b92810702041658ba0810304245f587a117f101fe5988109163501e6000800300360534744814f00d601940f689ff049a094c1178019023e39c40fd8ec700f201fc58d8b3b16722c8c0828385155a1e841598b2680ff006414f807f17322edc5de8b8d070a020c3ae80d501a22e841598ace80ff006414f8a3101a601fc5e48bf307de2fc203fc10500320a7c08f81b70d9a369c5e98bd115aa0e1415987a1179501e65e38bd716422e4c5f18be5037a01fc0698e990d32007c221873680d7000404280330036053473880191ba6053c00a8f2102ee09d449182b3134a0b2c19e82531319006e63380a0800700047388033010a251c0508019029a053c6e98003002b082c09240038002251c050814d16a2053c58480d31ce20064790811f1d120cf42978c4f04a627fc0f68b6114622d6c2ee8b7700c22dec0db80971d32007c34c822c800301ac015801f002a00044a388db1612006c5a88019130a0acc5b280df05722d5c0df8a2300f20a7c08f815d0d4e1aa435586930d6219f41658b5b04a6000c0c58b7f039e117c1c7823705c5000e221862b1c8a317c0018181084101ae00a801b000200ac00c898505662d945b982c905462c22031c499002d006e0008015010e006c015814d16e600ee58480ed05920b345b2809916b500ae0008de701210056000809f130a342404f8f17002a000401d802b00c601ac36881171892059c078834080d7027c00a80011892059c0788c3a80c7027c78b80010da200ec0158c490a7a14dc031806b097a081420140638002027c78b803b005631240b380d501023d14031829c81030fac04f816701361b4400a80010ca6045c14e89bd07f6020422584a7017902065dd810714b100ae00f853d0a7e00ac04f8001130a006415681690a6e1b4404084bd038a100a040c015029e14f429f802b00d70fec66b402b813e00044c280190572060c00a814f02ce035404d811f0da202e4098808b088602f4078806b059600ac063403b813e3c5c3688985002a0004040810b023e00640a782b902ce060c04d80d50172022c0988443017a03c4035802b007600e416580c78346031c210825d023104c60f28130823306fc34a86990d261a14353867f06fe06a421483c11c96057451a40c7818e092205cc09f002a053c0b380010da2045c25e8131031618ac078823d0171045e25e865f0315042e04f809081e3094c05cc2cb0345020604f8f17010202460008c49137a1e32040c09f130a00540008019029e0ae40b3818301aa06fc048809f0002261400c8015029e059c04d82ad02d2047c79786d10262110c05e86990d2602e458a84bd01e20714058800f1e6229fc33f8ddd010102e608c82f11b81027e00a8001010e03b470f401580020a8c04f8015000202e40b3838d0216073416a410b85923c5a040c081146902e6000808701da12e40b1801902d20ab400f80b901af17b42fb8460817303b404381630972033c010862b0172019408b81b0817303b406780210c56117c6f0800f001a3bd41bc409f8002261400d81c1000226140438015039a027c63589cf00320ad46db4015800208440b480b9010e03b40c38d610036025404d821f05560ad463584bb0972047c146810b0886117c06b80bd1bea1a6434989251bc23c046db8e671b66003c1ae81b3002a3b0c3718a5a838306d404a81c1021e0b24602421f830e06d405c8093012a0b2410f8be0830f000405c82110566024c10f818717c1087e0c38b3505962fea05cc21f000202e41518166817302e40a9421f800208444c282b31e2e31240b382c904510846000821f0d860b5c1088f16843f087c0004229800229540838de71761087e07681cb810e087a0d1c23b1725060e5c681071475059e50981071635045e0068de0819f17c4067410b94ba043c6094095812a284a079c2c917fd02560878b30800300041cc80870126036c04a814d144a0b241668efb01e6026407aca3f02162b5a04ac2eb0732021c000809301b6025425d89c081b72ab40858a12812b0e640b180f5043a0e2c09c8256803f0c3c0984001957a288c054803f0732042c0008087003e289404a8b0905920b3477d8b5b01e602666d98c5c812b02a401f80010732024e04381491955007e1cc814d04ed000611480a9007e)) (q (ReplayFast.packedGroup 6 0xa44317810109521fec12280610f75019e6e9801880c3080c40c404180c200640204061801221ea020c85f00821e3202ec0090cd500e643d88690afe128c21684bf00c1009622b8132803b065c13e819c80130074333823f0cca002442582090f1a2064193805d1e8a217a004c01d0cca21e433388730ab20024120885f047e00943c688190072383441d40399fba1d6462b879c804b006443c88730ab2090442f875102d20a540ca828c8013007433288790cce21cc303823f004a212c01c878d0012217c249863d10aa1d647bf8c570fb220640978d00801308fc00e8025109600e43c680090eaa0a32004c01d103208fc3328879004a212c01c878d06721f6432f83230ea2002421c866710e6156431b83050ff607a4219830e8073128424d88551912217a012c01d0cca21e433388730c0e08fc104878d004a3a34626832310be10bc01c405d803a199443c866704121e34217860710e600e631e87590e2a315c40c829101fe38f2012c6650cce08243c68855092e217c00fc23f1e890076332801d0cce007c01c823f02a63334104815518f600941cc401f8072007400f802380ba1e3200fc01d0cce1994705801f1e6e0bec2cf830110e621e4425885f00d60a1200fcccd0072007431b85470cc6178c0f181cf003e008a01cc01d0072019c00e803901ce1ae425d8667047e1994104814900da006469f8f670a8e352c064800f06fa083201cc01d0072006414982f9003a00e400c8d3f02c2199c332820904e200740ac803880db08644244039847e007401c81370f19019e6a48d99014618a476482fe80733334043806d00ce167c01c8f36804b386401286c2806704e409e8a7080570a4c2c3401d803a0cdc11f802b025200cc09e812700022a22019c129000228cc5a8402b866e1e3200ec07b0cce0cd419b8f150056163c11f801d090201bc073823f0109007619b85e900660cd4015858f047e00744e5878c803b01ec72883350056163c19b84b90cc208fc33285e9006617fc31b806f003a020404f80e105f9027e19081bb06ea0212040c691010101ee19a802b0b1e0cdc74e8d510976197c3308667047e18dc0b482930066023c44082c106261c3405283db05d6006c03d809e814b3a446cd80091aaa04aa04fc7750f2d00ae25d865f047e027c19b816900663a746a88637011e220418989b9005601ec3c6409f847e02747a2800101090276073806e808f0274023404f82d20802023c0eb1c31008e066878c80432dcc52a810f18090036333800d0cd2069c333829319d1003614982fd0a7e151c1498021057a18ec00684b50976008a010c4bb0042399c2a382dd03b607ac0fb84b51fca013c011c0071309008625a82930b6e17142df802101de0b0c20f82fd01d2008c0f581f503e205cc68d8d630b1100862df85c50b6e12d414981690c76220415e80e5015e003404f80211b0a011c0b781a907ee117a023c5bf0b8a16dc0118cbf008e346c747845e813f16dc2e285cb1fc900862df85c50b9616dc011802108be3a3c68d850d0022358c758409983ae0e7a048c2bf0586074c07b408b89361274427408987d60de4106406f803212cc25c8163010e01bc77f8e9d07fa02dc040408580321e3442f8a8701f6020e53d81431611020600c82eb0f1a087401f807b027a366455e8a23088600b4062407f89660baa03dc03f00f604d406d407b9446037455e4079841a212a035c78d1096126c42f40699db2373a010c1eb1f3e01a4010866a80d3257403481eb044637e417e833705360a4c6e880231d3a02cc1bd40699a3e350a032c17514f5018e07a8b5a80c318bc30f82e90a51017e0228e9111f1015e02b80751d45015e548807b13e501262db819e807f00044ee403b8bd2033a019c6370149008631d847a803f153c034401b8002287a00bc0ef0e5500560cd8198801b06440d540039a7a06ba000c00d000202844f58001001a028400189bf128e04fc31c863b01f100360008e7100360854763800303f6047c00c8d3f002a024c00b800d0c6e09d44b2897b13360acc0de89a501be102c1178170801b007c0008e710036006400a8003002e34fc6e980331d120304061803b004217fc0068d168077374c2f986290816003404485970cd50086000801b0032005406080c31d1200cc00b82a3007e39c404982151dfa05a408f820f1d8e07ec2bd802108ba07a4154829500ae032c46a816d045600ec63d822f02e20b1c5c9403f9ce2374c0b482151d8e3a242bd8033010a11446e6845703d216a401083b11a1e0aa40cd8029007607742da8d350cd500ee00882551942091c63d4017802a024c00182a30e3d0056000801b00063a2476b8153002a2dcc00f8ec7179e39c40198085088608545f781bd166a026c60e89bf1376056c00c8d3f1ba620a40b4829f023e0c040fd803f02be012400b80210c3218ac006803b01520acc08e8bfb0d421a9406a8765017a1a6c35a8cdd030a05ac3058d0b0e9611bc456403b932e2bb470d8cf117c21a6c35a8da6801b00342ee80b103920b744cb4017888626fc0678d1715da05946788dc919b9005600a800302a60004738801b0032374c10a815f003e3dfc00b82dd039a096433540178002021401980190006054c00d8e711a7e3a2476b801500ca007c0248f7f1d8e0b0443d803b00be005c03180fd1045) (q (ReplayFast.packedGroup 6 0x35c79080e30045007600b82610019005e00b8032801b00740198019130a0ab451b8169001a03240e78047004300040a8401d8066006400680e501da045408680a50a9a0ec41da803b03d212e431582c500810036019800d002f0004515400d8002006414f811f016603b400480a502c2110c0138039003a005c02b8a511536305c5f5800d056a36cc16e8c5d179a06cc23f81ff04f500365b68a51005e2a6c02b8019023e02cc0da817f0042052c04a80d51e361a643468059009608bc608800d0679005e0768019023e02cc0188a2314f62d840168017036a01940e1802104de052c11781ef0046373c05d401796c200641558db3002e3174033804f16b500c600c810f148a27d40188043055636cc00b8c5d00ce28fc027cedf046a1f62021c019023e02cc0da81c31dd609bc010822f046a0cf451f8069017500e64d88947021e234a00ec4bb0032009c0768e670002034c06c8043003a0a4c1578038803b399c0b080a5001200640b482bd013202fc489815909b60074790810a808703c403c40278972000407680a502c2010c027808300320a7c0b4800905720ab415980710c763c8401d81330502076404d814b05e203dc0d980270c56110c08f845f06b603ec1738de1001e025c04480a10b9202f467d86990d1a028c02d807d1545028e51189f514be012c52d40a1961229c459d80b11651026e151815880e301b419e840b004607ec07e89bf153a2fec52a8be1179e011c1bf807111ae306a041c0830031013e121891d01e6317c62d80dd00f5010e00c82b3055a0ae407680a50076110c0048001053e047c46a80a1009e18ac051806d05c23b7c3ec80a700f6052c021827d0361010e46a81ef00862c8c5eb82cb17cd010e021809b03fe27d411a8a3e81372a3411a8bc680871a4400487bf013608d40218bc681372a3c53882cb152d010e018823504622f6c51f8b211312035404d8f1b0d361a5434c86b50d0a1a7c34681850086040c6dd85610d3a064a053c2f11fae08e2051c019053e047c05981fb1e420444089833d08163f5c5e78a9d17de08e403a827a814318ec057409d82c200ca011c33d0045023e6b08066811701fc03340839eb6029a03fc0e3067900e601c81691be2023c15d407380660024041406596ca01945b0402380e612cc011407380e61e34000815880e7047c019c08b015200cc6248eff01ce3a741fe807e806701cc019878c80e702a403980a11bce01fa045c23f00021e340458033847e00ca045c23f015201cc6cc8d490202028c04e8169017e00243c680f1011602d4431407398ce18ec31c878d00e602a43c680c1027e04f409c891701262392060c0a90f1a24ec0a28147121a024c46f40a98f1a02a431d8637067e2412054c0c101521e3400381228203120464488a6818302a43c684ab024502a63c680a9189203043c680a91892001c4de40c1895626f2054c0a1013f08fc1cc406f9096217c43d89f9013d01ae790801e807301ac06080190f1a01bc01c86c3015103060378077847e23e2037c03900d63da401c80190f1a01bc04e807680df00e400c806f126e29dc05080c101da12cc02240c1807201bc0e58a7680df00e400c878d027201bc07380ed14de245405084f680ef04f40a18b00800b23e41cc80770442001200fc009018221ec080801f1095040608b87fa818321ec04f885f020233540604117813e09ac42a8cad0ed619c46ae405d9f860172029c05300b90036006805c822b3fc402e41139f4a0172053c0a700b90446089805c821b0f9402e410b9c4e0172084c2db00b9000e001805c820f2c3402e410599c2017207fca5700b90126024805c81fb09fc02e40fb831a017207cc4f300b903de752805c81e70db402e40f196860172077cfe500b903ae765805c81d3055c02e40e59f060172071c14100b90386213805c81bf04ec02e40dd99c6017202ac05500b9036e289805c81b3171c02e40d38b820172068c59700b9033e2c8805c819b15bc02e40cb8ada0172064c42300b9031e212805c818b173402e40c180321e32025c13d009500ee2fb803a81770a4c15e40b9980a2bb40868b72816f063c113408384d6021a019ca870066020a059c5a700b902c659d825f167102be29d854f044e01b2056c39709dd02a6096812116dd00e601c81e0814f00e40e340a58072068204fc03910f1021e01c81a6810b00e40c4408180721e7a03dc0391389017601c805c80db00e418f406b80720c7201ac0391916085401a89c480cf00e43d5406180720c82020c2a308bd008e0a98022800b371c00240398cd221cc004810110f601ac01c801900ce1e3201cc00910f615fc0308101167a08fc01c8e23060201843c986110ae201ac004887b0afe010431781010ede1db439186d50dae1fec42a87bb0516157400c878d066202ec16882cf037202b4216860f040e0a9c226817d02f6137430984f904d2099c7e58fc901c500e60358041001200643c687fb00722152035c24f00c1010611f8061117209ac02040678afe195442f406180120184334823f1c460c0443d881910e60ca435b857f0ed61dcc36e806680c3002443d8669047e2064434887306521adc25f857f0ede1dac36e806100d6019e3dd8dd300ce1fec75e878c80d710ac7e382ed074a11c47184061801221ec40c866910e61adc3b6857f10d2) (ReplayFast.packedGroup 5 0xd00060334004800b003e3c84000823f11f20e6400a80d1000a014c01980a5004212f406188ed010a09d40958012800b0004001801f1e42002411f801501a2003413a8004800308fc01980a50006007c7908009000e0004007833d0296042c02e84b90976035c22f805301d61c5a007c003003e3c840598009001a000406e840b0172289460e8a9d15da085410d80ab17de2f3c03a81bd097212ec60d8c1907160d3a005c01f047e000c005800f00e6004400480cd000e003447c830104ea03a4037400b8066000c005800702be058400b804d003608fc00c401b819a031c07080fd016d0066052801702c2002c0268001001a0bac008800f00360a64425401782c202940018011001e033406480ff047e3bb401e800100f10056006840b067a1c7a001c015000e0064036807b0c7600746cd808d1d22005c00180df1ca6002c01b80cf0966032c0ef82170149007600a806d00c20a4c003807b0032003401980a51dbe052c0b083170fb2008c259800d07b600fc11a801d0392018a00ec00d1aa20a3c07a81ee8033003404f801500da18ec00380491ce20054030806d006605440e780a508a2009200ac00d00ee001c00f8d6700ce00cc004811f001a05842c385f9002a39c46cd80550782032419e840b017212b40164015803e00cc0068587052a057c0b080071ace019c0528009002a011406884ad1b5e052c049810504c6074408440178c76023407c8002802b003419e8067093d001e2a8854f000e005c00c8015013a003400e806100da0bcc0f8802303ea00542a3853f0066057c01381d509760312013c0e11aa200a408382c101b61912011c8fd0501007600a801d000e0034011823f0089008e0478080803b023469e4015800e003400e801506f639c40aa8032802b007400385470a9e0034036806105e607d40fb80150582008c02881ab006a280407784d7047e1422011c00d013d005600e806d03e2001c00b85510a8e153c29f800d1b5a3c8c0b980150636146c11987d8803b001c00b85510a9e006603580e30012102a003c00d00120074011802703e20bd41a08019005623e40488006804f002400e85510a9e003419e808b03e608fc02f40238aa2153c035807e803b0bc419e81e700d9005e2a885470a9e14fc006823f0e3e02e40198161002a2892006c23f001a005c00e80c91355007600b800d1356005c0768009003a021c01d8019001a023425c80270a9a15141d883af076a07a40018f210546117c01180ad00a5009e00b84b9004d00b66018c07153230045b3838b02f22ca2013c017003a00240438019001a023407682a31b52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20520 : (runProg 6 (evenMask 217) (s20520,get4 s20520 0) p20520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h91 h96 h106 h111 h112 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4457 u32 32) u60 60) u96 96) u124 124)
  have u66 := (R (R (R (R Z4458 u32 32) u60 60) u96 96) u124 124)
  have u3 := (R (R (R (R Z4459 u32 32) u60 60) u96 96) u124 124)
  have u67 := (R (R (R (R Z4460 u32 32) u60 60) u96 96) u124 124)
  have u14 := (R (R (R (R (R Z4835 u32 32) u60 60) u78 78) u96 96) u124 124)
  have u27 := (R (R (R (R (R Z5440 u32 32) u60 60) u91 91) u96 96) u124 124)
  have u42 := (R (R (R (R (R Z5614 u32 32) u60 60) u96 96) u106 106) u124 124)
  have good : Claims4 f s20520 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5370 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1093,Z6738,Z1093,Z1093⟩,⟨Z2022,Z7735,Z2022,Z2022⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z352 4),Z5675,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1229 u96 96),Z6936,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2344 u77 77) u111 111),Z3357⟩,⟨⟨Z619,Z6150,Z619,Z619⟩,⟨Z1500,(R Z7178 u77 77),Z1500,Z1500⟩,Z2672,Z3692⟩,⟨⟨(R Z885 u2 2),Z6402,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u4 Z1825 4),(R (R (R Z7392 u46 46) u77 77) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2809 53),Z4970⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5533,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R Z6774 u77 77),Z1122,Z1122⟩,⟨Z2066,Z7803,Z2066,Z2066⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5808 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,(R Z7018 u46 46),Z1299,Z1299⟩,Z2419,Z3454⟩,⟨⟨Z706,(R Z6218 u46 46),Z706,Z706⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7223 u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R Z2718 u124 124),Z3756⟩,⟨⟨(R u27 Z935 27),Z6514,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1863 68),(R Z7440 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2847 117),Z5042⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5599 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1155,Z6819,Z1155,Z1155⟩,(R (R u42 Z2161 42) u46 46),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z526,Z5978,Z526,Z526⟩,⟨Z1338,(R Z7066 u77 77),Z1338,Z1338⟩,(R u57 (R u53 Z2518 53) 57),Z3527⟩,⟨⟨Z722,(R Z6270 u77 77),Z722,Z722⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7290 u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2742 117),Z3823⟩,⟨⟨(R u4 Z986 4),(R Z6590 u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z7477,Z1924,Z1924⟩,(R u128 Z2900 128),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨Z322,(R (R Z5630 u32 32) u96 96),Z322,Z322⟩,⟨Z1180,(R Z6885 u77 77),Z1180,Z1180⟩,(R Z2238 u111 111),(R u128 Z3246 128)⟩,⟨⟨(R u4 Z564 4),Z6042,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z7128,Z1447,Z1447⟩,Z2610,Z3594⟩,⟨⟨(R u112 Z793 112),Z6330,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1765,(R (R Z7339 u46 46) u77 77),Z1765,Z1765⟩,(R u53 Z2759 53),Z3877⟩,⟨⟨(R u53 Z1027 53),(R Z6674 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,(R Z7601 u46 46),Z1972,Z1972⟩,(R u57 Z2929 57),Z5250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5409 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z6745 u111 111),Z1105,Z1105⟩,⟨(R Z2027 u111 111),Z7743,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5722 u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R Z6942 u46 46),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u112 Z2376 112),Z3384⟩,⟨⟨(R u14 Z655 14),Z6162,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1509,(R (R Z7184 u46 46) u77 77),Z1509,Z1509⟩,(R Z2691 u60 60),Z3715⟩,⟨⟨Z895,(R Z6433 u46 46),Z895,Z895⟩,⟨(R u4 Z1834 4),Z7399,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2819 53),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5564,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1126,Z6780,Z1126,Z1126⟩,⟨Z2079,(R Z7813 u46 46),Z2079,Z2079⟩,(R u121 Z3037 121)⟩,⟨⟨Z440,(R (R Z5825 u60 60) u124 124),Z440,Z440⟩,⟨Z1315,Z7043,Z1315,Z1315⟩,(R u112 Z2491 112),Z3470⟩,⟨⟨Z710,(R Z6234 u77 77),Z710,Z710⟩,⟨(R u27 Z1566 27),Z7249,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u53 Z2725 53),Z3780⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6538,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u53 Z1877 53),Z7448,(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2865,Z5080⟩⟩,⟨⟨⟨Z270,(R (R Z5604 u32 32) u96 96),Z270,Z270⟩,⟨Z1160,(R Z6835 u46 46),Z1160,Z1160⟩,Z2198,(R u128 Z3197 128)⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z5994,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u27 Z1347 27),Z7072,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u121 (R u117 Z2551 117) 121),Z3540⟩,⟨⟨Z736,(R (R Z6282 u77 77) u111 111),Z736,Z736⟩,⟨(R u65 Z1694 65),(R Z7297 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2747 117),Z3835⟩,⟨⟨(R u68 Z999 68),Z6610,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1949 u46 46),(R Z7508 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2904,Z5194⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R (R (R Z5640 u32 32) u60 60) u96 96) u124 124),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1198,(R Z6898 u111 111),Z1198,Z1198⟩,(R (R Z2267 u48 48) u60 60),(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u68 Z580 68),(R Z6086 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,(R Z7134 u111 111),Z1471,Z1471⟩,Z2635,Z3620⟩,⟨⟨(R u1 Z817 1),(R Z6340 u111 111),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u3 3),(R Z7356 u77 77),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2763 53),Z3881⟩,⟨⟨(R u117 Z1056 117),(R (R Z6690 u46 46) u111 111),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,Z7641,Z1976,Z1976⟩,(R u121 Z2933 121),(R (R Z5289 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5512 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,Z6755,Z1113,Z1113⟩,⟨Z2042,(R Z7755 u46 46),Z2042,Z2042⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5740 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6972,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R Z2399 u78 78) u106 106),Z3390⟩,⟨⟨(R u14 Z663 14),Z6178,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u14 Z1520 14),Z7189,(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2698,Z3729⟩,⟨⟨Z905,Z6442,Z905,Z905⟩,⟨(R u68 Z1848 68),Z7414,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2833 117),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5587 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,Z6787,Z1132,Z1132⟩,⟨(R u57 Z2095 57),(R (R Z7837 u46 46) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z5860 u60 60) u124 124),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1325,(R Z7055 u77 77),Z1325,Z1325⟩,(R u112 Z2495 112),Z3489⟩,⟨⟨Z714,(R Z6246 u77 77),Z714,Z714⟩,⟨(R u27 Z1572 27),(R Z7253 u46 46),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u53 Z2732 53),Z3787⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6556 u46 46),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 Z1903 117),(R Z7457 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2880 u64 64),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z5617 u32 32) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1169,(R Z6844 u46 46),Z1169,Z1169⟩,Z2219,Z3209⟩,⟨⟨(R u4 Z548 4),(R Z6014 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1367 27),(R Z7079 u111 111),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2585,Z3548⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z6298,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1712,(R (R Z7303 u46 46) u77 77),Z1712,Z1712⟩,(R u117 Z2751 117),Z3854⟩,⟨⟨(R u68 Z1008 68),Z6630,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,(R Z7542 u46 46),Z1961,Z1961⟩,(R u57 Z2916 57),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5645 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R Z6913 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2313,Z3331⟩,⟨⟨(R u68 Z587 68),Z6110,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,(R Z7154 u46 46),Z1475,Z1475⟩,Z2649,Z3649⟩,⟨⟨(R u65 Z845 65),Z6358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R Z7360 u77 77),Z1803,Z1803⟩,(R u117 Z2784 117),Z3885⟩,⟨⟨(R u117 Z1064 117),Z6716,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1986,(R Z7663 u46 46),Z1986,Z1986⟩,(R u121 Z2937 121),(R (R Z5327 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z5518 u32 32) u60 60) u96 96) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,(R Z6767 u77 77),Z1118,Z1118⟩,⟨(R Z2056 u48 48),(R Z7783 u46 46),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2999⟩,⟨⟨(R u1 Z389 1),(R (R Z5793 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6992,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2415,Z3427⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z6202,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1544,Z7196,Z1544,Z1544⟩,(R Z2714 u124 124),Z3737⟩,⟨⟨(R Z914 u66 66),(R Z6478 u46 46),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1857 68),(R Z7430 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2843 117),(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5594 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,Z6791,Z1146,Z1146⟩,⟨(R u121 Z2126 121),(R (R Z7849 u46 46) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z493,Z5962,Z493,Z493⟩,⟨Z1331,(R Z7062 u77 77),Z1331,Z1331⟩,(R u128 (R u112 Z2499 112) 128),Z3498⟩,⟨⟨Z718,(R Z6258 u77 77),Z718,Z718⟩,⟨Z1599,(R Z7268 u46 46),Z1599,Z1599⟩,(R u117 Z2738 117),Z3800⟩,⟨⟨(R u4 Z978 4),Z6578,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),Z7468,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u128 Z2894 128),(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z5624 u32 32) u96 96),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1176,(R Z6865 u46 46),Z1176,Z1176⟩,Z2230,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z557 4),Z6030,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z7108,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2605,Z3583⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z6316,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z7323 u77 77),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u53 Z2755 53),Z3873⟩,⟨⟨(R u68 Z1015 68),Z6654,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z7576,Z1968,Z1968⟩,(R u57 Z2922 57),(R (R (R (R Z5244 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R (R (R Z5650 u32 32) u60 60) u96 96) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1215,(R Z6923 u77 77),Z1215,Z1215⟩,(R Z2320 u46 46),Z3351⟩,⟨⟨(R u14 Z602 14),Z6130,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1496 u77 77),(R Z7168 u46 46),(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2666,Z3677⟩,⟨⟨Z859,(R Z6386 u46 46),Z859,Z859⟩,⟨(R Z1814 u67 67),(R (R Z7379 u46 46) u77 77),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2788 117),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨Z1070,Z6733,Z1070,Z1070⟩,⟨Z2007,(R Z7693 u46 46),Z2007,Z2007⟩,(R u121 Z2941 121),(R (R Z5348 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5387 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1100,Z6742,Z1100,Z1100⟩,⟨(R Z2024 u111 111),Z7736,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2946⟩,⟨⟨(R u4 Z353 4),(R (R Z5695 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1230 u96 96),Z6937,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R Z2345 u77 77) u111 111),Z3359⟩,⟨⟨Z625,(R Z6154 u46 46),Z625,Z625⟩,⟨(R u14 Z1506 14),(R Z7179 u77 77),(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2678,Z3694⟩,⟨⟨(R Z887 u2 2),Z6406,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u4 Z1827 4),(R (R Z7393 u46 46) u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2810 53),(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5539 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R Z6775 u46 46) u77 77),Z1123,Z1123⟩,⟨(R u112 Z2070 112),Z7806,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5811 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R Z7023 u46 46),Z1300,Z1300⟩,Z2420,Z3456⟩,⟨⟨Z707,(R Z6220 u46 46),Z707,Z707⟩,⟨Z1553,(R Z7234 u46 46),Z1553,Z1553⟩,(R u53 Z2721 53),Z3757⟩,⟨⟨(R Z940 u3 3),(R Z6518 u46 46),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u68 Z1864 68),Z7444,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2848 117),(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5600 u32 32) u96 96),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1156,Z6823,Z1156,Z1156⟩,Z2189,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z532,Z5981,Z532,Z532⟩,⟨Z1339,Z7069,Z1339,Z1339⟩,(R u121 (R u117 Z2538 117) 121),Z3530⟩,⟨⟨Z723,(R Z6274 u77 77),Z723,Z723⟩,⟨(R u1 Z1663 1),(R Z7294 u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2743 117),Z3829⟩,⟨⟨(R u4 Z987 4),(R Z6592 u111 111),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R (R Z7483 u46 46) u111 111),Z1937,Z1937⟩,Z2901,Z5159⟩⟩,⟨⟨⟨Z323,(R (R Z5631 u32 32) u96 96),Z323,Z323⟩,⟨Z1181,Z6886,Z1181,Z1181⟩,Z2239,(R Z3263 u111 111)⟩,⟨⟨(R u4 Z566 4),Z6054,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z7131,Z1450,Z1450⟩,Z2611,Z3595⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6334 u46 46),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,(R (R Z7340 u77 77) u111 111),Z1782,Z1782⟩,(R u53 Z2760 53),Z3878⟩,⟨⟨(R u53 Z1032 53),(R Z6678 u111 111),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R Z7608 u46 46),Z1973,Z1973⟩,(R u121 Z2930 121),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5412 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z6746,Z1107,Z1107⟩,⟨(R Z2028 u111 111),(R Z7744 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z367 68),Z5723,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6943 u111 111),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u112 Z2377 112),Z3385⟩,⟨⟨(R u14 Z657 14),(R Z6170 u77 77),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u14 Z1510 14),(R (R Z7185 u77 77) u111 111),(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R Z2692 u60 60),Z3719⟩,⟨⟨Z897,(R Z6434 u46 46),Z897,Z897⟩,⟨(R u4 Z1836 4),Z7405,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2820 53),(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z5572,Z175,Z175⟩,⟨Z1127,Z6781,Z1127,Z1127⟩,⟨Z2083,(R Z7819 u46 46),Z2083,Z2083⟩,(R u121 Z3039 121)⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R (R Z5829 u60 60) u124 124),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1317,Z7046,Z1317,Z1317⟩,(R u128 (R u112 Z2492 112) 128),Z3471⟩,⟨⟨Z711,(R Z6236 u77 77),Z711,Z711⟩,⟨Z1568,Z7250,Z1568,Z1568⟩,(R u53 Z2726 53),Z3782⟩,⟨⟨(R Z966 u67 67),Z6546,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u53 Z1879 53),(R Z7449 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2869,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R (R (R Z5605 u32 32) u60 60) u96 96) u124 124),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1161,Z6839,Z1161,Z1161⟩,Z2207,(R u128 Z3198 128)⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z6002,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u27 Z1349 27),Z7076,(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2560,Z3545⟩,⟨⟨Z737,(R (R Z6284 u77 77) u111 111),Z737,Z737⟩,⟨(R u65 Z1698 65),(R Z7298 u77 77),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2748 117),Z3837⟩,⟨⟨(R u68 Z1002 68),(R Z6614 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R Z7518 u46 46),Z1954,Z1954⟩,(R u128 Z2905 128),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z5641 u32 32) u96 96),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R Z1203 u32 32),(R Z6901 u77 77),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u112 Z2273 112),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩,⟨⟨(R u68 Z581 68),(R Z6090 u111 111),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z7135,Z1472,Z1472⟩,Z2639,Z3644⟩,⟨⟨(R u1 Z819 1),Z6342,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1796,(R Z7357 u77 77),Z1796,Z1796⟩,(R u117 Z2780 117),Z3882⟩,⟨⟨(R u117 Z1058 117),(R (R Z6692 u46 46) u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,(R Z7648 u46 46),Z1977,Z1977⟩,(R u121 Z2934 121),(R (R Z5300 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5513 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1114,(R Z6760 u46 46),Z1114,Z1114⟩,⟨(R Z2052 u48 48),(R Z7759 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z377 68),Z5743,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),Z6976,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2412,Z3422⟩,⟨⟨(R u14 Z664 14),Z6182,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1531,Z7190,Z1531,Z1531⟩,Z2704,Z3732⟩,⟨⟨Z908,Z6450,Z908,Z908⟩,⟨(R u68 Z1851 68),(R Z7419 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2834 117),Z4993⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5589 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,Z6788,Z1134,Z1134⟩,⟨(R u121 Z2121 121),(R Z7838 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z5866 u60 60) u124 124),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1326,(R Z7056 u77 77),Z1326,Z1326⟩,(R u128 (R u112 Z2496 112) 128),Z3491⟩,⟨⟨Z715,(R Z6250 u77 77),Z715,Z715⟩,⟨Z1593,(R Z7254 u111 111),Z1593,Z1593⟩,(R u53 Z2735 53),Z3789⟩,⟨⟨Z970,(R Z6558 u111 111),Z970,Z970⟩,⟨(R u117 Z1905 117),(R Z7458 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2881 u64 64),(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z5621 u32 32) u96 96),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1172,(R Z6845 u111 111),Z1172,Z1172⟩,Z2223,Z3211⟩,⟨⟨(R u4 Z551 4),(R Z6016 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z7080,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2599,Z3550⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z6302,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1724,(R (R Z7304 u77 77) u111 111),Z1724,Z1724⟩,(R u117 Z2752 117),Z3861⟩,⟨⟨(R u68 Z1010 68),Z6634,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,(R Z7553 u46 46),Z1963,Z1963⟩,(R u57 Z2917 57),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R (R (R Z5647 u32 32) u60 60) u96 96) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1209,(R Z6914 u111 111),Z1209,Z1209⟩,(R Z2316 u46 46),Z3333⟩,⟨⟨(R u68 Z589 68),Z6114,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1478,(R Z7159 u46 46),Z1478,Z1478⟩,Z2660,Z3651⟩,⟨⟨(R u65 Z849 65),Z6362,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R Z7366 u46 46) u77 77),Z1805,Z1805⟩,(R u117 Z2785 117),Z3886⟩,⟨⟨(R u117 Z1065 117),Z6721,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1995,(R Z7674 u46 46),Z1995,Z1995⟩,(R u121 Z2938 121),(R (R Z5341 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5519 u32 32) u96 96),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1119,(R Z6768 u77 77),Z1119,Z1119⟩,⟨(R u112 Z2058 112),(R Z7787 u46 46),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z398 1),Z5794,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z6997 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2416,Z3428⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z6206,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7198 u46 46),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2715,Z3738⟩,⟨⟨(R Z915 u66 66),(R Z6480 u46 46),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u68 Z1859 68),(R Z7431 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2844 117),Z5021⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R (R Z5595 u32 32) u60 60) u96 96) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z6802 u46 46),Z1151,Z1151⟩,(R u121 Z2128 121),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u27 Z512 27),(R Z5966 u77 77),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1335,(R Z7063 u77 77),Z1335,Z1335⟩,(R u128 (R u112 Z2500 112) 128),Z3500⟩,⟨⟨Z719,(R Z6260 u77 77),Z719,Z719⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7279 u46 46),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u117 Z2739 117),Z3801⟩,⟨⟨(R u4 Z980 4),(R Z6585 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R Z7470 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2895,(R (R (R (R Z5124 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z5626 u32 32) u96 96),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1177,(R Z6870 u46 46),Z1177,Z1177⟩,Z2235,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z560 4),Z6034,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7114 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2607,Z3589⟩,⟨⟨Z758,Z6318,Z758,Z758⟩,⟨(R Z1761 u66 66),(R (R Z7328 u46 46) u77 77),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2756 53),Z3874⟩,⟨⟨(R u68 Z1016 68),(R Z6658 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R Z7584 u46 46),Z1969,Z1969⟩,(R u57 Z2926 57),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R (R (R Z5651 u32 32) u60 60) u96 96) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,(R (R Z6928 u46 46) u77 77),Z1218,Z1218⟩,Z2321,Z3352⟩,⟨⟨(R u14 Z603 14),Z6138,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1497 u77 77),(R Z7173 u77 77),(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2667,Z3684⟩,⟨⟨Z864,(R Z6388 u46 46),Z864,Z864⟩,⟨(R Z1815 u67 67),(R (R Z7384 u46 46) u77 77),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2789 117),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z1076,Z6735,Z1076,Z1076⟩,⟨Z2010,(R Z7701 u46 46),Z2010,Z2010⟩,(R u121 Z2942 121),(R (R (R (R Z5349 u32 32) u60 60) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5394 u60 60) u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1101,Z6743,Z1101,Z1101⟩,⟨(R Z2025 u111 111),(R Z7737 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5699 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),Z6939,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2346 u77 77),Z3373⟩,⟨⟨(R u14 Z653 14),(R Z6156 u46 46),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1507,(R Z7181 u77 77),Z1507,Z1507⟩,Z2679,Z3696⟩,⟨⟨(R Z890 u2 2),Z6418,(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u4 Z1831 4),(R (R Z7395 u77 77) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2817 53),Z4977⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5556 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z6776 u77 77) u111 111),Z1124,Z1124⟩,⟨(R u112 Z2073 112),Z7810,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5815 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z7031 u46 46) u111 111),Z1302,Z1302⟩,Z2421,Z3458⟩,⟨⟨Z708,(R Z6222 u111 111),Z708,Z708⟩,⟨(R u27 Z1564 27),(R Z7235 u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u53 Z2722 53),Z3763⟩,⟨⟨Z944,(R Z6520 u46 46),Z944,Z944⟩,⟨Z1871,Z7445,Z1871,Z1871⟩,Z2857,(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨Z257,(R (R Z5602 u32 32) u96 96),Z257,Z257⟩,⟨Z1157,(R Z6825 u46 46),Z1157,Z1157⟩,Z2194,(R Z3183 u46 46)⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5982,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1340,Z7070,Z1340,Z1340⟩,(R u121 (R u117 Z2544 117) 121),Z3531⟩,⟨⟨Z724,(R (R Z6278 u46 46) u77 77),Z724,Z724⟩,⟨(R u65 Z1689 65),(R Z7295 u77 77),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2744 117),Z3830⟩,⟨⟨(R u4 Z989 4),Z6602,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1945 u46 46),(R Z7486 u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u128 Z2902 128),Z5179⟩⟩,⟨⟨⟨Z327,(R (R Z5638 u32 32) u96 96),Z327,Z327⟩,⟨Z1182,Z6891,Z1182,Z1182⟩,(R Z2240 u111 111),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u68 Z574 68),Z6068,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z7132,Z1469,Z1469⟩,Z2623,Z3596⟩,⟨⟨Z811,(R Z6336 u46 46),Z811,Z811⟩,⟨(R Z1787 u3 3),(R (R Z7349 u46 46) u77 77),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2761 53),Z3879⟩,⟨⟨(R u53 Z1038 53),Z6682,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z7619 u46 46),Z1974,Z1974⟩,(R u121 Z2931 121),(R (R Z5265 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5509 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z6751,Z1108,Z1108⟩,⟨(R Z2029 u111 111),(R Z7745 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5729 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z6955 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2382,Z3386⟩,⟨⟨(R u14 Z658 14),(R Z6172 u77 77),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1517 14),(R Z7186 u77 77),(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2693,Z3725⟩,⟨⟨Z899,(R Z6436 u46 46),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z7407 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2821 53),(R (R (R (R Z4988 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5574 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,Z6782,Z1128,Z1128⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7827 u46 46) u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R (R Z5835 u60 60) u124 124),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1320,(R Z7049 u46 46),Z1320,Z1320⟩,(R u112 Z2493 112),Z3472⟩,⟨⟨Z712,(R Z6238 u77 77),Z712,Z712⟩,⟨(R u27 Z1570 27),Z7251,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u53 Z2728 53),Z3784⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6550,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u53 Z1885 53),(R Z7450 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2871,(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z5606 u32 32) u96 96),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1163,Z6842,Z1163,Z1163⟩,Z2212,(R u128 Z3199 128)⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6006,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u27 Z1358 27),Z7077,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2576,Z3546⟩,⟨⟨Z739,(R Z6286 u77 77),Z739,Z739⟩,⟨(R u65 Z1700 65),(R Z7301 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2749 117),Z3839⟩,⟨⟨(R u68 Z1004 68),(R Z6618 u111 111),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,(R Z7527 u46 46),Z1957,Z1957⟩,Z2908,(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z5642 u32 32) u96 96),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1205,Z6902,Z1205,Z1205⟩,(R u112 Z2275 112),Z3319⟩,⟨⟨(R u68 Z583 68),Z6102,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,(R Z7141 u46 46),Z1473,Z1473⟩,Z2645,Z3645⟩,⟨⟨(R u65 Z840 65),Z6350,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R (R Z7358 u46 46) u77 77),Z1799,Z1799⟩,(R u117 Z2782 117),Z3883⟩,⟨⟨(R u117 Z1059 117),(R Z6694 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1982,(R Z7649 u111 111),Z1982,Z1982⟩,(R u121 Z2935 121),Z5303⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5516 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,(R Z6764 u77 77),Z1116,Z1116⟩,⟨Z2053,(R Z7760 u111 111),Z2053,Z2053⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z5744 u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R Z6978 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2413,Z3424⟩,⟨⟨(R u14 Z666 14),Z6196,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1533,Z7192,Z1533,Z1533⟩,Z2705,Z3733⟩,⟨⟨(R Z911 u66 66),Z6454,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1853 68),Z7424,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2835 117),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5590 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z6789 u46 46),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R (R Z7843 u46 46) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z5954,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1328,(R Z7057 u77 77),Z1328,Z1328⟩,(R u128 (R u112 Z2497 112) 128),Z3495⟩,⟨⟨Z716,(R Z6254 u77 77),Z716,Z716⟩,⟨Z1594,(R Z7261 u46 46),Z1594,Z1594⟩,(R u53 Z2736 53),Z3797⟩,⟨⟨(R u4 Z973 4),(R Z6560 u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z7462,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u128 Z2890 128),(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,(R (R (R (R Z5622 u32 32) u60 60) u96 96) u124 124),Z281,Z281⟩,⟨Z1174,(R Z6852 u46 46),Z1174,Z1174⟩,Z2224,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z6018 u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7091 u46 46),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2600,Z3566⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z6306,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u42 Z1729 42),(R Z7305 u77 77),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2753,Z3866⟩,⟨⟨(R u68 Z1012 68),(R Z6638 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z7567,Z1965,Z1965⟩,(R u57 Z2920 57),(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5648 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R Z6917 u77 77),Z1211,Z1211⟩,(R Z2318 u46 46),Z3337⟩,⟨⟨(R u68 Z590 68),Z6118,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R Z7163 u46 46),Z1484,Z1484⟩,Z2661,Z3674⟩,⟨⟨(R u65 Z851 65),Z6366,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z7367 u77 77) u111 111),Z1808,Z1808⟩,(R u117 Z2786 117),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R Z6727 u46 46),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R (R Z7682 u46 46) u111 111),Z2003,Z2003⟩,(R u121 Z2939 121),(R (R Z5343 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z5520 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R Z6769 u77 77),Z1120,Z1120⟩,⟨Z2059,(R (R Z7791 u46 46) u111 111),Z2059,Z2059⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z415 65),Z5802,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R Z7005 u46 46),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2417,Z3430⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z6210,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7199 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R Z2716 u124 124),Z3739⟩,⟨⟨(R Z916 u66 66),Z6486,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1860 68),Z7438,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2845 117),Z5023⟩⟩,⟨⟨⟨(R Z225 u77 77),(R (R Z5596 u32 32) u96 96),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1153,Z6809,Z1153,Z1153⟩,(R u42 Z2151 42),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z515 u3 3),Z5970,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1336,(R (R Z7064 u46 46) u77 77),Z1336,Z1336⟩,(R u112 (R Z2502 u111 111) 112),Z3501⟩,⟨⟨Z720,(R Z6262 u77 77),Z720,Z720⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7280 u111 111),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u117 Z2740 117),Z3806⟩,⟨⟨(R u4 Z982 4),(R Z6586 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R Z7475 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u128 Z2896 128),(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z306 u3 3),(R (R Z5628 u32 32) u96 96),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨Z1178,(R Z6874 u46 46),Z1178,Z1178⟩,(R Z2236 u111 111),Z3237⟩,⟨⟨(R u4 Z561 4),(R Z6038 u77 77),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z7123,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2608,Z3591⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6322,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7333 u77 77),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u53 Z2757 53),Z3875⟩,⟨⟨Z1018,(R Z6662 u111 111),Z1018,Z1018⟩,⟨Z1970,Z7586,Z1970,Z1970⟩,(R u57 Z2927 57),(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5652 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1221,(R (R Z6929 u77 77) u111 111),Z1221,Z1221⟩,Z2326,Z3353⟩,⟨⟨(R u14 Z609 14),Z6142,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1498 u77 77),(R Z7175 u77 77),(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2669,Z3689⟩,⟨⟨Z869,(R Z6390 u111 111),Z869,Z869⟩,⟨(R Z1817 u67 67),(R (R Z7385 u77 77) u111 111),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2805,(R (R Z4934 u60 60) u124 124)⟩,⟨⟨Z1082,Z6736,Z1082,Z1082⟩,⟨Z2013,(R Z7723 u46 46),Z2013,Z2013⟩,(R u121 Z2943 121),(R (R Z5350 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5405 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,(R Z6744 u46 46),Z1104,Z1104⟩,⟨Z2026,(R Z7738 u111 111),Z2026,Z2026⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5706 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),Z6940,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R Z2347 u77 77) u111 111),Z3382⟩,⟨⟨(R u14 Z654 14),(R Z6158 u111 111),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u14 Z1508 14),(R Z7182 u77 77),(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R Z2690 u60 60),Z3710⟩,⟨⟨Z894,Z6426,Z894,Z894⟩,⟨(R u4 Z1833 4),Z7398,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2818 53),(R (R Z4979 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5560,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R Z6777 u77 77),Z1125,Z1125⟩,⟨(R u112 Z2076 112),(R (R Z7812 u46 46) u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z436 u77 77),Z5823,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1313,Z7038,Z1313,Z1313⟩,(R Z2426 u48 48),Z3469⟩,⟨⟨Z709,Z6226,Z709,Z709⟩,⟨(R u27 Z1565 27),(R Z7244 u46 46),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u53 Z2724 53),Z3778⟩,⟨⟨Z956,Z6526,Z956,Z956⟩,⟨(R u53 Z1874 53),Z7447,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2859,Z5079⟩⟩,⟨⟨⟨Z264,(R (R Z5603 u32 32) u96 96),Z264,Z264⟩,⟨Z1158,(R Z6826 u111 111),Z1158,Z1158⟩,Z2196,(R u128 Z3196 128)⟩,⟨⟨(R Z541 u67 67),Z5990,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u27 Z1346 27),Z7071,(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u121 (R u117 Z2550 117) 121),Z3538⟩,⟨⟨Z725,(R (R Z6280 u46 46) u77 77),Z725,Z725⟩,⟨(R u65 Z1692 65),(R Z7296 u77 77),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2745 117),Z3833⟩,⟨⟨(R u4 Z990 4),Z6606,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1948 u46 46),(R Z7497 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u128 Z2903 128),(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z5639 u32 32) u96 96),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1186,(R Z6897 u46 46),Z1186,Z1186⟩,(R Z2241 u111 111),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u68 Z577 68),Z6078,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,(R Z7133 u46 46),Z1470,Z1470⟩,Z2634,Z3613⟩,⟨⟨(R u1 Z814 1),(R Z6338 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u3 3),(R Z7353 u77 77),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2762 53),Z3880⟩,⟨⟨(R u117 Z1053 117),(R (R Z6689 u46 46) u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,(R Z7639 u46 46),Z1975,Z1975⟩,(R u121 Z2932 121),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5510 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z6754,Z1110,Z1110⟩,⟨Z2033,Z7746,Z2033,Z2033⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u68 Z372 68),Z5730,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1244 57),(R Z6967 u46 46),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u112 Z2388 112),Z3388⟩,⟨⟨(R u14 Z660 14),Z6174,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1519 14),Z7188,(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2696,Z3727⟩,⟨⟨Z901,(R Z6438 u111 111),Z901,Z901⟩,⟨(R u4 Z1838 4),Z7411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2822 53),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5585 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,Z6783,Z1129,Z1129⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7835,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z469,(R (R Z5836 u60 60) u124 124),Z469,Z469⟩,⟨Z1322,(R Z7053 u77 77),Z1322,Z1322⟩,(R u128 (R u112 Z2494 112) 128),Z3488⟩,⟨⟨Z713,(R Z6242 u77 77),Z713,Z713⟩,⟨(R u27 Z1571 27),Z7252,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u53 Z2729 53),Z3786⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z6554 u46 46),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u117 Z1900 117),Z7451,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2878,(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5607 u32 32) u96 96),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1164,Z6843,Z1164,Z1164⟩,Z2217,(R u128 Z3200 128)⟩,⟨⟨Z546,Z6010,Z546,Z546⟩,⟨(R u27 Z1364 27),(R Z7078 u46 46),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2581,Z3547⟩,⟨⟨Z748,Z6294,Z748,Z748⟩,⟨Z1706,(R Z7302 u77 77),Z1706,Z1706⟩,(R u117 Z2750 117),Z3841⟩,⟨⟨(R u68 Z1006 68),Z6622,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,(R Z7535 u46 46),Z1959,Z1959⟩,(R u57 Z2914 57),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,(R (R (R (R Z5644 u32 32) u60 60) u96 96) u124 124),Z334,Z334⟩,⟨(R Z1207 u32 32),Z6907,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2308,Z3327⟩,⟨⟨(R u68 Z586 68),(R Z6106 u77 77),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,(R Z7148 u46 46),Z1474,Z1474⟩,Z2647,Z3647⟩,⟨⟨(R u65 Z843 65),Z6354,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,(R (R Z7359 u77 77) u111 111),Z1802,Z1802⟩,(R u117 Z2783 117),Z3884⟩,⟨⟨(R u117 Z1062 117),(R Z6702 u111 111),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,(R Z7656 u46 46),Z1984,Z1984⟩,(R u121 Z2936 121),(R (R Z5311 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5517 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1117,(R Z6766 u77 77),Z1117,Z1117⟩,⟨(R Z2055 u48 48),(R (R Z7763 u46 46) u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z387,(R (R Z5751 u60 60) u124 124),Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z6988 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2414,Z3425⟩,⟨⟨(R u14 Z669 14),Z6200,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1535,Z7193,Z1535,Z1535⟩,(R Z2713 u124 124),Z3735⟩,⟨⟨(R Z913 u66 66),Z6470,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1854 68),Z7428,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2836 117),Z5008⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5593 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R Z6790 u111 111),Z1137,Z1137⟩,⟨(R u121 Z2125 121),(R Z7844 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z5958,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1330,(R Z7058 u77 77),Z1330,Z1330⟩,(R u112 Z2498 112),Z3496⟩,⟨⟨Z717,(R Z6256 u77 77),Z717,Z717⟩,⟨Z1595,(R Z7262 u111 111),Z1595,Z1595⟩,(R u117 Z2737 117),Z3799⟩,⟨⟨(R u4 Z976 4),Z6562,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R Z7464 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u128 Z2893 128),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,(R (R Z5623 u32 32) u96 96),Z291,Z291⟩,⟨Z1175,(R Z6859 u46 46),Z1175,Z1175⟩,Z2225,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z555 4),Z6022,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z7103 u46 46),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2602,Z3575⟩,⟨⟨(R Z756 u111 111),Z6310,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1744,(R (R Z7316 u46 46) u77 77),Z1744,Z1744⟩,(R u53 Z2754 53),Z3868⟩,⟨⟨(R u68 Z1013 68),(R Z6642 u111 111),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,(R Z7574 u46 46),Z1966,Z1966⟩,(R u57 Z2921 57),(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5649 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1212,(R Z6922 u77 77),Z1212,Z1212⟩,(R Z2319 u46 46),Z3341⟩,⟨⟨(R u68 Z592 68),Z6122,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,(R (R Z7167 u46 46) u111 111),Z1495,Z1495⟩,Z2665,Z3675⟩,⟨⟨(R u65 Z854 65),Z6374,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u67 67),(R (R Z7373 u46 46) u77 77),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2787 117),Z4912⟩,⟨⟨(R u117 Z1069 117),(R Z6732 u77 77),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R Z7683 u46 46),Z2004,Z2004⟩,(R u121 Z2940 121),(R (R Z5344 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z5524,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R Z6773 u77 77),Z1121,Z1121⟩,⟨(R u112 Z2064 112),(R Z7799 u46 46),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5804 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z7006 u111 111),Z1288,Z1288⟩,Z2418,Z3443⟩,⟨⟨Z705,Z6214,Z705,Z705⟩,⟨(R (R Z1550 u78 78) u96 96),Z7200,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R Z2717 u124 124),Z3741⟩,⟨⟨Z917,Z6494,Z917,Z917⟩,⟨(R u68 Z1862 68),Z7439,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2846 117),Z5030⟩⟩,⟨⟨⟨Z228,(R (R Z5597 u32 32) u96 96),Z228,Z228⟩,⟨Z1154,(R Z6814 u46 46),Z1154,Z1154⟩,(R (R u42 Z2157 42) u46 46),(R Z3180 u64 64)⟩,⟨⟨Z523,Z5974,Z523,Z523⟩,⟨Z1337,(R (R Z7065 u77 77) u111 111),Z1337,Z1337⟩,(R u57 (R u53 Z2512 53) 57),Z3505⟩,⟨⟨Z721,(R Z6266 u77 77),Z721,Z721⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7287 u46 46) u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 Z2741 117),Z3808⟩,⟨⟨(R u4 Z984 4),(R Z6588 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),(R Z7476 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u128 Z2899 128),(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨Z316,(R (R (R (R Z5629 u32 32) u60 60) u96 96) u124 124),Z316,Z316⟩,⟨Z1179,(R (R Z6878 u46 46) u111 111),Z1179,Z1179⟩,(R Z2237 u111 111),(R u128 Z3244 128)⟩,⟨⟨(R u4 Z563 4),(R Z6040 u77 77),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7124 u46 46),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2609,Z3593⟩,⟨⟨(R u112 Z791 112),Z6326,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7337 u77 77),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u53 Z2758 53),Z3876⟩,⟨⟨Z1023,Z6666,Z1023,Z1023⟩,⟨Z1971,(R Z7593 u46 46),Z1971,Z1971⟩,(R u57 Z2928 57),Z5249⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5654,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1224,Z6934,Z1224,Z1224⟩,(R Z2342 u111 111),Z3355⟩,⟨⟨Z615,Z6146,Z615,Z615⟩,⟨(R Z1499 u77 77),(R Z7176 u77 77),(R Z1499 u77 77),(R Z1499 u77 77)⟩,Z2670,Z3691⟩,⟨⟨Z882,Z6394,Z882,Z882⟩,⟨Z1818,(R (R Z7388 u46 46) u77 77),Z1818,Z1818⟩,(R u53 Z2808 53),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z1088,Z6737,Z1088,Z1088⟩,⟨Z2016,(R (R Z7727 u46 46) u111 111),Z2016,Z2016⟩,(R u121 Z2944 121),(R (R Z5351 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20520 ok20520)
