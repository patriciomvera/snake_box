import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23021 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 918828890909671468) (lf 155659) (lf 155659)) (node (lf 130304812884133) (lf 8412643133699505373228) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 1144031961552912470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 113258623877198) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337380) (lf 95665565417518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 15235481688) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121147479)) (node (node (lf 10268893333) (lf 95665028186140) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 117656066375734) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696389844703002698) (lf 846764700942696470) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227941)) (node (node (lf 125906229502117) (lf 117653784674332) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 1144016568390189114) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 7231952429390097743908) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473761))) (node (node (node (lf 303109) (lf 95666437832750) (lf 303109) (lf 303109)) (node (lf 91277957943850287122137102) (lf 94565516967980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606508239) (lf 125351842578528) (lf 131406606508239) (lf 131406606508239)) (lf 16040714415)) (node (node (lf 10805715087) (lf 8926265434) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796951) (lf 98964368441396) (lf 31339772796951) (lf 31339772796951)) (node (lf 9002984002601856041108) (lf 120957017620492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1024123)) (node (node (lf 10403070090) (lf 1144013269854748700) (lf 10403070090) (lf 10403070090)) (node (lf 4228341815) (lf 1144039658134208566) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 122055857782806) (lf 6510338135) (lf 6510338135)) (lf 3473719)) (node (node (lf 1384489) (lf 126450683084828) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 954876378753957966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 101166881374256) (lf 66528037642341) (lf 66528037642341)) (lf 3375473))) (node (node (node (lf 1187973) (lf 1144013270325116980) (lf 1187973) (lf 1187973)) (node (lf 7583703087) (lf 927837185984872494) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 126452159610982) (lf 1712209) (lf 1712209)) (lf 2023669)) (node (node (lf 14161191059) (lf 8053981189) (lf 14161191059) (lf 14161191059)) (node (lf 12416614552) (lf 98964368982068) (lf 12416614552) (lf 12416614552)) (node (lf 135804250415303) (lf 891800696679612430) (lf 135804250415303) (lf 135804250415303)) (lf 115457101795695841518534718)) (node (node (lf 6375858203) (lf 102260621656092) (lf 6375858203) (lf 6375858203)) (node (lf 4228309039) (lf 9371864826031473524794) (lf 4228309039) (lf 4228309039)) (node (lf 14967029966) (lf 747687708834709540) (lf 14967029966) (lf 14967029966)) (lf 3195205)) (node (node (lf 15637881001) (lf 139646433361948) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 1144027563506401358) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 118760007204926) (lf 909387) (lf 909387)) (lf 3219847))) (node (node (node (lf 13624254603) (lf 918836587491065914) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 9371783754641110941742) (lf 3691421747) (lf 3691421747)) (node (lf 114912791167120) (lf 16845586458) (lf 114912791167120) (lf 114912791167120)) (lf 8389599349)) (node (node (lf 954846693886673028) (lf 94564442800156) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276699) (lf 1026933971449659446) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 720658413683654676) (lf 66526426882133) (lf 66526426882133)) (lf 3260681)) (node (node (lf 3422855203) (lf 113255738097692) (lf 3422855203) (lf 3422855203)) (node (lf 175926021685296) (lf 102261024571450) (lf 175926021685296) (lf 175926021685296)) (node (lf 1859747) (lf 12617777212) (lf 1859747) (lf 1859747)) (lf 3473749)) (node (node (lf 24741897609229) (lf 94564040228908) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386436) (lf 116556555026516) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859755) (lf 14765719640) (lf 1859755) (lf 1859755)) (lf 95666437472284)))) (node (node (node (node (lf 1138823) (lf 94566926254124) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 9371900847131911159852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 8053850202) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584210991)) (node (node (lf 783705509597364358) (lf 113258624122958) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996995733) (lf 95665833902126) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330785941) (lf 16846143582) (lf 121510330785941) (lf 121510330785941)) (lf 8523800631)) (node (node (lf 10805780629) (lf 98959670804508) (lf 10805780629) (lf 10805780629)) (node (lf 4094009373) (lf 8053801014) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825607806998102042) (lf 999887088273571862) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522861)) (node (node (lf 8412526040113556504708) (lf 117655261069340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 963882476886474828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 127554355527716) (lf 131407143297191) (lf 131407143297191)) (lf 3457381))) (node (node (node (lf 1351813) (lf 95666438012974) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 1026915280557473836) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 8053981280) (lf 113813078204559) (lf 113813078204559)) (lf 13577312605488510992464)) (node (node (lf 11879456909) (lf 125353251864672) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 837768495059386420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721031) (lf 114358605185036) (lf 52232775721031) (lf 52232775721031)) (lf 2089211)) (node (node (lf 102264984453258) (lf 117653515976732) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228309039) (lf 8322416694) (lf 4228309039) (lf 4228309039)) (node (lf 52232909938767) (lf 855771900465889306) (lf 52232909938767) (lf 52232909938767)) (lf 3391803)) (node (node (lf 7046766629) (lf 139646433230876) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 963883578008715342) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 118759067680816) (lf 128108608659657) (lf 128108608659657)) (lf 3482023))) (node (node (node (lf 1253521) (lf 116557158711350) (lf 1253521) (lf 1253521)) (node (lf 7583703081) (lf 1035923578652377134) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 139646433427568) (lf 62128917192783) (lf 62128917192783)) (lf 2007219)) (node (node (lf 12013756563) (lf 8926494840) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 963872580610506806) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976631447) (lf 10738581518) (lf 122609976631447) (lf 122609976631447)) (lf 1148555360443678942)) (node (node (lf 6375858191) (lf 102262098051100) (lf 6375858191) (lf 6375858191)) (node (lf 140200551866543) (lf 927843785873408058) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943757518) (lf 1044926383753330726) (lf 139652943757518) (lf 139652943757518)) (lf 3211591)) (node (node (lf 3959791659) (lf 783720896786710572) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 116555749474388) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 122058944790596) (lf 614443) (lf 614443)) (lf 3441021))) (node (node (node (lf 11476885643) (lf 102261024309255) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 927837188803641390) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 2056352) (lf 6107603027) (lf 6107603027)) (lf 8389566565)) (node (node (lf 5838675991) (lf 94566321848348) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1144027563506122806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769417) (lf 846764700808478740) (lf 66526963769417) (lf 66526963769417)) (lf 3244301)) (node (node (lf 11476983971) (lf 113257214492700) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 102262903619642) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 891820489096872004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277145)) (node (node (lf 97318390292645) (lf 94566053494828) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 117655261102166) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 15571058792) (lf 1941613) (lf 1941613)) (lf 102263507337244)))) (node (node (node (node (lf 1597579) (lf 94566926483500) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 963864885774172204) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 126451891093594) (lf 44535523106831) (lf 44535523106831)) (lf 8523735119)) (node (node (lf 927837190347636870) (lf 116557159006292) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973625493) (lf 95665565597742) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 720657313635139596) (lf 134704738771141) (lf 134704738771141)) (lf 17114783975)) (node (node (lf 14563942553) (lf 963869282075574300) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810909) (lf 7516979254) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832795852) (lf 91269531746326) (lf 14832795852) (lf 14832795852)) (lf 3522863)) (node (node (lf 56628003266595) (lf 6443188252) (lf 56628003266595) (lf 56628003266595)) (node (lf 98530627489893313900199942) (lf 963882478497087564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 104464745218086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457383))) (node (node (node (lf 581639) (lf 98964972421172) (lf 581639) (lf 581639)) (node (lf 105015105904783) (lf 94566053969964) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 139646433427552) (lf 131405532684431) (lf 131405532684431)) (lf 958563)) (node (node (lf 14027202705) (lf 1035953267547095140) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136309) (lf 963869283820683316) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 720657313769357326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1711436586065756220)) (node (node (lf 33537050976269) (lf 7516635164) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 139646433460278) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 972865490777735194) (lf 6376087631) (lf 6376087631)) (lf 3522875)) (node (node (lf 11879653543) (lf 125352647884828) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 113257751461966) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 104465953177656) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424627))) (node (node (node (lf 1646745) (lf 126452763508790) (lf 1646745) (lf 1646745)) (node (lf 97318524526737) (lf 7600896323561772761134) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192777) (lf 1130517865209397262) (lf 62128917192777) (lf 62128917192777)) (lf 2023603)) (node (node (lf 46731190542357) (lf 810742494416699420) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178115550791936065562) (lf 102262634922038) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571270) (lf 107761669537806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9408965512754617893054)) (node (node (lf 10805772432) (lf 927853678659469340) (lf 10805772432) (lf 10805772432)) (node (lf 17047216302) (lf 954865383100809274) (lf 17047216302) (lf 17047216302)) (node (lf 193520556818512) (lf 846777895753318456) (lf 193520556818512) (lf 193520556818512)) (lf 3457357)) (node (node (lf 12550774955) (lf 8412499018511429255212) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 116555749523540) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 122059079008326) (lf 2056429) (lf 2056429)) (lf 3359103))) (node (node (node (lf 80999653353768227677749252) (lf 102263507877946) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 954858786567913518) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1130525564877914172) (lf 14295916691) (lf 14295916691)) (lf 7852564533)) (node (node (lf 117657945956486) (lf 837765192095219740) (lf 117657945956486) (lf 117657945956486)) (node (lf 4094124085) (lf 116555749425206) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764553) (lf 120957017686036) (lf 119311441764553) (lf 119311441764553)) (lf 3277077)) (node (node (lf 55528894341157) (lf 116554273030172) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 102262903668794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 13288865862) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440987)) (node (node (lf 95119232770189) (lf 7896044227642150830124) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 117655798022230) (lf 114912724033677) (lf 114912724033677)) (lf 7584194605) (lf 8926396444)))) (node (node (node (node (lf 7158066364012550996100) (lf 918829990421299246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 94565516918828) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 8322482266) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040911055)) (node (node (lf 3288473613) (lf 117656670437462) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 963869282075590708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 846764700271607820) (lf 134705007206549) (lf 134705007206549)) (lf 13872496543863466164312)) (node (node (lf 6107144219) (lf 1035926877187244060) (lf 6107144219) (lf 6107144219)) (node (lf 12685099180) (lf 1035953265466703926) (lf 12685099180) (lf 12685099180)) (node (lf 69825498701915) (lf 108861718052886) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 783718705347707014) (lf 8053800988) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 112157703012428) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 122056931524646) (lf 66527500755045) (lf 66527500755045)) (lf 3391851))) (node (node (node (lf 1630343) (lf 1026919680013271092) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 1144008871808827436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 125352647983204) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974899)) (node (node (lf 3422773267) (lf 1144039658604183652) (lf 3422773267) (lf 3422773267)) (node (lf 8120639513) (lf 98964100350004) (lf 8120639513) (lf 8120639513)) (node (lf 122610110882003) (lf 828750301896310798) (lf 122610110882003) (lf 122610110882003)) (lf 14093884496544902529118)) (node (node (lf 4228079639) (lf 918836583665713180) (lf 4228079639) (lf 4228079639)) (node (lf 69823216705591) (lf 8412634134196832010298) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 7010609509406131847194) (lf 8523604055) (lf 8523604055)) (lf 3440961)) (node (node (lf 12416524453) (lf 126452159528988) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1144027563506270286) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 14765457464) (lf 893027) (lf 893027)) (lf 3424633))) (node (node (node (lf 1006739467) (lf 9060614198) (lf 1006739467) (lf 1006739467)) (node (lf 97318457409680) (lf 837765194645454894) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858316945) (lf 137999447965722) (lf 114912858316945) (lf 114912858316945)) (lf 1859763)) (node (node (lf 117108257235091) (lf 927836086473162780) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559963) (lf 112157702848566) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061472918) (lf 118756785979406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3383707)) (node (node (lf 10805772432) (lf 1035940071326973980) (lf 10805772432) (lf 10805772432)) (node (lf 4228325425) (lf 963872580879171642) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 936852087324147772) (lf 843875) (lf 843875)) (lf 3457359)) (node (node (lf 11745452171) (lf 9371729710346070769708) (lf 11745452171) (lf 11745452171)) (node (lf 927853687049044106) (lf 1026937271595335764) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056431) (lf 999920077514719312) (lf 2056431) (lf 2056431)) (lf 3473791))) (node (node (node (lf 112711552868493) (lf 112159112429644) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 963865985822670894) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1130525566220091472) (lf 46734814781461) (lf 46734814781461)) (lf 134705476960436)) (node (node (lf 5972893719) (lf 963865983540641820) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504349) (lf 117654187327542) (lf 33539064504349) (lf 33539064504349)) (node (lf 119311374647448) (lf 118757188632596) (lf 119311374647448) (lf 119311374647448)) (lf 3359007)) (node (node (lf 125905692565667) (lf 116555749425180) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 102262635364410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 122060555944030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 103915728511117) (lf 837764096744439852) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 1035945570093285462) (lf 130306960629957) (lf 130306960629957)) (lf 8389501005) (lf 783720902088310828))))) (node (node (node (node (node (lf 1138821) (lf 954857687928700972) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 927836089292013612) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 117656066654294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211047)) (node (node (lf 5301985295) (lf 113258623926350) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 95665833852974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237843) (lf 16846094424) (lf 121510599237843) (lf 121510599237843)) (lf 8121147447)) (node (node (lf 10805780631) (lf 95665565057052) (lf 10805780631) (lf 10805780631)) (node (lf 4094074925) (lf 6443188278) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844703002650) (lf 855771900197453846) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326245)) (node (node (lf 6641602578041397330052) (lf 117654187327516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 8412643151291691417676) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 101166076067876) (lf 135805726957799) (lf 135805726957799)) (lf 3490145))) (node (node (node (lf 565253) (lf 95666437881902) (lf 565253) (lf 565253)) (node (lf 91277957943849737030778894) (lf 94566053838892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 125352379449440) (lf 122609573945487) (lf 122609573945487)) (lf 1144045712428351662)) (node (node (lf 11879456911) (lf 125353251864666) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 1144013269854765108) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 999887087602483212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507)) (node (node (lf 12483518610) (lf 102258474139676) (lf 12483518610) (lf 12483518610)) (node (lf 4228341807) (lf 126451354222646) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701903) (lf 127553416003606) (lf 69825498701903) (lf 69825498701903)) (lf 3522871)) (node (node (lf 2751782949) (lf 7516979228) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 963883575995449422) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 104465416306736) (lf 62129454227529) (lf 62129454227529)) (lf 3408241))) (node (node (node (lf 1253509) (lf 102263507337270) (lf 1253509) (lf 1253509)) (node (lf 62125695672361) (lf 954858784151748654) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412365) (lf 1144040757645934694) (lf 53331750412365) (lf 53331750412365)) (lf 2056437)) (node (node (lf 10403111059) (lf 8053981191) (lf 10403111059) (lf 10403111059)) (node (lf 12416516248) (lf 1144013269855305780) (lf 12416516248) (lf 12416516248)) (node (lf 119311441649815) (lf 936836692953399310) (lf 119311441649815) (lf 119311441649815)) (lf 140204310388959)) (node (node (lf 4228046863) (lf 102261024309276) (lf 4228046863) (lf 4228046863)) (node (lf 69823216672815) (lf 7822347331036307374138) (lf 69823216672815) (lf 69823216672815)) (node (lf 17047478486) (lf 828752502127525924) (lf 17047478486) (lf 17047478486)) (lf 3227973)) (node (node (lf 8560118009301034123428) (lf 8322482204) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 113258020143182) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 122058542137406) (lf 909355) (lf 909355)) (lf 3375485))) (node (node (node (lf 10403045515) (lf 954865384510095418) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 7896125293534955274286) (lf 3959857203) (lf 3959857203)) (node (lf 114912656949392) (lf 16846127264) (lf 114912656949392) (lf 114912656949392)) (lf 8121131109)) (node (node (lf 7822230218758660702340) (lf 1026915279751708700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 113257214492726) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 720660612706942996) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 11208532131) (lf 113256140750876) (lf 11208532131) (lf 11208532131)) (node (lf 175926021652528) (lf 1035930175722438714) (lf 175926021652528) (lf 175926021652528)) (node (lf 1876069) (lf 120959031050302) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 26941055082509) (lf 94564442882092) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 1144030862041350228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 122060286967896) (lf 2056395) (lf 2056395)) (lf 98964972404764)))) (node (node (node (node (lf 1204359) (lf 1026915281966759980) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 963864884297777196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 139646433230938) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735143)) (node (node (lf 927820697673220230) (lf 116557158760532) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 99517816152213) (lf 1026916380069101614) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 15571116136) (lf 121510599237829) (lf 121510599237829)) (lf 7986798679)) (node (node (lf 12416393365) (lf 837768490630152220) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 8322236470) (lf 8389107757) (lf 8389107757)) (node (lf 14832795852) (lf 10738647062) (lf 14832795852) (lf 14832795852)) (lf 3359023)) (node (node (lf 8412526040113757855876) (lf 117655797940252) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172896167501956) (lf 8412679180088710447180) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394310) (lf 8560081975002093977638) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359079))) (node (node (node (lf 1613957) (lf 95666438078510) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 1026915281094344748) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 8322416736) (lf 122609439694991) (lf 122609439694991)) (lf 13577312605488510992432)) (node (node (lf 14026940557) (lf 126452763508832) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 7896125296833490157620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 14765096972) (lf 52232775720983) (lf 52232775720983)) (lf 2056379)) (node (node (lf 15944730714125) (lf 6040240156) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 139646433361974) (lf 516151) (lf 516151)) (node (lf 69825364451415) (lf 882793498230161434) (lf 69825364451415) (lf 69825364451415)) (lf 3440955)) (node (node (lf 3825606697) (lf 1035953265466703900) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 9371909873022863589454) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 14765391920) (lf 128108541542600) (lf 128108541542600)) (lf 3506545))) (node (node (node (lf 1384593) (lf 8926216246) (lf 1384593) (lf 1384593)) (node (lf 7583703057) (lf 95665028251694) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 139646433460336) (lf 62127843418185) (lf 62127843418185)) (lf 2056439)) (node (node (lf 14161240211) (lf 139646903238776) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 102260621656118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653068487) (lf 91268994875406) (lf 135804653068487) (lf 135804653068487)) (lf 1148555360443678910)) (node (node (lf 1288081174635429910) (lf 102262634922012) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 12819316910) (lf 927843786141843514) (lf 12819316910) (lf 12819316910)) (node (lf 53332690018385) (lf 11141382182) (lf 53332690018385) (lf 53332690018385)) (lf 3227975)) (node (node (lf 3959808043) (lf 7895990184446622285868) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 116556286345300) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 127556503011396) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473789))) (node (node (node (lf 13624369291) (lf 1026922978548154426) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 927837189072076846) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 15235153968) (lf 6107619411) (lf 6107619411)) (lf 8389566549)) (node (node (lf 5838921751) (lf 1144008871808172060) (lf 5838921751) (lf 5838921751)) (node (lf 9224218816401005428890) (lf 116554273030198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 855771900063236116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260685)) (node (node (lf 12013854883) (lf 113257751363612) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1144016568389943354) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1044942876427747396) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342681)) (node (node (lf 103915728511147) (lf 94566321930284) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 117655797973078) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 127558247841886) (lf 7584194661) (lf 7584194661)) (lf 102263641554972)))) (node (node (node (node (lf 1335443) (lf 810743599364210734) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 963864886311043116) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 8053981274) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735087)) (node (node (lf 1187857) (lf 116557159039060) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 95665834033198) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 720658413146783756) (lf 119311307415701) (lf 119311307415701)) (lf 17114783959)) (node (node (lf 14564139161) (lf 98962086723612) (lf 14564139161) (lf 14564139161)) (node (lf 68723570745373) (lf 8053850166) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 8560081966206000955414) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 56628540203047) (lf 125351037190172) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 9371909871923351961676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 108862791794726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506535))) (node (node (node (lf 1171591) (lf 837768495663366196) (lf 1171591) (lf 1171591)) (node (lf 105015105872015) (lf 94566322405420) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 1035953266674679908) (lf 131406606491791) (lf 131406606491791)) (lf 958547)) (node (node (lf 7674638256168252850316) (lf 125353251962980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 963869284357554228) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 720658413281001486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1711436586065690684)) (node (node (lf 1279055281468424212) (lf 8053506076) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1040447) (lf 7600977394952135344186) (lf 1040447) (lf 1040447)) (node (lf 8523604059) (lf 120957017735194) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 12416524455) (lf 1144039658134208540) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1144027563506221134) (lf 13490512069) (lf 13490512069)) (node (lf 128108541313192) (lf 107764488110136) (lf 128108541313192) (lf 128108541313192)) (lf 3252619))) (node (node (node (lf 1646761) (lf 7516635141) (lf 1646761) (lf 1646761)) (node (lf 797232803100295312) (lf 7822257252446690033710) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192721) (lf 1130517865746268182) (lf 62128917192721) (lf 62128917192721)) (lf 2056403)) (node (node (lf 46732801187861) (lf 94561624227868) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124557991190806554) (lf 102262903357494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191327264458147414166) (lf 8191246159524894654478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 10805772432) (lf 963882476215304220) (lf 10805772432) (lf 10805772432)) (node (lf 139650796044462) (lf 954865383637680186) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315920) (lf 855785095008075832) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359055)) (node (node (lf 11611234443) (lf 8486285994806401679404) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 116556286394452) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 127556637229126) (lf 1941707) (lf 1941707)) (lf 3383707))) (node (node (node (lf 81000834017446539126980612) (lf 112159112249420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837768498751226002) (lf 954858786836348974) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134467) (lf 138003474792510) (lf 14430134467) (lf 14430134467)) (lf 16443547861)) (node (node (lf 117657878806662) (lf 918829986595848220) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094124077) (lf 116556286296118) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764505) (lf 999887088139354132) (lf 119311441764505) (lf 119311441764505)) (lf 3326229)) (node (node (lf 88253503491431971867082756) (lf 116554675683356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1144016568389992506) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 999913477223727184) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473755)) (node (node (lf 103915460059277) (lf 837764095133827116) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 1144031961552781398) (lf 130306960662733) (lf 130306960662733)) (lf 8389501029) (lf 8926461980)))) (node (node (node (node (lf 1089541) (lf 927837185984806917) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 94566053789740) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945547) (lf 139646433427546) (lf 122609573945547) (lf 122609573945547)) (lf 16040911023)) (node (node (lf 5435957261) (lf 1026938371710943318) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 98962086740020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 855771899526365196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164280)) (node (node (lf 50031738724379) (lf 98963563118620) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916332548268) (lf 125351842578486) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510338139) (lf 114359276273686) (lf 6510338139) (lf 6510338139)) (lf 3359031)) (node (node (lf 1035920284480454790) (lf 8322236444) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 112158239883340) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 127554489745446) (lf 66528037642343) (lf 66528037642343)) (lf 3457387))) (node (node (node (lf 79791760605869320014184452) (lf 98964972896308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 7600869301964008489006) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 125352648048740) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 811091)) (node (node (lf 10134659219) (lf 1144039658738401380) (lf 10134659219) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 1035926877858742324) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881991) (lf 846764700405825550) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902529086)) (node (node (lf 6375563287) (lf 927843783054671900) (lf 6375563287) (lf 6375563287)) (node (lf 4228341807) (lf 918836586081779770) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 990896381961420826) (lf 8523604047) (lf 8523604047)) (lf 3473729)) (node (node (lf 15637749925) (lf 1144040757645852700) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1035941172046774350) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 122058139484216) (lf 893003) (lf 893003)) (lf 3449251))) (node (node (node (lf 9597722763) (lf 8926462006) (lf 9597722763) (lf 9597722763)) (node (lf 97318457376912) (lf 837765195719196718) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912791199944) (lf 1130517866014703642) (lf 114912791199944) (lf 114912791199944)) (lf 1728691)) (node (node (lf 117110136283283) (lf 954857684640038940) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399648923) (lf 112158508154934) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 14765113358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 10805772432) (lf 112157702848540) (lf 10805772432) (lf 10805772432)) (node (lf 4094107697) (lf 963872581281824826) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 972880884343177276) (lf 1876195) (lf 1876195)) (lf 3490127)) (node (node (lf 12550758563) (lf 810742498443296812) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 116556286525524) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 14765654096) (lf 1958091) (lf 1958091)) (lf 3506559))) (node (node (node (lf 774698310208405636) (lf 112159112495180) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286629) (lf 963865986091106350) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 13959454800) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 3825410069) (lf 95663551791132) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 1026938369496236086) (lf 68723570860085) (lf 68723570860085)) (node (lf 977398781112287384) (lf 122055723565076) (lf 977398781112287384) (lf 977398781112287384)) (lf 3490079)) (node (node (lf 125906229436579) (lf 116556286296092) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 102262903799866) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1802400) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 130304812916909) (lf 837764097012875308) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 1035945570361720918) (lf 121509793800333) (lf 121509793800333)) (lf 8389500973) (lf 810742499852582956))))) (node (node (node (node (node (lf 1204357) (lf 94564040146949) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 954857685445673004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 1144031961552978006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523751535)) (node (node (lf 81605370723237347941498886) (lf 1026933973664432206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025196665124454420) (lf 95665028595758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530437) (lf 138003609256030) (lf 119311307530437) (lf 119311307530437)) (lf 8523800679)) (node (node (lf 12416393367) (lf 95665833492508) (lf 12416393367) (lf 12416393367)) (node (lf 4094074909) (lf 125351037190198) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844702937114) (lf 882793497961725974) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 1026938369496236060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 927853681478058060) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 114360215797796) (lf 131407277777095) (lf 131407277777095)) (lf 3514795))) (node (node (node (lf 1155205) (lf 1026916381478387758) (lf 1155205) (lf 1155205)) (node (lf 105015240155307) (lf 94566322274348) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 126451354222688) (lf 131405666967695) (lf 131405666967695)) (lf 62129856913489)) (node (node (lf 14026940559) (lf 8926396506) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 7527109350565335220276) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 10738565132) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1007707)) (node (node (lf 12483518602) (lf 113254932594716) (lf 12483518602) (lf 12483518602)) (node (lf 516155) (lf 126451891093558) (lf 516155) (lf 516155)) (node (lf 6510338127) (lf 828750302701617178) (lf 6510338127) (lf 6510338127)) (lf 3309881)) (node (node (lf 3288670247) (lf 8053850140) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 963883576398102606) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 108863462883376) (lf 62129454227497) (lf 62129454227497)) (lf 3441009))) (node (node (node (lf 1384581) (lf 112159112134710) (lf 1384581) (lf 1384581)) (node (lf 7583703085) (lf 963865983540707374) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 126452159676518) (lf 62127843434573) (lf 62127843434573)) (lf 2007267)) (node (node (lf 12013723795) (lf 8926494832) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 918836583665713206) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 120957017636878) (lf 135804250415255) (lf 135804250415255)) (lf 140204310257855)) (node (node (lf 6375530511) (lf 1026922976333217820) (lf 6375530511) (lf 6375530511)) (node (lf 8523341879) (lf 927843784262795322) (lf 8523341879) (lf 8523341879)) (node (lf 17047478478) (lf 1044925284241702948) (lf 17047478478) (lf 17047478478)) (lf 3342661)) (node (node (lf 1400875) (lf 139646433427484) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 963886876543598676) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 114362363281476) (lf 811083) (lf 811083)) (lf 3391869))) (node (node (node (lf 11476787339) (lf 963872583764852794) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 927837186790375470) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 138003608764510) (lf 1728595) (lf 1728595)) (lf 8121131093)) (node (node (lf 954862087049461892) (lf 94565516541980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150620029098) (lf 113257751363638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769429) (lf 7010456383720266088468) (lf 66526963769429) (lf 66526963769429)) (lf 3326217)) (node (node (lf 11476967587) (lf 1026933971449659420) (lf 11476967587) (lf 11476967587)) (node (lf 175925887434800) (lf 102262098313274) (lf 175925887434800) (lf 175925887434800)) (node (lf 57731139018789) (lf 999903581619077182) (lf 57731139018789) (lf 57731139018789)) (lf 3424599)) (node (node (lf 33538124849165) (lf 1026915279751790636) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301387) (lf 1144030862041382996) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 127557845188696) (lf 1663147) (lf 1663147)) (lf 98965106622492)))) (node (node (node (node (lf 1204363) (lf 94566926385196) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 963864884700430380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 125351842578522) (lf 1695823) (lf 1695823)) (lf 7449927759)) (node (node (lf 7600842263877932630150) (lf 1026937272199315540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 1026916380605972526) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007239381) (lf 16846225512) (lf 134705007239381) (lf 134705007239381)) (lf 7986798647)) (node (node (lf 14563877013) (lf 918833285130780700) (lf 14563877013) (lf 14563877013)) (node (lf 8389107741) (lf 139646433181750) (lf 8389107741) (lf 8389107741)) (node (lf 1810644) (lf 6494001593950499291158) (lf 1810644) (lf 1810644)) (lf 3440943)) (node (node (lf 1368103) (lf 117656066375708) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8486466156383682871372) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 96768163708966) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408231))) (node (node (node (lf 122887) (lf 95666438111278) (lf 122887) (lf 122887)) (node (lf 105015240155279) (lf 1026915281362780204) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491847) (lf 139646433362016) (lf 131406606491847) (lf 131406606491847)) (lf 13577312605488510795824)) (node (node (lf 11879587985) (lf 8926396512) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 927840486801653812) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 122055186694156) (lf 48934106488855) (lf 48934106488855)) (lf 1711436586065756268)) (node (node (lf 33537051025429) (lf 6442893340) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 8322482230) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 891800697484918810) (lf 6376087639) (lf 6376087639)) (lf 3473723)) (node (node (lf 7046832169) (lf 125351842578460) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 113256140849230) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542568) (lf 127555160834096) (lf 128108541542568) (lf 128108541542568)) (lf 3359091))) (node (node (node (lf 1646737) (lf 8926265398) (lf 1646737) (lf 1646737)) (node (lf 91882494582086001678942224) (lf 95665565122606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 139646433460344) (lf 62128917192781) (lf 62128917192781)) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 139646903238780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 102261024309302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976533143) (lf 101164599672846) (lf 122609976533143) (lf 122609976533143)) (lf 1148555360443547838)) (node (node (lf 1288081174635429902) (lf 102262903357468) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 17047216314) (lf 7896161328929044070458) (lf 17047216314) (lf 17047216314)) (node (lf 1585320401457315920) (lf 846773497706807344) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342663)) (node (node (lf 11745468587) (lf 783720899202629676) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 116556554780756) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 118760544075846) (lf 1958125) (lf 1958125)) (lf 3506557))) (node (node (node (lf 7453250302387237781643) (lf 102263507779642) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 954858784957300782) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 16845766704) (lf 14430150867) (lf 14430150867)) (lf 8389566517)) (node (node (lf 83573018345606) (lf 810743593928343580) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227823600260169882) (lf 116554675683382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048106303450790821912) (lf 936836693356052500) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162383)) (node (node (lf 8338730055520019054755) (lf 113258019799068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 102262098362426) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 13154648132) (lf 134705812644037) (lf 134705812644037)) (lf 3359067)) (node (node (lf 97318390292621) (lf 1144008871808253996) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1144031961552732246) (lf 121509793849485) (lf 121509793849485)) (lf 8389533805) (lf 8926216220)))) (node (node (node (node (lf 1597587) (lf 95666437537838) (lf 1597587) (lf 1597587)) (node (lf 34637904994347) (lf 963864886579478572) (lf 34637904994347) (lf 34637904994347)) (node (lf 100948774286038799349235726) (lf 8322416730) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449731119)) (node (node (lf 1140973581) (lf 1144030862511161428) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 1144009971320356910) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 720660612170072076) (lf 134705007206597) (lf 134705007206597)) (lf 16577781975)) (node (node (lf 1269787) (lf 98962489376796) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 8322285622) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034775) (lf 96767089967126) (lf 53332690034775) (lf 53332690034775)) (lf 3227955)) (node (node (lf 88858040197222780681601030) (lf 126450683035676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 112157702963276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 114360350015526) (lf 1908841) (lf 1908841)) (lf 3539303))) (node (node (node (lf 1237127) (lf 918833288956182580) (lf 1237127) (lf 1237127)) (node (lf 131404458745999) (lf 1144008871808729132) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 1035953266943115364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958515)) (node (node (lf 1543675923) (lf 125353252028516) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 98963563429940) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511405016791359471638) (lf 82472901722126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14020088513050675347516)) (node (node (lf 1279055281468424204) (lf 8321941532) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 34638576148527) (lf 7896125300132025040954) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 999887088542007322) (lf 69825364418639) (lf 69825364418639)) (lf 3375425)) (node (node (lf 15637749927) (lf 126451354222620) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 113257214640206) (lf 14027399367) (lf 14027399367)) (node (lf 128108407095464) (lf 114361557975096) (lf 128108407095464) (lf 128108407095464)) (lf 3375481))) (node (node (node (lf 7379454317793767374980) (lf 8926396470) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318457409704) (lf 7896044228741662457902) (lf 97318457409704) (lf 97318457409704)) (node (lf 101553310987325458780586000) (lf 15234940950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056371)) (node (node (lf 83417800140907063963435012) (lf 837764092583575580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559987) (lf 1144016568389681206) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002144061571222) (lf 108861181181966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795)) (node (node (lf 1319064) (lf 112156629106716) (lf 1319064) (lf 1319064)) (node (lf 4228358201) (lf 954865383906115642) (lf 4228358201) (lf 4228358201)) (node (lf 193520556769360) (lf 12349341752) (lf 193520556769360) (lf 193520556769360)) (lf 3408207)) (node (node (lf 11745452195) (lf 783720901215895596) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 116556554829908) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 8191327260602071187536) (lf 1941675) (lf 1941675)) (lf 3408255))) (node (node (node (lf 81000834017453136398098436) (lf 112159112298572) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1482805) (lf 8486466139891008454702) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 16845930564) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 1677910037) (lf 927837185984806940) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 116556554731574) (lf 4094124061) (lf 4094124061)) (node (lf 119311374647496) (lf 10738630676) (lf 119311374647496) (lf 119311374647496)) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 1026937269984591900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1026922977138868282) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 13959954512) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490139)) (node (node (lf 97318390243469) (lf 8412553061706957799468) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 1026938371106963542) (lf 121510062301325) (lf 121510062301325)) (lf 7315693645) (lf 8926494748)))) (node (node (node (node (lf 106501) (lf 927837185984806919) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 94566322225196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 139646433460314) (lf 114912858300559) (lf 114912858300559)) (lf 17114718415)) (node (node (lf 5436219409) (lf 117656670568534) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 98962489393204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 936836692819181580) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543863466033208)) (node (node (lf 6107389979) (lf 98964099989532) (lf 6107389979) (lf 6107389979)) (node (lf 12685050028) (lf 125352379449398) (lf 12685050028) (lf 12685050028)) (node (lf 53332690001999) (lf 118757322850326) (lf 53332690001999) (lf 53332690001999)) (lf 3408183)) (node (node (lf 1035923583082487942) (lf 139646433181724) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 112158240014412) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 7231952435987167510576) (lf 62129454243881) (lf 62129454243881)) (lf 3539307))) (node (node (node (lf 1187975) (lf 98964972961844) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 810743596881182766) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 1144039658134372452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 679987)) (node (node (lf 10403094675) (lf 126452763656294) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 98964100481076) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804653084887) (lf 855771899660582926) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544902398014)) (node (node (lf 4228079631) (lf 954865381221548060) (lf 4228079631) (lf 4228079631)) (node (lf 69823216705583) (lf 918836586618650682) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579599) (lf 118757591285786) (lf 140202699579599) (lf 140202699579599)) (lf 3522881)) (node (node (lf 12416589993) (lf 8053981212) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 113257751642190) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 127555697705016) (lf 892971) (lf 892971)) (lf 3473785))) (node (node (node (lf 10403029131) (lf 8926494774) (lf 10403029131) (lf 10403029131)) (node (lf 97318323159184) (lf 837765196256067630) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 138003474497562) (lf 941365585509941392) (lf 941365585509941392)) (lf 9224480056518695862450)) (node (node (lf 117110136316053) (lf 963864884028997660) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399583387) (lf 113255738097718) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 122055320911886) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 2617548835) (lf 112158239719452) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969646010416) (lf 963872582355566650) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 120958896832572) (lf 1892579) (lf 1892579)) (lf 3244369)) (node (node (lf 12550758539) (lf 927836086473244716) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 116556554960980) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 122059750096976) (lf 1958059) (lf 1958059)) (lf 3539327))) (node (node (node (lf 918813498284261508) (lf 112159112527948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 95663954804782) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 15235416144) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8523817079)) (node (node (lf 5972893717) (lf 95663954444316) (lf 5972893717) (lf 5972893717)) (node (lf 33539064438813) (lf 117655261069366) (lf 33539064438813) (lf 33539064438813)) (node (lf 119311374549144) (lf 127553281785876) (lf 119311374549144) (lf 119311374549144)) (lf 3522847)) (node (node (lf 125905692598437) (lf 116556554731548) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289283) (lf 1144016568390123578) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 14899478622) (lf 57731273252903) (lf 57731273252903)) (lf 3408225)) (node (node (lf 130304007577741) (lf 7896125292435443646508) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 117655798153302) (lf 130305886822541) (lf 130305886822541)) (lf 15906676941) (lf 94566925910060))))) (node (node (node (node (node (lf 1335429) (lf 94564040146951) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 954857687056285740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 7516979290) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211023)) (node (node (lf 113811198713999) (lf 113258624057422) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995749) (lf 95665565466670) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330785989) (lf 2056412) (lf 121510330785989) (lf 121510330785989)) (lf 8523800663)) (node (node (lf 14563877015) (lf 1144009971319816220) (lf 14563877015) (lf 14563877015)) (node (lf 8389107765) (lf 7516930102) (lf 8389107765) (lf 8389107765)) (node (lf 12765696388194831515674) (lf 120957017702422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227943)) (node (node (lf 8412526037914533249156) (lf 1035945568885194780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 954875279242330188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805324288199) (lf 118758262374436) (lf 135805324288199) (lf 135805324288199)) (lf 3375461))) (node (node (node (lf 1220741) (lf 1035923580733145134) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 1144008871808598060) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 126451891093600) (lf 122609439695047) (lf 122609439695047)) (lf 62129454063665)) (node (node (lf 10805715085) (lf 8926462042) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 837768494254080052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 102264984453258) (lf 116553870131228) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 8053981238) (lf 8523341883) (lf 8523341883)) (node (lf 8523620447) (lf 846764701211131930) (lf 8523620447) (lf 8523620447)) (lf 3359035)) (node (node (lf 7046766631) (lf 8322285596) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 963883577471844430) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 114361021104176) (lf 66528037642281) (lf 66528037642281)) (lf 3457393))) (node (node (node (lf 1646725) (lf 113258623778870) (lf 1646725) (lf 1646725)) (node (lf 62125695672337) (lf 95663954509870) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523155985) (lf 8322482288) (lf 44535523155985) (lf 44535523155985)) (lf 2007251)) (node (node (lf 14161207443) (lf 139646903238768) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 954865381221548086) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 999887087736700942) (lf 122609976631495) (lf 122609976631495)) (lf 140203773386943)) (node (node (lf 6375858199) (lf 1035930175722176540) (lf 6375858199) (lf 6375858199)) (node (lf 8523341871) (lf 927843785336537146) (lf 8523341871) (lf 8523341871)) (node (lf 139652943757518) (lf 11007164452) (lf 139652943757518) (lf 139652943757518)) (lf 3162439)) (node (node (lf 3154485291) (lf 139646433460252) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 116554675732564) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 14765555780) (lf 811051) (lf 811051)) (lf 3416479))) (node (node (node (lf 13624270987) (lf 102261024309253) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 927837187193028654) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5839167571) (lf 1859744) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 1237015) (lf 94566053412892) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 113258019799094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426865737) (lf 828750302298963988) (lf 66526426865737) (lf 66526426865737)) (lf 3178765)) (node (node (lf 12013838499) (lf 1035941170838618140) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 102262635184186) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 12751994942) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490135)) (node (node (lf 90673421238059478307651620) (lf 94565516623916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 117654187360342) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 14899970142) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 8925921308)))) (node (node (node (node (lf 1335435) (lf 94566926450732) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 8412679162496524402732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 125352647884890) (lf 52232238784583) (lf 52232238784583)) (lf 7449927727)) (node (node (lf 927837190414786694) (lf 116557158940756) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447573) (lf 1035923579323858990) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237781) (lf 720654015100207116) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575)) (node (node (lf 12416458905) (lf 927840484519739420) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810925) (lf 125351037239350) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810636) (lf 8560036930209727168534) (lf 1810636) (lf 1810636)) (lf 3457327)) (node (node (lf 56628003282983) (lf 1144031961552699420) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687948871) (lf 963882477960216652) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 101166210285606) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424615))) (node (node (node (lf 319495) (lf 1144009971790233646) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 9371972904725949218860) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 8322482272) (lf 122609439662223) (lf 122609439662223)) (lf 974965)) (node (node (lf 14027071633) (lf 8926494816) (lf 14027071633) (lf 14027071633)) (node (lf 3825655861) (lf 954862083492184116) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 127552744914956) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675347516)) (node (node (lf 33537051025421) (lf 126450682740764) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 139646433427510) (lf 516143) (lf 516143)) (node (lf 69825364451407) (lf 936836693758705690) (lf 69825364451407) (lf 69825364451407)) (lf 3506491)) (node (node (lf 11342766245) (lf 125352379449372) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 113257214591054) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 103366441533496) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391859))) (node (node (node (lf 1384601) (lf 125353251864630) (lf 1384601) (lf 1384601)) (node (lf 97318524526761) (lf 1144009971319881774) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418129) (lf 137999447867406) (lf 62127843418129) (lf 62127843418129)) (lf 2023635)) (node (node (lf 1220629) (lf 783720896249823260) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 102262098051126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068439) (lf 104463134605326) (lf 135804653068439) (lf 135804653068439)) (lf 1148555359906676926)) (node (node (lf 1288081174635397134) (lf 1144016568389681180) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 139650796044462) (lf 954865382027067450) (lf 139650796044462) (lf 139650796044462)) (node (lf 193520556818520) (lf 11812470832) (lf 193520556818520) (lf 193520556818520)) (lf 3375437)) (node (node (lf 11611234467) (lf 783720899605282860) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 1026937269984690260) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 14765572166) (lf 1941731) (lf 1941731)) (lf 3539325))) (node (node (node (lf 1155085) (lf 102263507845178) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 8412670156396781273134) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 12348842040) (lf 14295916739) (lf 14295916739)) (lf 7852564565)) (node (node (lf 963853893275631750) (lf 95661135872028) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 1026937269984591926) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 972865490375082004) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3195157)) (node (node (lf 1351717) (lf 1144027563506122780) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 102262635233338) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1044943975939375174) (lf 128108474179749) (lf 128108474179749)) (lf 3391835)) (node (node (lf 103915460059301) (lf 7527109346167288709164) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 117655261151318) (lf 121510062301381) (lf 121510062301381)) (lf 7584194637) (lf 6442680325)))) (node (node (node (node (lf 1597603) (lf 837765197128482862) (lf 1597603) (lf 1597603)) (node (lf 26941189349391) (lf 1026915279752085548) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 139646433362010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718439)) (node (node (lf 5435957263) (lf 117656670388310) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 95665834098734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 7010456379322219577356) (lf 121510330671253) (lf 121510330671253)) (lf 66527500640313)) (node (node (lf 3959660571) (lf 1026919677798285340) (lf 3959660571) (lf 3959660571)) (node (lf 12685099188) (lf 139646433230902) (lf 12685099188) (lf 12685099188)) (node (lf 53332690034767) (lf 101165136543766) (lf 53332690034767) (lf 53332690034767)) (lf 3424565)) (node (node (lf 88859811120682653817520134) (lf 7516930076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 112158239834188) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 118758396592166) (lf 62129454243941) (lf 62129454243941)) (lf 3359083))) (node (node (node (lf 1368199) (lf 98964972716084) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 94566322470956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191291231262545068174) (lf 125352379547748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974931)) (node (node (lf 1812127763) (lf 125353252061284) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 98964100300852) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038389123694614) (lf 720660612304289806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 1812127759) (lf 139646432886812) (lf 1812127759) (lf 1812127759)) (node (lf 4228341815) (lf 918836585008037946) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 10738679834) (lf 6376054863) (lf 6376054863)) (lf 3408193)) (node (node (lf 11879653541) (lf 126451891093532) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 113257751511118) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 118759604551736) (lf 909421) (lf 909421)) (lf 3408249))) (node (node (node (lf 1138699) (lf 7516635143) (lf 1138699) (lf 1138699)) (node (lf 797232803100295312) (lf 837765194242801710) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901350691461298454544) (lf 16845553686) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1859795)) (node (node (lf 83418980732527781374738436) (lf 918828887084204060) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 963882476215304246) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076770979996205891734) (lf 114358739402766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 1319056) (lf 1026932871938015260) (lf 1319056) (lf 1319056)) (node (lf 4228358193) (lf 9371900854828492554298) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 855787294031331388) (lf 827491) (lf 827491)) (lf 3440975)) (node (node (lf 12550791339) (lf 783720901484331052) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 1144030862041153620) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 118761215164496) (lf 1958115) (lf 1958115)) (lf 3441023))) (node (node (node (lf 112711552835723) (lf 1026932874152804428) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 963865985285799982) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 16845946950) (lf 1744981) (lf 1744981)) (lf 16443416757)) (node (node (lf 3825410071) (lf 954858784151683100) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 1144030862041055286) (lf 8389107771) (lf 8389107771)) (node (lf 977398781112287384) (lf 101165002326036) (lf 977398781112287384) (lf 977398781112287384)) (lf 3522845)) (node (node (lf 99517413499043) (lf 1035944469373550620) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 1026922977675739194) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 14496825432) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539291)) (node (node (lf 130304007577765) (lf 837764096207568940) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1035945569556414550) (lf 130306155323533) (lf 130306155323533)) (lf 7315693613) (lf 9060712476)))) (node (node (node (node (lf 172037) (lf 954858787440328750) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 1026915279752134700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1035953265466703968) (lf 114912858267791) (lf 114912858267791)) (lf 17114718383)) (node (node (lf 9731956877) (lf 117656670634070) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 98963563135028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 972865489838211084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543862660726840)) (node (node (lf 102264984453258) (lf 98964368424988) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 125352647884854) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 14765178902) (lf 69825498701911) (lf 69825498701911)) (lf 3424567)) (node (node (lf 1035923583015338118) (lf 125351037239324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 112158508515404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 8560118009296671146032) (lf 66527500755017) (lf 66527500755017)) (lf 3285391))) (node (node (node (lf 1253511) (lf 98964972994612) (lf 1253511) (lf 1253511)) (node (lf 62125695688749) (lf 810743597954924590) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 126451891175526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 111830139851395718072385586)) (node (node (lf 12013707411) (lf 126452763689062) (lf 12013707411) (lf 12013707411)) (node (lf 12416614568) (lf 98964368916532) (lf 12416614568) (lf 12416614568)) (node (lf 122610110881943) (lf 882793497424855054) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544365527102)) (node (node (lf 6375563279) (lf 963872580610506780) (lf 6375563279) (lf 6375563279)) (node (lf 8523341883) (lf 918836586887086138) (lf 8523341883) (lf 8523341883)) (node (lf 139652943757518) (lf 122056126218266) (lf 139652943757518) (lf 139652943757518)) (lf 3547567)) (node (node (lf 15637815465) (lf 8322416668) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 113258020077646) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 108864402407486) (lf 909411) (lf 909411)) (lf 3187075))) (node (node (node (lf 11476770955) (lf 139646903238710) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 837765196524503086) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 1130525562596212762) (lf 114912791199888) (lf 114912791199888)) (lf 2007157)) (node (node (lf 810731505810817156) (lf 94564040146972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276715) (lf 113256140750902) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 127552879132686) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 2885984291) (lf 112158508154908) (lf 2885984291) (lf 2885984291)) (node (lf 175926021685304) (lf 963872582892437562) (lf 175926021685304) (lf 175926021685304)) (node (lf 1859779) (lf 999902482107449404) (lf 1859779) (lf 1859779)) (lf 3424597)) (node (node (lf 1417261) (lf 963864884029079596) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1144030862041284692) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 127557308317776) (lf 1859787) (lf 1859787)) (lf 8926265351))) (node (node (node (lf 7527046280383705464964) (lf 1144026464464650316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 95665028546606) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623764) (lf 16846028880) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 8121147495)) (node (node (lf 5973155865) (lf 1035923578652311580) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 117655797940278) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311240331416) (lf 720660612841160726) (lf 119311240331416) (lf 119311240331416)) (lf 3195173)) (node (node (lf 125906229469349) (lf 1144030862041055260) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 102262903865402) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 15570567272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440993)) (node (node (lf 103915460010125) (lf 918828888426643500) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 117656066588758) (lf 130306960629901) (lf 130306960629901)) (lf 15906676909) (lf 837764097616855084))))))
set_option maxRecDepth 524288 in
private def p23021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e263d487888dbf1ecc36f803a88af115c782803a8f5f1f1c3d7863e8ddf1f043774ba5974a145428b851917552e965d28bb90a522fca5d2c52b0a5e2e9229acbad0a6a2f9a786cbed0a3a2eca5d1c51f0a462e8a71fc6a91c7d3c2e08380ec9e130e8421f471f8f761c7a3d8c7bb0f6218fa376c7bf0dd939de342860b09ae1354289838d0d8239dc2bf472d9dc61cb2370c03b0dc21da2783c28f062d3c1636f87b30eb93c0e35583188e031ecc38048bb917222ec02a4f01814a015277fcdef06b9049608980548247049400681229dfb37d433585bb0d59129616787310a11127624e864709493bee05781591df301442304ef7861a357277ac5fb06161aca779c27104de39fa743c6a90c3e3a1a778c6a504ca047470685030e631cc439f87769ddf1aa434886170d953bb635383390f05386e1e5851b0db23b5a3b6ce1b0ed93b263478ec89d6b3ad43654eeb8f761d92774cdc50aca36123adc7850eb50b06302852b0d0e0b02773c0b100a93b9639f87308e431c84771c7a90f21394e35383391ca53b863e887270d771a8c35d863905953b7e3be854e9dbb38743e14edb8fa61c9c3b682f71c493b4e35383211ca538963538325023a3b4c16685c91c493b6623585150a013b5e353811d0a36141276ac05304b93b4e1928df28db31db436c877b0aa13b463e3877c9d9f1f0c3a9c7d30ea53b36342860b0d713b2e051808a9d9303ac1554ec7871e15fa73ac4f91ce93b162cb862a9d8716b40de82c49d830c2c11e83609d7f1b8401d4ebd837616ca75dc08319b91c963bc87249d7311ac2594eb78d560d243674e838c0a3a0a75ac65105c93ace30286b88f371e6c2e54eb18d261b22757c6a10d0e1af2369c6d30f893ab6222862c9cab1a943e887d50db21b4c3e1876f1caa16ec3594e698d4a0f2c2fc8e689d5709bc1388e7f0bcd3aa61c284009d071a9427c8e750eda1ae436c862f1d053a9e3e9876c9ceb1a9428285030b8239d235fc6a30d7d3a96026805102a53a8e3be85509d4311342a84e9f8c221afa74ec1551af93a6e35085fb061608f43598e9986c23a5e3e287c70e6d1e0e34486bc89f31a843e887d50db21b4c3e1876f09f11b5636a878289f3141428185bb0c661ab227ac0c301e5136627a805109f1096623784710031095612c804b04a9134e26c864f09a53a5630986a30d120d0c35d4e9387ae0f5400c4e918d461ab4747c7111d1b1a8c342860b0d753a2e2ae861907361a542c94e89879e39b2743c3490d951e5e0da81af0ae50b0616086b88c771db43cb85010c76172a742c6d90f2e172a3bac6d50ee93a0e3e186ac9c2317e422fc52f0d46117c35687c30db21db43e88e1088bf14bc1e686110d4618bc31986b908be1402740c7c70edd39fe1e983d10031117e22f876e9cfb0054090436f80d60dbc06580189cf708a412d4e79848a18aa73bce5b0fad39d631b86b88ea31ea43a84e738c5639c63e287c70f4539be6f687a09cdb18046a44e6b87961a8c734c7d50da61dbc3e886d90f861ab431985009ccf1814732c6a30d75398e2fe85e69cc305ac0cf4e5f8ab617fc6a447119c961f4236bc6d70e2139762c0870d8e1a396e3dd878e9cb3071c11f821c9caf047469a4e558d4a140431986b09ca7099416542178b7a17243168217082d39462e484169c9f072c13282d28d731a8c35c474f8eda1f4c3a74e4d8eda392e3e987c28e1f1ea438746e18f3e1b8214fc369073d0a5614a8649053d3926056815a8183030405f865c9adf09a41724d6b8ca2196c2684d69897212f432e45898aba16242f343ad80720db41e7839c87570eac6b783a71ad50eae1d583ad1ad1109e213836d0739352635581d10bcd351630c8d41879e179a0d1cd411a92068c6a24d41834e06a46a04e47817a037a722c34b0c3e0d32265c0bd0216037a263c4cb098e1972721c03907720152720cd7f0c4e35d271fc6ab069938f62ae86a90d22197271dc1ff00f538e630082069c6f029c0a84e35878616ca03dc02500f538ce3e086fe9c5b00dc7164e2f835e38ba718c10f02b138be01b8163033538b60cd800700a938ae01b81b103391d1e01d83910db61efc3a34e298d42389c28282cd0eda18d435ac6d90f861ad2713c6a10e4e1cbc36c86d50f861dd428185050c6616ec35a4e258c7a141a711c3c300a9388671086b50f861b6439387ad0596171c31f4e218b7216f431f82cb0e571ec43dd872a9c3f0acc6aa4e1d8fa61c9a70dc7d30ef5117e36987d488b7116c026845e9c33110c2a84157847a055a70bc2af06bd3856134829c9c27156c2b84e118d4618441e686b90c6e1402707c7dd06c21cf636b873c9c1b047416949b5936a30fa705cded0ef53826075814a9c0f0604702c55b070a15e2701c66d0bf60c3c3574e018d461af435f862f0b6e1aba6fcc2cd0c6a37e26ffc7d50e531f1c3944dfd84c60b2a4dac9b5188137ee15f8d549bf30b3c2de86ae936b310c33e85270d4626d43e186d90fa21af41a28b22936b198462186a30d620c344da47998d461db43b786d90da61f0c3ea86ad0b6e1ae2160c5cb0faa1f1c3cc42bf8582013c15f4df78cc217e43574df58d4a11a42804df38d4a04741674df1847a184c198835d0d7637be39a8ded8fa61f420abc30906c105560aa804902ad16b6024804f04b916ae2d580530b59) (q (ReplayFast.packedGroup 6 0x1f20b6c56102d90dc62af837081cb009c07240e1804e038206fc02701bd0236019808c812300cc04845778aba164a077c03501dd03ce01a80f281e300d4078408f8066023a044c0330111022e019808a80ff009403f4081804a0202076c03501d915ce2ad85728aeb156c2bb44578aba16421c5c55d0b1d0e262ae858c870f15742c541838052060a0c5c0290315061e0148186831300a40c442eb80560e1a174c02b07110b9e015838a85cb1aac17242198d560b9a0d6c6ab05d1064635582ea831f1a84701417f8ab615d20bec55b0af103a60198f2881c703c45948b2315fa292c07185cd0ba617a40be8b270b322c6c2fe85ff15b2279c0e3817f07462b8c58c838f009636940ce80e91b2505fe593866114962c8c30786a102fe144c58383cb0c761ab20bfcb27149603c479784350742004400b8089033e02846a580e91a9d05f60be885500aa2c9c5258afd09fa2c4461f84e31bca06d40bf8d97043237020bec04b02fa16cc6d6417f863e2c44583817f1d36279a0bfc5e90d4217fc3008b1b15b219a41e586ad1c9a3b620bec04b18d9038e59481910bae2c8c57e868b1496183c2ac885710a603c4593866117ee2cac31183471d1a10343e887d90fa61ea43da879101c615fc34c869b0c1603fc25684e3031e346c22b8d1481c72c8c5258b2b068e3a343eb87bb0eca1f443e987c315fa14e40bf80e3033a2c92071cb271646166458d859515fa05f407187970ce613ea0bfcb271646166458d859515fa1a2c42a818d0afa06b410d817d00aa2a3c34b86fe82fb1a840e1817f02fa167a5fbca4b15fa2c8c30e83a315c62c6429b838f009636946e8819d0d8e364c10c8dbe8b3f279c7018a9e8ae317cc3348e908323167c5918afd0d16292c307855916521a8442a80f1164e0644330804b17ee16ac2ad8c3f0ae2160462ac78b0fa61ed434c84e3162130fe5938afd09fa2c442718da88ae32c9c5918afd0d16292c307855901e2086410d8571187e2cac29c8f230fa21f643e987a90f6a1e4434c84ad0afd30fe5938afd0d523cf427e8b1109c633625fbc68b0c1e15646468c8b1b5a348c79e8cdf0436366c2c0819f0f16005c3e983a10f6a374c2568698964b0d446c84b1994962bf459183a315c6023c041838f19a9115e04e84568b3f167c57e8855164e064427e80e39646166458d855b10aa2c6434b8d971c5e067c3cb8d87002619d433980e3153e09f467c4b198ab6363c6db879709c219cc57846ff896211ac583459f9646292c0c6859510aa2c9c0c881ad0b32070c58d817d047a279a2b8ccb518aa315c79e41918b662c640ce80f100aa06442cf85711b59167e61f8b27152234345fe457181e206742d98f39035b2c8c2cc8b1b0ab63634799857d09f631fc6d2419181e206740c88c3f164e2a446888bfc832331b4078819d0ae2292c0748d8f0d2e13f46cb40e99646166458d859f15fa06b4049821b03222a3c34b8bf70dfe03a468546ff90ae214c01d86dd0f821bfc5924bf7814213f466c4b2590a608f415b817313ce2a7c0c08d46951f3334545c0a11aa915c663680f1033a16cc6878bf7151e2c942cc857d1a2e31545458d1905620e8451f83690cea15c25fbc19317ee03ac1598d169a1f0acc6c74c7f8ce60e841b4857098db03c40ce85b318da30fc5938a9117fa03ac6874c6d833a16cc6368a4b1b36086c66f80a11afd115e1d4845698db16cc79a4b2581d629da58cc19d163231b45928c7f0206344e7208d4e98db2c640ce80f118fe2c965268b25048236b42cb8b1d0ab606746c68c6d0afa36941d183a1065e005c1ea83691b46179c2b88575069619d40e8818298ff31fc6cf8d1298ff36546cf8dbd054a348a58cc19d163231fc79981111a9d31fe0248dd71b2a3cec2cd8627149231fc63e821b19ae3cf6044806500ce179a79dcf3b022235fa79dc2411e752c660ce8dd71e7a3ccc6d68c6b09f6166c2d08b190ce615c42458daa9e7b375c79e859b0482292279ec24109fa3cee5228de509c6291a6ebcf351b3e03c40838f330c4e36d434b8dd69b3f367c79ccd8d1b420a9468a4d9f9b2a189c6da82a51a3536566cd86271b29344e6c58d9f054a344a688c19301d63442686c0eb03263432687c1931a1d3cde2cd8f35856636f2799cdad1b521a5c6d049d79e66090412289d69e672a4c11e8a329e632a5c1208c469e5f10f421d836d07413cb66498ce1025633fa795c47308ea0062305c60b0b013ca6052841d1e4f019c0454f258bee05c40f34f238c1e1a143604f218792110c20b4ccf999e086c6c84f0980220f5c7844d2b88da12820adc11102b5341665b8c8f025632c265fccbf1a0a04dc6954f1f9a66341c09b8cc48d6b1a8435a47879bda1e1a78ec5590c1e1a3478e4f1b83963b4619e8f1a8aab15543e2ced10f893c760c985809e37184c770c6a11dc13c6633485f30d5f1a843574f17879a37d2725c0430082056231dce4b0c7537be6f7835e8d631a843584dfd839637f278ac1eb0bcd3c4e67a8ca5025634da770c6af1c963b823acc7a90eb1326629586b88e4f32640958d268d6b1ad43934f118f9e1cf41ae4e8f8d423a3c3574f0f83920bcc7694e5d84c20abc153472b8e5618fa110c60f0d1a064c72e82208e171f4c3854f059b0615946d94bab9c3a1cd23c7c74f07c11d5e3c787bb0ead) (ReplayFast.packedGroup 6 0x19cc1c28e129a2f2b8c071854116221a4c7438b07159e0f345938c57965211fe33082f71dae109e72686b081c7038c23f8ae3084e315c59544278a26343c2134d158a26149c290852516562bf46878ae29a23198466bc5f918aa1f1e72686ac868f02940474213879a084c6fa40e381c6292c5918cd7068e34343e38d0f8c3a18ea686cb11164e2bf427e84e31bc50d1e2208a4b08460d1a66ec0af02a50d1e588834716222c9c29e80f115fa13f458384e308d6336468e854d026e1df4740850299af2c9c5258b2308c22b8c02580a5010606742d98ccd1996337c66e86970afa336466a8cd3897613f23c8c6d50a990d1e59583470f221f6c636c6d50aa13156235821b87961402109c7730eb2105a071c0e304361a4c10985130af21874571847f8a622c1a109c213165109de52585790c3a2b8c0418cdd011e02846be4213964e19843508b230cfe086c0718a4b0c1e156413b8b1b0b5617cc2cc8deb0a7a2b8c5838083079a337c356808f0f96028c77182130ed509de10d80e304ee2c443498a4b0af237742e685db0c3a2b8c041844319ba2b64047809f080a0e1414f84ff10a509de5888b270cc21a84591867f0436038c2ac853d15c62c1c62a86750ce62a7c57884ff09ca11a478b8db70ee21d143d8827708fd31565918a4b0c1e2c9c3308b1101c6086c29e8ae3010633e42ad86930d523154578846d0cba334c709829f19ae31b426b4cf98bd217f43568ad90f961d647904cd7870a122c56c84431bb5334e5258ae3010616cc02581bb011e335c2218ad90bfa381262acb11160e2c9c3308b230cfe11dc2728f1709fe37843b88ea70a161d343bd85fd0d32165462a4b198a7a2c6265ac3cd0a0131b606280ec84372cac10d8c578a662c1a547c0c301d9086e5938a4b16560d1c591821b0bd22ca43308e908437086c594457182320f2c282421b964e292c595834716461e443ed86d50cc22a3c2b88b1b1622086c56c8c550ce62bc427f84e506a2370262acb11164e384c1c28af1164b13942a74b1995c63c5c58342138b02084c6d64a8f964e19841a38b230f221f5c3a686850b2a16ac2d9869903762c442728af10ce605f41c28ad9043717e4748414f8436053a429c4d309a211d407647d386ea159a071c42701c62ca2213c85315f9038e0718c8d164e19840788b231496183c5478b250b322c6c6368b23164e166458d8c8d1c56292c42c8c550fa6109c1d18ae31632020c0518cd4884f32345938afd0c3a2c4427e84e31b9a0e8421387d1002e334a3e9cb27071a15f46c7869709fa1f4a62ace2b1646315c6cc86410afa384c3e88dd0964b2c9c57e8d23164a2c8c57e868b18aa0dea5fbc4e30d312c9625684fd1bc92a3e3308e2b16462bf40788a4b0c1e2cac1a387910fb21f5c5928ee30e9a2a3c65a85990afa2c6c5fb83a3085a0e8421387d1002e334c2f48e9099a7156c709817f0c8619d40db85e703d2060a65ac68b06f61a642568d22991b06fc2d94c7f8c3a15e2636c5ff04a9315e57e8a4b164615e430e83a315c60e3c0418cd3187f028c0474bf794962cac1a383511b7d2c961a38b24951f292c3e3cb2b068e1f1a42bc119126110de2ed843690a714b458340e390b2038a3e9cd970afa37323e8c36907411f1e1a88dc28f830f2c6fa47bf8d4639da252c6a709490b0635182c0842f185410b47bb80663cf23dcc0091e111ece19b8ef08f5b1a8477e47a98d4237e23d3c6a31be108862ac82208f3f1a2c763479d8d523ad23cdc5ed1cd51e5e3538e0c8c17156430547918d463c8a3c5c6a71bf91e163528ed88f071a8477a47798c1239623b7c3351c9d15fe3518782859f1a9c16745678aae159a06ac01f01a90dee2ac857e82eb00840ba4173804205ca1bcc02306f10dde0118376810b008c1bd4073803a01ca038c01d00e101d600e8074805b00b40424197805e065a0cac02f0329035e00f80d6872700c41c9439580620e521c8c03107211af635186bc8b0315642c0463f8fa618fa3b1c7d30f151d2e3e987628e371f4c38d46f98fa61be2375c79f0dd5099e3d982668e871ecc3a147078f661c1a39fc7b30e951c8e39f87228e331cfc38c47098e7e1c2237ec73f0df91bde39f86f68ecf1e143b346fb8f0a1bea37ac7850de91dae3d4879a8ebf1ea43d3474d8f761ee238bc7bb0e2d1d163dd875e8e671ccc3a247418e661daa38ac7330e991c4e3bc87128e0b1f043a046e58f7e1c1231fc7ad0c7d172e3ce85ca84cf1c54133403b8dca00ea371c6e300751b7636e803a8db71b6c01d47658a660cfc08e82cd0c7a1a8c16785c90c72170c36087d50f8e1dbc28446ff8d463a7a165c6a705950b4e35382d2859b1a9c16642d18d4e0b42356c6a10d591ace35086b28da31a846fb46c18d461b02282c6a50a09142635285088a031a9428045038d4a140a283c6a50a0d15a62ab85688ad7155c2b546cf80663c9a366c0351e151b2e0198eca8d93187c75b463b8d523ac2311c0371cc1167e2ad8796853f00e414f44f5806a13d22c9c6ab1add109e01c84268997009c2654591804e391a0ccc0370331066e01b819a833f00dc0cf43a180720e821cfc039073d0e7601c839c874700e41d1458f8d521b322c6c6a90d95162e35486ce8af31aa436445618d521b420cec03703390616014818485db1aac176407d804a))) (q (ReplayFast.packedGroup 6 0x2e62799cf090a053cbe33086ac8ef719b43bd4f29823226fa793c10101d93c8e0c085729e4314344cb8673070a3b7c0be818115693c2e0c9821c8e431a340c98f1d0e420a9a784c11d0232252277ec1191deb13e435e4ef18b2a0e22727c3411c9d3a467488b469c0f19cc7034edf86223b6633686b097fb0d047278bbd0a7a2ff4075846b1d97052c72385029d8f072417f8ed29d771d3434e421f8106185410f4e5f9cbe3bcc1724eb981e613d406282189d6f19843358bda9d6b18fc3e14eb18f86172475385049d5719846b74ea981d61a3c75c4e9f879a020c30a84169d2314f45ae4e7784ca0b32735ce270599398608380f09cb311ac29e8bfe9c9f0f340418505029a391e37e8776957f029c20242f99c8e2afc17c8b7a9c8f0c441808aa69c870f3c2a04e2f83660672715c04b1c1b013c0a94e0b8c3e075c3ce4e03809a05626fec5c90a1137e672685049bef043c1614df1861a1aca6f5c04908c5377613482989baf0b6409142018402179a6e9c10301d937360c08dc38bfe05f26dfc6210bcd36f635e8e0b0a9d36de134865c9b5b075c1a84da5856e0a0a594c67d1651368e3ea86d30d59361e2f986690d5934560dd817c99f307442c94cdf83b6077412c4cd980be01ea42bc67d10ad2b662348ad899ab0e6c21a40e3962234540718e9c99a31a4430b8578965319845714b258bf60c2c3574ae38f3214042dd85c10d5a1c4435c4ad98cd61eb43cc85010faa2b6242bc3330d79038e58880e30a262c1c5718b2b164e2ca433e86610f32215c73a4af189c6153a571c53d15fa11ac2898b2709c6337a56cc5c10d712b3e0aa8d66949716541c6838690b3137434c47918e221aba3b0c167030515b66b784430f221f3223fc6af08cf3b7416643a98bea137c337846706ea11f41f087510ec10e5e35687c31d4e1402119c6170d220edc1e283868427185c3488577070e06d42da40e395c6038c58885450a821aa43488617042601340288053072e0e1c2bb83c3078a2c9c11981990752004c323841181da135a119c0e30d22185c2bb8eef046605641eccd751ae2104466443a995c6038c2ae8a4b011e06640418cd902d61394592865c84272ca45718b07162215142a080e31dde2c9c25386170d221aa41e685130cc211fc5258615010621641d4875508320e34109838687531b4c3d686ad15e217cc3398b1a84272b8c52580830c2a2c9c3308b0701c615ec2ae8577036a06642da8017001e05a42b18cf90ada19cc04885e719a22bc466a83d904260ea41b3839507b61d24382837890b32b8c52580830c2a2c9c330851301c6157442c83871b0e15da42cc3cd0a26216442a838d098e10643aa8e810da63b5c3568d6f159e17a456c82df1d55361e5718a4b01061854593866101c615740da81990b6a005c007816b02d2058c67c80910cba05f42f38cdb08da0fa41754d19836a066223fce8708fe2b3a62bc7cd0d592c962368af096473a04280477b86221aba071cb111a2a1dec0718051009a054c6be4b1986ee1ccc01d477b96521dec68c4a9f8ec61ed23bdc51316461dec29e8b2b160e361c766477b8a8a1dec5788b271622038c0298051009a21543498a9f0586315a54fc46d09e2014c028804d0b56390c1df8673153d1dee593866116221dec5958b11164a2c8a3bdc4e5164619fc28980e300a601343bd8b19055a1dc462b874d0b2a1a621c1c5fd0706384a6c6c2ad052d34360318088953f128426b80bb01d91d9e36987b684ef041407640e38ece038c5888d15164e2a7c595827715fa343427181131bc509de3498d3d04ed348e0e085ae8ecf144c0718b110ece2cac54fcb231d9a1f5436987d70e9a1a141568b27153e2ca2146c28d057d2a7e3308d6f0d3a1a6c56c84e51a462bc23c9c6630b321a6a3b3c7671a311e3626f87ad1dbd1d9e588876716511dee28984e50cca2c6434e874d0ee11d9e583853d15c60f342898d8d0eea3a9c3e6877b0f0615444f3844315b218043b3865f0cda19ac3348a9f15e2381c58d47678d620c3449844b7879a11ac3c687931d021d6c3b38509083204dc25b4d9f83ae0b926cdc063012136662ad83850942030406f47d38bea1f4a6cbc181052d365672686ae9b1f17ec35740e381c6346657e8b0708d62c4459384e31a2a337e4988ccb8232363a3d6ce810da61eb2592cd151d9a1f6c36a8b2481c72c4468a8b2301c6013c0248b270b66315c5958ecd0faa1b4c7408b0719962bc459487d50da619843568e690bd217cc56c8d191635332e3d68b2898af345462b8d3d1a1e292c0478ebb15c5315e349853d15c62c1c1e68ccb1d0e315c5674ccb95c62c8c525819d011e020c6658ccd19be15f434b8cd5097633626c9c5fd1d511b2e03186ca9903018c04540e381c62c8c5888d151902343469e8b2b1d9a2ca45838d151b0f215c27c4d3d8c3e18ea68bc61f0b15320658880e31a2e361c57e8b2709fa138c6c984fd15fa2c445938b29160e138c6408c830c4234546888ad9079e17f42f381d7159e048c08e8d3c9b272c9c5918b1b0b5616646f24d8f8a061db42a74d8781c6345c3108b111a2a2c8c29e8b2b160e3b345938d871651363642b85049b0f1f5436986611cd213e43568ad9023a17cc2fd83cf159e2c6c72f89e69a2f345c2a24d6f8bf21ab2691c5950b322c6c68dc5fd1a33) (q (ReplayFast.packedGroup 6 0x15c04984531a9e32946ba80951992275412d8f9b00a6013c0df81b1037a107c27e8d7f1a9635546b8857d1aed015e0aa80211f42015c0ae8cc882eb013c758415d827e051469b84f51a15015e0aa8057194901ce20e861d0bcd015e05189d504b606f40d881b7037e068412a81df02aa35fc6a38d4b1aaa0574374807300ae02220aec7010e0e05740ba49d58c3e08b42c549d38d2e148453c457d89521a5c2be8bf8903b1904327849e9037044470181948e67272c4ea89d309c6166c6f246f38b9a176c20346e58c023d4a36dca4514ea3cdc53c44518e661bca0cac11109f900860aa802081ef3874016c73506bd00860108d3d1a1e00b47d1804f048a092c12482411aea35f46bd8e41089211442a581c1036a06ec40d881d1aee35546a58d4702ba03dc36e86db1c661b940b982af03293e8e016802119a235d46be8e410a9635dc376c3c50b651b9e08982c2805b0084122824b048234f4687845b07b63bec6be8fa308c202940558cc9194a016403986e70dda14940164fa39afa0f0c1da83c11afe35dc2698f791aaa1a5c540851714d13bee029804b08c10de62cb8378804334f468780211f363bea010cd3d1f4200842298e0d1ae9008669e8fa1004238346bd40219c1a35f46ba8e0d04aa077c228854b1aee008412d80a3199204fc0a28d371a16065e06186cc8043013c0d081bd037e06dc0d88d551afe351c6a5802102ba00bc07b86dd0db638cc372817582ea05cc2cb82af032d03de07d80f719ea342c05d8f8e9c1b02b4706825a9f4305546a74f9f814e056a7cec48f09fd39ce2f68e729df73bec6a74f9b816211847ccc05304b5347670b8e97092317b433683070d5d0fde0758f591a390f9e1f383f70bcd121624284910cb93e5e064865c816b02d406b456f835e066206ac56f0b69000606a800100e13e5625384f681c302f40704f9380ba01f27c8c069024100b602c802c9f1f123c0704f8d809213f27c5c05b013e022a35dcded1c3a1aea7c4ce651f0f37fc1654e739ce61ab27a2ce931e890a0613082af05013e1628c8ef49f071d3434d4b298a562ca24f9c9f306162dc2258c68109c614542584f818cee09642504f7f8b6e399231cc63905950a76085829c9efb08b41a84f7b80a2014c1614f7780963dda7bcc10505853dde02482c28fa30ecc3e84f758e9a1f5a6d6c1911b5a08627b9c5fb0d653d9e0e881ac9ecb1c443584f59820603c27abc0a1011d3d1630c85e69e6701740904f0980c60482259c09f0101055e25981571e121f0c6f68f3281a7034c1414e0b8656382a0abc15709662fa46038f090f9a1b545788c1282af12cc0aa89971e12143c3e7873d0a7a2ebc3498e8718ce29fc19780831ace055c66486c7143202441e98e6c9e673d9460b4f218692075c743865105d93c2660a8997061a143c3c186b31e3228642f48f2118193afe33086b08de3137c2a7456b8bea15aa375c6eb0de13ac6024825a9d37075c17643e387960f8a276cebf09d93a4633e86bc9bdf37bc7af4e0b81d61a3c7b347698692382a276c76909d939ae15f8d529cb304747354df58bf21aca667c7ad1ede1f543ba86bf0b8237d2360c30d1eb1188e06180ee896712cc3118c2b199e2dec08e83251dae140c2e485c1079a18dc31e846b05a62efc5ff8ee50a7a1f743608c4a999f188c6678c4b066615140718f5f0fba1cf462382b306be055428789bf18ce359c1e7830906a228cc3108e6c999f188c2598f290a0639647ab46238966188c758862309663c2479985050c7a11ac1e68e6b1d212ff631b85c10a0128fe1978e9a8c47038c7a28bfd0d120d142a2857f1dea1f543ee811502321b4c39e8f730bba10cc310861906a206b417682ef04d2188c1b08ccf1c2e28fa7b9c78302aa143c4728c671d113d9e1578261055112ce3ba8f6709653dbe3ed87cd0d7e1af42db862f0d5912ce3ba87cd0eee3b942598c4b1ede2df47b8c11d064a1ea27b7cf45189512ce2598f091c9d39ae17b83251cd53db65a384431675393e0aa81231a6d12ce3b88eeb1c9e038c7a28c2b17fe11ac075868f0966138c6234e4f9c9e04647a289be9c9f1a4c743853d1c9d1ea617b87a89c9f038c7a28bbf1c9e2a4a7b5c67d1e753da633b865c9ecf1f6c7b2cf5f01c53d8e30c869507360e1a7b0c3c50b6905c60b886710ad13d7e1a2857e9ebb17241694eb19e6618f43198f091cea27047588b7c9eb70bec3c54f598cd61ac27abc505079a2efa7aac5bd0d5d3d4e0e685e69ea304741684f4f82e20a027a6c1191e9711a42814f498c3e0d242b0456b86ea15aa7a3c18105393d160718bfd065627047a1c15502323d0a70bc3071c2d3d06159869c9e7b0b6c32e4bfd81c6143c195815517fa04646b38c670d8e0d244808e9b11ca39b41e783d312d202440418cc897fb1aac79e877517fa1f3430f834903ae3a1c705864d0d260bbc2a083cf0bce17a42fe86af0cc219a461b4f3d8a0a0f34281846b02aa3cf479fcf411acd3cf679f853d1e7a25a25fec15517fa24047a1c30d1ace34dc16c8d6097fb1ddc37e814b01d61dd43e681551c9e2ff433086b105de3cfc29e830d12d13d0616c8d369e7f262479ec30d1ac1172e36b85ca9b2f19d46cb4f3b8d5a1c4435e4f398602046c7354eb18602046c71382d11d621ac279ac3cf19ab186466a4b998bf2) (ReplayFast.packedGroup 6 0x19843574fe58a7a3d2235dc32703921aea7f1c4290862179a77cc0491df103561df80d49fc3041c25f80ee9f1f04347c74fdf838206e42b94fdd8092013427d4fdb80ca089c0464e238162388a7ecc207041a02a403e4fd7878201ca7eac09f1f3b016c0444e378052009410646ef821a3e72056c0ad1fa11b7e0848e368dbb0fd403e429d857e0a7416140018dbe1b7437486ef00013f4e0de82c28fcb0edc3f24447888e13aa7e8c10902a13f3e2cd85a113553eee0808fba953b0acc54e45b1878a16c27e6c55b0aba16aa7e5c1bb04113f2628a846b0a051f962ae855f09760e823f1c7e30fca01527e3cab7055e2c224dbc9af137a165c4db4fc58faa1ca4166470181561c0229ac6b7174a14d27e1c11916c10af60e082bc9f830f0c7dfc0b108c11c1e302867d1cc91b8633a870689d71b842754fbd8bfe384a7ddc0bb01bd3ee606380ec9f6f02ec08080ee9f6b058c0c14457836206fc22b4d198aee34641c34fb382fa06ec7094f838c0208327b4c10d0b21159e33185669d7702a40588404957f02bc55f4de5815a056a687c6891cc924061af87370da61ac21cbc39712012b8e2ae8695120d274e25083fb093d241e2368f6892071ed434e48fd8f221ae247bc46b0e3523d61998f3a91e711ac3438ae28f3f15643cf4397872e23ea3bfc10301dd0e5e1cb851b11f90e5e1cb89028e371ab47268cb4872f23f41cb88f909c61c6a1cbc8fd072e11b447b84e50e37381c6f288ef0a9e0acc75d877e896314f468743979c0e23ec38d88f908d624142f684b1072d233e5928e711cf112c648288fb13a6241c1e383cb079a23cc47a861d09621904328864d1cda23bc7c188ce91ff1ab43b3c7670d3112c64e9890711f60f3447a861d120a240c38d88f90d0217b42358e0711fa138c35687c91dd61d342588699071a16542cd838711fd0e5e47e8515072d1c6e4e989071c0e1c6c289853d11fa23d44828fb1889217b47d6cc6d0d5923b63ba85ed18ad1ef61bd8699071a1374268471b93a6241c349858f11de240c7d688ff0b36180c4e989070d263794703831f05661a6c3de87b51dc61d7c38d837b1cf20e3446784d109b6074407386cd055209c4061826103220c544764faf87363d8c7d284db0aee1b340da801303313eb64e98cd1120d3eae08280f09f531d8c3e14fa78f961d7c3144d7382aa35ca636cc6d0f99274e4e988fc9f4b0e6c34a84d099331a1c64c4e038bfe082a526c5a10d3109ee13d856893a7274c3028e030d721f543698a4d120935162ae8d449f470bdc23f4e058ce638127c1c30b0bf6381c7c18907065a2c9474787c311fe37b470e857f1e1e23c4355865d0d2a23e429588fa9f070c2c2fd8e070d5238f432e88ff0cf6240c15986af0f921d3434d859b12013d4e28d854e9e6f1a6c797c74d0f493c8e34a83869cf317c473c4eb18eea1f343594e6f85660c847878bab97560d72720c24506b938ce0e482ca9c0f381c4824e0f8b2a08ec3154e078cc2240a701c51911f5379634188ee9b1b18047034d498fb21f5c3c4874d0ad21a6c0b78d8c9a83194414b4d1593aa1f62612c3331c1e39925fcc5ed1be129d60c085ff040d29362f68df1149929be7c187d6949b17b479789028acf16842b34a4982223372522cded1cc91e6e30285190f361ae2505c3010d6527563af862a93a71a2447749b58cda0bec35747479cde1ae2399c38509451c4e17b86b28e0f17fc79146db9cde18a2228c66b0d5910f64da8c2485573c740c987950e460aaa063c0c7018a197221bc05b013e01ec03e8f8b0112102e1e786210dc9100e0508150874b17342ed8404854b102c2e98402849b0ffc1f685e681af0e9c1b380d708a20dda125c5ff0ae5092617482eb0bfa35020fec5d50bca101a0e1c67502f9057621b843c80af185c2b040538dc61c4c126402182aa35f40aa802119a2015c029815d1aea39042a58d77033b07f42d9415d8042015c0aa8c6700a60914354819d0c3e070c02480a501e205720e1c46108c60f3c372851b0a42282a0cec02100ae0904029815519a21aa4125861d18fe162c320864f038613f40278113020e06742d98d551a16352c6bf82a5149a166c52441c38482092c1248463079e319c1228d7b07ea0fcc1f785e7038616cc3998d490695070e0e18d150b55070e6b68d77048a090411d8d7f0e66384c0e7819f0386355415f81b9041e351c147856519ea128423d8a6e838708ec156835b038607bc6b042498096012412485b309fa35fc4e98d7684970e8c2308efb009216cc27e82c30e0e1b6a124c04b00920b0c6aa405380ae05540298d751c82152c1e28d7680a70e94029805100ae092c124815507820ed41dd8525058635546bb8d711ada1c1c07f803106ce008c3a347079aee12a46b8405782aa015c1ed844d13aa1c1c026805304b6353a4eac1550042291402880f11a9e27540aec15d1991291602b844d07b60554383cd4f1aea01ce058846280af0554010807300ad1c061fa8462812702ac23040739a9e02a40398d750a9635dc049825b0afb014c0fec04f09f9024e4ea8cc903fa13f4083815c80e702a463386a900e63324049861f0b1608941f3846303fb0144078815d828a342a049c0a90d52095412d8f9b03da014c30e83e708c501ce35489d504aa3e6c0fe81ed00e5015e0aa802119a2)))) (q (q (ReplayFast.packedGroup 6 0x358a862c12b1941430e16c8d5ca183045c85050bf806e00e42bb50bd84820d82560c603158142ee159835ea17314c478b50b78f9e1cf41af4a7f943208f453f50b586560d82859c6751b6d087e197821ea163046409945818c06166c33f85809c832c9474b8e40a15f17fc0bf50ad861a0d7a855c30d21530cac1af50a78b3619fc34d4e418616390210ed08f0439429606080e483ab07640ea80188c4b111480943e186ea19bc2ab83cb0bde1e243a8876b0fa618941f050a38646072c16750a1864239da00bc01706fe41aa84fc5c9059d28d63328a34a13b181c7e9509b80a2013c2da50998bd616843144fd3888a18a23bcc5ad1fa50636304870f0ebe1de40c68e789e5f180c2cd8f2e8e1b087438685809de31c3c3af821d0c5606360c68ef09757072c1208bab059505b6135816c8d0b185c34883888b8f1a9c3b887770f623b942e382d2896f0e3c25b8684a12f0bd44cd416d839e05b2737c2451cdd4256122836081ef03dc73b5093805200941025091822e04744cd508f831a0e22846c2f505e623a2845c3cf080d422606581289e8f19d47a35087865e0d820a6c0830a62053272ec0a900fd32ee65d8d01028a357a670c18d1cb9324e649813119c233cc0a28cb09927328c64781451925421608580e0a10707441348315032133e618a8cf8a10311a429883cd0a113ab63038eac988314c43e04a9f83262a7a560c59b0c552a865508ac1055e2cb2550c2b3154130e66238c390b3231021fec5a118890fae1f583fd0bcd3a6e1a48e9aa0ff11a483ec3cb0a0d3f6615f8d509cfb3f6402e820c880317342ed8400958718243154a95802239f251ac68109c21a722b9c59502de15ca4ecca9513b228d2551caa315860abc597439980720e6400c507b81563ff23b1c7630f4141e62d68e48952b091411e8a94a0ef032c0904aa3856e0acc551507588d2141a4ecc24113b141ce6b586cd09b5384e7d985b31c252a7e33f86030b36160454f869a9e5f39e4797903295430adc55050718b76141a837c2c3053541b6051825ca0d705f47d981829d5f0ccc29c8eaea0d30cb46874c99866614cc35e4b23866614cc35f452b993211ac2958b230fa93a1674287a080d701ac0904d418c823502833c5950c5541960eb8592a0c7090468a50619b360244032819082033eac07881010531417e334905d1e5e414a30ac615047a071c2e5505d8b423c9a82dc16f20a941663448ded1c3a39942e18ed2a0af19f43448af2a0ab17cc3348568a0a7168481950518cfa198439b87350da637b47bf86ae9e4f182479350338d0640ca827c029008a009c02182c3052937e61e58df91b0d413614e829682db05dc0b65043a0861aba825c533023239d22e5c3cd0b96087a824c5a1208f29bc3834d158c0a17ac38385a11a29411617b81cb1e32410e76e8ed2a0830bdc35787c31c3a0c9c3448ed30b861e4281fc533023a1afc35e85c30b8218dc252503d87720e72762c2411d8940ee007801302413cde79b862aa06f0d0c7a28f750e0d3c9679287098e121f3a3c8c7911cc93d6e4da8edd1eb5408e2cb8f1c9e8b0ac4341869a9b3315747a247bf8ce636622acc5590f7d368e2f68da2a02317b481b4b19874e2c6225bc531096d403e2f690109e4f17b480746bb85e61aea47ec67d11f902ee05d8f268ddb0704376419d878a0672155c68d05553ec62928fb08f1b14543c64fef84ca40ea68cc6171a31343e3028d0e82af144c0ab4fe58a4e3d7a3c9c67f0f253e5e1e98f969f03036c7c040d5837603523cfc6931fc9159e2f585668d0b18343cf460b8d0a182a3b7c6a70edd23c61cb88f09fb7027c811405b80b63fba6e6c0a31fb5015e3488056876719d46e6429f87660a7a81dc1c906720b2a68cc6911a3140e618382411e2212426d1cda31a1d405e1369016a06f1e44687503597a217b45ea4e5f83a2187c1a48e5ea0670acc34d4e9f8a623a7a818cee50f9e1ac2817c11b0a0940b61598aeca05716ec282502984ca2bb27c4c5b70b7a3e22092c1bd02490e2e30d838a810302ac04050278ce615d2812c3c109f5408e02d8f8b0c420222810c0a50846320280fc1bd02ea0b0a80ec0a91ff9406e0518d0ca033084c2d54e238462179a0dfc1bf1c4501a603580690bcd1b7605586dca02f09ac00c445d816211722b7c1630add40562fc83cb07c136de3558db69cdf0bcc737501387920f82808c245164a39c4316500f848218aa1dac3b5073d3e36354861f0af219342f3455f809a3e32174c55f0ab60ba27fec05d00f523f633088fc9f2f01dc1b5c1d300d902d607a80b485d70bac7fe836b0869032e0658f96a01b16ac702c5fd1c09402e0f885e6a0130edc02a4ff181423fc236ec3f100f9083e05586dc840b08142ea820ea00f0f1427f4f81801a002c00280131f013fb60888feca00b044c801c3c509f940060c18fbd030d3ffe1fd807c9ffb0da41d982ea9ff71a4c29e8fe89ff3070402a4ff78222100a7fac05b013e01f22c5c61d0b153fce1e084fc9f1f02f47c74ff1800a002c02a427382ce09ca58cc03106ce2c62030c05f00c2179a7dac4bf1fe106be0d78fb49fe3041c3114fef813e01ea7f6c025014e015220ec41d084a179a7f5c3c108c51d261d3836707220dde1bb87058e0a1d227f4c61d0ac13e760ae83cf086a1bcc3108f9c9fcf) (q (ReplayFast.packedGroup 6 0x24068888450853b19d44808b1d0cea24045ec829d061a26ba14ec29d0cea24043208aef12ea1f3c39e8c371d0e2a3419490bc95df19d44808bd90cbe30f41968f7f186d0a7633a890117b2197c5bb829d135d25d65ec865f0d610a761908265022e0a72480c67721f219d45ec8aef0cbe24044ba4fdf8e7a3eb27d7c6191f5d3ef683f8e4d0dad3eb615990aa9f53114428d91109f0b2ee474b90aa9eab3a5c85648ff8cfe17b42cd88fe8b0317b42c08fa90d592f6633a867721f22f62791c6110a5e1ae20a6c32f029929be33e8a6f22313bb65ee8be10b422f62756c74d20662bd261dc59b0b2e30ea6dec3331b7939de28d8f4c9c33187421a4c57876e0e82378c5210de12d8e2928e18870309041c046eb8dd62d8a3e3c5f90c6e18bc3e3821a984b19b47d849478cd23eb2375c9470232393a05ac6eb016916de73890dc89f313e473a8f850d7e1dd431785b718ad1bfe30282450612309229dc53b0dfd39be1e18ff89ca719f435c4ad98a322b62710c6d30d6536fe31986ac8ae707e480e447b9ada35dc23d8cf48503199c38b874d050215cc3a04d49a16e3c626a0c00d0092037a607c1d71b7d0b0623585291969083616382b3005a08346a48321181e0d7c39b87290da63b4c16085bd14163072607cd41181d352615f90fc9a8300b44e089c70cc223cc3db903320a64342607c02d138239bc4754a1d8b2a1d02479c2f711e5257e2358e2091e71ca43698f551da51d9619f8764802f17f400b47f785ee42323e9c33120c51ebe28c88f28cdf156c859456b8cde15aa36bc66b1add17de33787d282e317dc0b8469f8cc635221c3c5950b320e1c62146658d224382318c5fb0f5d0b4e19b82d28a9b1df42a645598c0e112431442238dae088a255c72908cf072c16543818bde3ab2164c6070892426214ec2f708ce1ac2106c2f505ee271a030c695202100b6030802d06721c1c7768c14805b00b4030c2f7211d00b63ea872905663c3c01680f711d100b63eb874d06720acc01680610fba1cf417a835e80c326c4331820c805b01841598fbd0fae1d3401686e11ca6165417a90330cca25f2030c7d50e523c3c030908d143a23a2030c7d706721f543948c0f00c20b044d8866305390b0617a8e76853b1d344d8820da0a626fa030cc0f04ca1a0c19c87d70e3e0acc15480e71f7a1f54740874d005a1b846c68e530b2a0bd4819869f12be18cc31884dd079601844c684ab1e8a0b244df85ef058101866c6895f07961fdc1d9802b0dc216541c085ff0302156c33b846d053a365c6a08655202e156426b81d313721614030820c853b11b47ef829d0ca2435c26a4c0fa07e198c60782b31f7a00b484b8e538fba1cf43ea87290672394c791835ca07f1f5c7de874d206616543708c0f20a60acc07b89be9f7b00b415f82b31b5e0bc617a82f1123d3d163948e811e893d763398fbc9e77112431648598ce6346c1c2859510b2126a707c5191e7529d63708e0f14e93d167ae85089ddb14cc77647418cce3d12381c7410e0529363318a4c970711242268b829bff0ef425147658eca37fc81f511d85660aa2884c29f0941423e341866103ed416e28c821a9cef046c73b402d85de0ce41599059005940461cd84da943b0ce473b8fef023628720fbc265067244220f4c1e903ee179a795c12f19493c8e0e2823b14e90e667958e7f07320062701c1d11c0516e623485b8840f08ec82d82069d8f186c7914a45818a03ca3d7c2ff0d6a3b1a2dcc7af0b7216fc52286ac9eff18148084eb58c2e1a448474a4b8bda1ab23b7c5571d6a361a396c3c90c52292c209472b818e03ca353c76f0e5a3c722e3c6051b45171619b82650d4e11a408e85c70a1217242e2872b0f2d1ebe35087af0f621f543e48f7e8b8f0cdc132811d0b8d446e2cd837aa23319f4759511780d2049a88ac58d0b1e18742a04f7f9efe1ab21ccc39906fe0dc2305c5990c153b4617f81c90bf63b42889c7c71e2d307e2d08c1e8f170bec3c551119c9a3d2a887c11721454436349865c8f4f0adc33e87a696e70c941998b72a2170a1c32e4f0b838e08f478550e38662441a512d10b144a0c344704be78a722f9a4f9d0e313e5029e0538e30a2170c2c18489a6a2133e2482040f785ea0c8408b80f6a20f184c73251058f8637b438351038c0a17b43c84a45948a1f0a5dcc30d0d611e9e18187a6975b2ee429d853317592ee6605853117711e2e818878a9ecb184c198830d1eca3992880c5fb06161e4287fc53315b111ce1de84fe83ab135426986530cae11d4239803903a943f618b8daea10f1cf484350fb848239ca7ccc04d1f3143e623b90f78a1a43d60aa8d7aa1e71a4c74350f18f8e42e2877ce470299240618682b306562402866d0cd05d943b616e85e683ab07542f350eb822a3d2a1ddc3cf08090b9e1dd82e6939f091412089cea1d31b547a9508980d24222873c1311929353612a8d4ca1cb0acc5664ccb8a36332a871c2f505e623826cfc3491b3d438630b8386a1bf090456150dd8482182431650db805600a40be50d986560d8a86bc5130a01435634984d0953b0adc54e50d38a2e3c5a7a0c6831e811c6638c87cea1a3165486550cf9c9a361a710c2f70d420c84132868f1c4143360e8831ca1971b844d950c9823a045c4ce41ad85da06b4134831ca18f17f420250c3a186) (ReplayFast.packedGroup 6 0x172e4798737064a42ea2e2c11d1ea216de31e85028b47046449e456b8c7a14222b4c67704ea2d540008af5056603dc4be4557861a3522285cfdf0f9d13865928e971d810a866c387cd0daa146c5784275854209d4000829d0cee25e41868f190f9e1cf47d680e2854319dc5ee827580020a7433b865f0bd6168413a82a121be3ab43d242a184ea0004304829d0b42197c87d427584ea02e433b86411d0e29ca13ac001053a168433b865f1b0e1f243a682750172190474340b9a1f219dc05c897f17ca0a84000829d0cbe0c3478c87c90e9a40cc57b44b58d022fda22ac60708a90e1e33f87bc85430a7433b80010b4202e45ef8c1705422f0485c829d219e142a150c001053a168405c86410b32310c30c8387071a16547b18c010d0219dc5ef84e10a16305c23486a10cbe361c3b787c91dd61d3425a8a3505422caa295c2b31e09142e05c8001053a168462544e78a4a2eca151c7cb0f923b8c3a6860b05461e4a05cd0f9017113961a2910089bf0bdc1938790896f17cc2d08d870903181433e87cb0f921f0c3af874d1bda18ac34d83590e0d11562d08fd288a30c344b940b9817214cc05c86770a4e2f1a13ad0331485099e2d08a6e82c319dc57540b989be12dc285848109ca0004228829d0cbe1f547408f4b08d214042e085bb0aae19f435187d70f6202e478b87c10e9a1f643af878904ea3ca42d0847d0c5218ac2b484e7013a11540b0875d20a6099a285c48100020a7432f84df0fae1d3460a905316151396000867d053a13942858f190f8637b419386bc8a171394000802d0eca2c2a277c02d1269139617b8001005a0bd449a44df90ae0002228c451096f000433e86750cee197c24083330d7a1f5c3a68af51dda40ca240c0010cfa0a7432f85f311e911f633e91191eea2932228c0010cfa13946de44198e221afa1f1c2f712950f8635f86bd0b8618e21d4c5030c7a396210ec155042f146c69a4001842e304c10e80010cbe0ea42e38b0887530cb45844229865a2c9a10ecc19042f000433b8217043a2f6c6148ad90d122c9a10ec0010a6608740008217053a19dc6c387c31bda415c759421d842e000430287ad0faa2c8a10bc0010d460a742ab867717c2311c61785eb0c0a14641148b9f043a2f0c1e6844921a614ac3b9877518061d643af876b0fb6104c2ac82171d9a0e342ca8a971d8e3112114c5eb06ea0f2c3e0844d0f1d0876623829d0cee19d410e85ab188a165c2868de8843b18640008c2f0a32311c302829d0bd619dc5f084690c8a190c320821d081628dc12282291cf20ea43d042298c3230bc5f0859507c20e2460184d9165a137c6d4832d0452370210ecc470c0a2a5c79883310d7e1f643ea870f0ebe3a0486f85010b2a172410e43e18b2a165c7b18c44875337b45914221865a171a0afc6050d7d000614e86770c8225d40af85f3044200045d08bbd1762361c3e587c30ebe3a9c76d8b491d0e29a419786091d8a2eec30b818d19a2280c28990eb210500061d4815f000219dc5e9846912ea0a743208c7f1b0e144c3e18ea70a0604644d243a998120006110829d02be17cc00089750cee191432083a90c3a31fc258858d0a260f845e58beb08a21f1437843e18c3a361c3e18ea707c22f142358503023a2d4c7448349140e28fc53843e18c3a1e3476d8b5f1d120d245098a3f14f10ea65d084510f863a9c5d88e7712d5088614e815f0be619dc32f822117b643c46094221853a057c11084490a4a0b9e2f98946844319dc5e9897502be0b9c1f08241065e020c14e83a90a2614c46688b091822165c11043a992ea057c17383e1053a17cc32f91130482020c303829d0cbe361c73987cb0b2a165c3878759043e172420c838d0cca3042173c2e702be25d414e86770c820f8c1d48e8716a50f8e4ba86411d0e2dba1f0c29d0be619dc32f8a7121e22a02173c29d02be17cc32f82e721e2304c173815f18120a741d4c5f30a4a1124636845085cf057c33b8af3066e09945e5829d0be6197c08e8fa283531a2c25b415f988e19dc5f089751832057c0d48f31079a2f0c2588c2f1806136426f8d771c1a36a20d4c67717c20a7462385eb12ea155c352815f152e3cc4304832f03522f0c30a85cb146e072c5bf9083022a43bc84041a9896230bc60187850eda1bc20afc67717c211a432f86410c3e3a1c2bc858d16fe2cb4289831f023a09942e28f450d1e1df460184b1185e2f0c2248550800325d414e867700022f846238b9f0bd60dd40af8bc3183231043a7862482bf057c1e58c1882bf311c2588c2f180611341d440018cee00045c3815f179505ce2db8d6e82bf19dc5ed829d0cbe057c5d085310c0e11148078df9140e045408e908316a5057e33b89750cbe190463f84b10a26335c5e240fd8a5a3152000c0fd00020a7433a867702be2e5c2858375089a371c1738dda82bf000460440fd9826000614e85f304ea197c234815f1182230c5ce837502e61dcc3b887750f121d443a287cd0ad617dc80a83e3090211f435783b10352026c07e813103ca00020b9c7c10a3630a20afc29d219e057c7a6815f0f8225720afc29d1b0e09d432f852d0a362e6c3e487450f961d443c484690be61a841ba83e10ad617dc1f1848108fa057c2d285a303c203f40b9870309dd25d614e867717c6313460d8c31189217ac7d481191389))) (q (ReplayFast.packedGroup 6 0x9fe1958e0883470c6482741518bd217cc2f690db116504a66778c9f025634c208fc5ed0d6503be76b85c90b89000e021804102a204a400080ef10ca11dc013802b04ea196c00184a081af04fc09b8d08816f331c09d8cb28007413c01583190766011402385b50006001408f8043058603b430f8041000e00a401584fd096218ec287808b09760f6c65f82130336068c13f8d0b004e009409b80b71a0a32e46588cc10fe60ae406b427f804e009400d8d2d196e325467f8677012a2c62094c8650972011402182c5000a000c13f8833025215e441b427f90ca12e40218045058a0c5c013802919ce350c13f8d508af3047469244b9894620f4157885a81df187c44a80ef0af1128e15982b7106103be013802b093a010c02380ef094612e427e40ef800a009c015849d1fc2392c43280030002228409480ef062e3574178c2f705e122860208005000614f4094808b1e3d2256013802b1103190432784a290cb0d2444088649117196c25048818ca23a1a432c1d7000a000c09082ec81df001402180ef004e009443288430fd203ac796486399e2431469941279102218c0028003024d218e440889510c6010c020888b023a056469b48958086011c27f80430082009c015815908f5172e17b86610b9522064398f2110e60d240eb861f0086010402280471dde38b444082388c7f1ed423c863e910300147844873a1f222521c8c3911142148c440471590ea146443943918a3214bc441427d84fa1a6a01dc36700762c6438a84771f2a0e42460cc7f19a20e8a13dc5a10c0a17cc33e8eb30fb223f4537878904f51e36051878c8f8324a4016893e8f7b0bfc357475d99161d7463e4535974614d23d6c10d1fe51e4e03d84048f1f123c286478d845a34323c2c5990b2e08a23b9c62b1ce217da3b8c2a1108102860508fd08edf2d5c57b820d17c51db60aa8c6684a7011402082528b830f342e047659e223c623aec62718d51d3e1e084608e8b0f0478047199a8e32940f18d4e8e0717ec7f346f19b4e36140f18ca88433433410c43bf847a091441442eb877e0baa35ac46b16511a862fc86610b363e9c6b7468b8cc223fa2a6c61d079e10fa240c5170886153410dce810da6086c3198d6e86af184472943558cc217b4302867d09021a2c1aa83571e6d1a2e24086610bda181433e8707208e1f641ad89d4890317b433084811fcd0a161888edf0e320a12288c65120e5034e33680d30e322ee2256ce890a2112a625484ad1a4119de07a8ce2807300e48044229982626f433b8c4904521f54369868b188d19de103851b137a1a84593867716f2099479c8c468cef19dc54886a10ed23c8436482ef02aa055c86146778d4226f433b8b791e86311a33bc9bd02360bd48518e27188d08a61038519045219da352d09f1c51190e30986428d170c34359868b0d611a861958b268d1719b455e8669186e3adc2fd85f9146236345ce46778afe2c9a103c207181117062988504840f30bc1038b6f05ee17043ba811d1c4a3b943e786b10d6618cc83846758f861aca322c6b505a118e631c8c288c873b8432186351f0d190e732862f1dc118e66188b130c0a17b41038b6f06721a2473287d50da626941038a0b16dd17de2f686ae8b831cbc4d28c09040e2dbc17a811b21422c4a1f0c2ff0bf6072439787cd02361abc31a82d085831dd43ed87771dca0c9c1f042079626081c3218ab8840f170416082691d3630bc5438207147e288a2e0c1550c7217044d285f71e7d190e15f82af02aa0b044d28d250bef046460445c196260b041038a231b5a09a455c82bf06060abc2e042c19812190c61882071446269418482c105b20d240aa8a87047a3532160cc2f134a190c6188115040e288c16087830f863a9c2fb42c1840e288c2fd83091d621a4c5f8846b0582140c5db85130b15190e29986390c861f5474081151cea30ba321c57f162518e61958b12840f081c617460b8482421c3e74207840e2ae458989a50622302408c82bf02aa0abc195860b0b8118961958d1c8bef04642fb85050a060f342358bb71ff62fc230ac32b1c2d182e6a982d91a4917de28985311fd22eda2e0c1551aa10ea61949038840f0ea45cd8569040e308a2b4c315210609a47a38d971b1a4212103cc09185e0ea45cd86011852420c08a831503a21aac3348d870f961f0c2b487891d4e141c2e083cd176e35146138597040e39ca1d4c3a91811168e3af8a748ad31f0c6f687cb1dc630a467c831f062a09a400084650c6e399c6188d9f1c7a2c4c5439023184d0ea66148cf9063e420c08a800107960ea42e785ff185e308c3348d870f863a9c283846508d636dc5f886931626171c61843a987b630a48418115062a09a40e886ab185e3ef45e98e7d02de06046118d870f961f0c3c48ea720aa41f42cb846b184e2b8c5f842a1800200a4013829a853b2e947864275800201140148027008641ba0b0c53d18fd02e60e883151c71000687c8161053a15a42f982750cee197c0008b4f023a0bdc192902908fd00062b4829d000205846c387cd0daa1f0c75387c90e9a09d433b851b07520a847a98b4d09ba02e45a183cd0b46141205cc2750cee02e4000829d0cbe191c29e8fa50dd616648198ac68753146c08e83a882c30584000856904ea0a7433b85f706560acc2ab893c8bef00042b4865f05ee) (q (ReplayFast.packedGroup 6 0x18a431680050d66165411d82ef204e424c412823f1015054e35b86390006208c00d866114961f0c6f680279d2a213200dc01b107619b40138d6f0f8637b400188291d2a215200dc2290cc219f400080031052184c00d888f004e1adc014802b115a35bc33b87c30b2a37b481386b902a622cc28f843d110d02e6001867d1055009e05c8027003600a44478879107620347028601116617cc12381e30cfa08a2123c00310520d0c42a41e38cda000c41486131eb61e4443682ef03a238da0a8c1cb0c8502e601380030082011443c880d04b6006c44780291c0a22cc334800102a2000c4148025040a02e41778f1b10d9009e00d8003004e00a41238001111e20a443c8e05116619a4768886d1c2a09a417782a1047a0cc40f142478036000c014888f105221e441d81c71c0a0c1c0c7823d1e4a22ca069c6610cda20f200dc01b0cd6000c40a833110b619f488387d50da62ee43f3401b8036091c41b8307055e098406987ec848f0cb4344866b0006010c0208045008e16e413088131eca1f8a00dc6890cd6000c00d8243102e3d943f4401b8cd6006a0fbceb30e22292a0f1c2ad0ec9078619682451dfe41a2093c029005617f40be401b8d120bdc0fb40058cd235ba001c0030036049c0028661164a1f3c39e830b03c22154159832d06bd078602280430586000c00d8127000a198459287c31bda077c0208605048a41a412e86bb1b42210c12184a2800b006c0938661000600140f082210ff907864068005800a049c021802b008a07840f186010bfe21e44598375058621541598db283c70784001801b039a001409386610cfa1a8c0128029041238dc11d82ef03c622cc78c87cf0e7a148c42a41e38086009c014802b008a05fc1d98595058a20ec15b8cf70d3631bc6d98d8304f218fa0f0c1cd0006006c09386610cfa0094014802b0c0a17b40f082091c6e08ec17785f70f221f2c3af862b0b2a16840bf832d109d0786001801b024e198430085ff096e0014001801b10ee1b5c3e18ded20d2213a002c1270036001400180290056200c44783550b2a1684857888c824f000c00d8005112219ac0f0880f164a1f3c39e87c90e2e0c2c2fd86a30086011442d82c30d124104196886f2202090c2df883d09720984141835d0f6208ec23c812683c3006c00288910cd6009401481cd045217b40f086d70d5e21ec1778f8283c308a400187c31bda41a442d4127804a00a40158d81194e078c6ce401b800a43e4449400583c200140938845000600b44308243106a0ac400d86630e2a099c43c400583c2006c2b1800504fa006c2b181270082011402385b508c600940158caf1b960f7c6ef424384d209d2002c01b03c2000c121800509ba091c1c8847d1159091e021804700360784121800509fa137433180030cfa158c02282470d321ed46f682a3115616d47b142a3800614cc76642478b2a16647b188aa800b198c00180270056091c44188af1ade1ad43e188991bda11b42508641000a22ac74682a310990016021800507361042123ce11115d090e001801b03c2146412382431189091e2fa86050b42113436d91188487000c28c801b03c2198c33e85630d6e01140238e1119ae39a43cd8ecd110e16d415c41e18036049c103887b0ac60104014802b008a011c11485b508c611347748dde803714ac09380030d46010401280290056011c00d8207116a21ec339817d0bd217fc114846303c2203a00dc52b024e11dc0018041004a006c014802b008e19f42e287df115221d4339817d115e17fc45684630cc220243028e73164a08ec12182470f921f0c378874d1bda112c34c869b223203fc29c84ea8b8b000c33e852b024e010401280290056011c2e2867302fa17a42ff84630c7621f440088790cc22c943028e730f921f0c11d874d1bda1bc434c854b223118ee3518025005200ac31d8677118a0786302844d195236146e28c7b0c520f740f08e848cef19f4013802b0cc23aac3e487c30e9a3a9c34c84b509ba1284232846d20b6225a31dc811101a3aac302844d1f4d17162958127000621dc45986050bde113431487a11bda228c2bcc519223114ae0938041005200ac0238595204e21dc45488b308c6113442788b50086011416182b31b69148e196835785660d720a9c52306ad049e00180291c0a010c0158045024e054c2bc88b710ba0b0c29545798006049c0a980291c0a15e445485a1115915e6001812702a600a470285790b8a00a4702827c8b8b1984001867d0b8a17cc707845f065a211a2e2c003110a117c2f688b28af3054c2ca80291c0a1adc13e86b5087a226c4598f630b3622c221ec5950b42166415cc89d1ec610f213ec8a50b42228a0a9c5950052381410388b5119219a40a98785117a3d8c44f87af114d054e46480291c0a22d444485f308be229a093c029008a011c70285b5008601040a98d7e8007049c00182b910fe18ec46580291c0a22e43318045008e16d446388cb119a15e4013802919fa362452587c90e9a09f42e2463b824e000c31d88ca85730ae40938003118e232c46686610af235bc3e4874d0b8a18ee341885e8b8b2104000802700561a6434d84dd055a128432d87708573049c00188c71196233433085791ade1f243a682b88af3010c02080290056011402385950b42409c45d42b9824e000c465874110bd) (ReplayFast.packedGroup 6 0x75223cc003202d0496001812488cf000c72f41bf800606fa231c00319bd11560018d9886df000c1b7444b80063bca21ec0031d25109e0018e7e84b3000c12c40198006006202ac00300a900ee1d3803a88231aa488643f7884e140a1eec55f1fd50efe32b864f0ca6191c39543b380060f0477341439992050c68543918a2a23da0b9c5f902e50e3e3358f8486f7196c28843758bd611521abc68322390d0e3558c0e867b17ec3de41a98c1a06a219ac52d1d510cc6330858084f3198c13c402984d200a2174c30b0e050ae60008ddc856300046db429780020a5a14cc00105310a8e000867885430cec85e429b80021a7a080c00102010a0e25383f684930ba4124427d8d2a3eba0a6c119029909e633e904884eb198c8294267865a4162011c0231631095e6b38d7d02923322093c30d024d094e369872904c626d42de82ca848f0c04860424380060e1423882591cfe01dc20441598d2a42fa01fd1190f0e159a01ec03f007a056211dc4330856179a0f1c319063a0b6c0e3c0010535070e25f8e60820b041407680f1099e031a0d1c75b0f5505460018e6e824f0c1c18588d0810b0d9c1d38084809b1b74107849c80971aac1348ae2808f013402585b2808b1a04303838f0b360dec3ab8412803f19843358bca803b007c00e8c9080871a042718a4c8083181c3af8759088a1cb2015c74d0e3e1a0c1588741054e165475a402980020c5414b40279ace0d646aa4025889a11145a2401b8e5e3b943ba87cf0a0e16ec35940079d4e387471240058cd6365483a4003800601040028825000e20aa002c0250006010440b881504ca011c00282f70be619a423f80270fc1001e0028047004a000c020881705ee010c014802b03860ecc2f48007003601147f34047804a000c020881706422052020c025024e011c09380250056010c02087ff076621ac00287e910de210c1598556824f001402182f70646049c330827504be40c42334127824e00ac02183b3116a0014822885a824f00940d18042808300940208323008f0ca44214041808208f4002830b004a011c435876510860acc43740478082071c11e8005061617ec0228fe71e3222d2022c0430f861f3c70e873d05960d7412f82ad054101060228323008101160218001047a001418585fb004a21b430481e31c421e8a020c005008201143188854808b00143308228808300a40158043000215d42ca823d000a0c2c30481e3119e1e8c31a84aa804b090c021400780060efc093880c800b010c1218871000a0094014800705de0bcc1028810800f2324438885d000e000c41681cb1da6387439a833506ad001e001882d04822312002c043000e00ac1d98004800f000c1294005918a000c4168241116e000c0208045008e16d412d885d008a000c0038199105a00144668685117e165c0c98d8a81a7179420240438086001446388cd000620bc06984910f961d7c7938595005200ac0a888b9204e21ca0a8c005000620bc46684910f961d7c79385a11195010e0018043047620aa021c0430482054211dc0d30cce05440218003000e011412082b7105a12443e4874d214e209c0cc8815143a1a120a8c04301a6000c462822904760efc18382b7101a091c436815110f21fc47aa86d0848f034c462866d00061e2c414423b800620a419488548087000c020804504b6010c0ac8d4e81a7000c014802b107e204c41d85ed0c1209044188329107a034c25c868320be390479b88390ff6165485742158a5a34420f2c31f1ddd049e00183bf04821fe205cc6711e9d006e00181cb03921fe2002c005118a006c12080051192049c05c88110cfa0014462801b0c261f4c3d390e3116e20fc3ec80010ebe078a05cc0051192010c0229093017221c418a883f058a0adc6d04127800a231400d81e5116e049c68a41e58082000c0228257000a231400d8029005617fc1d9817d02fe20fc32f8595206e21720f1c0290056436c2ba85e920cd049e1a1885c817319f4177801b000a0cf40e591070faa1ca416781170fe9009e08d88208037000c416800583c6001405c81270036000c0138817102a0ce42e3402783c6006c2f681e51086009c18087e683cb001405c812703c9078e00280b9024e05440f1821503ca1ff2093c65f0cd619a4093888c842b006c0f1823f038e02e42f68605004a00ac0f28331164a0c2c80791011d1e1f2c220867b10a20e9477841e580360d0c2e341e3803602e40a880050c0a000c40f88150ff219ac34484e482a719ac2e34151800601040128029008a18040e8825b041102e605c83310036054c0a8884510b6441436b4151800a05442e3801a82a700140a8801b0c0a368c42441518cc219ac44840b98036000c40c8005103e1b5c3e18ded20d22052013c33d02a1001600287c31bda000c05c8027104502e60a980050f8637b400d80030172208428c8eb282a700143e18ded1d2a00143e18ded0036212c2bc885a800b001400d8a4b1b0e1984014887b1c0a22d2002c01b0bda010401280290056011c1ed846302a611346c28ca903c61f2c7558d6f000a1acc06988b503ca0ecc40741e38082011c00d83db08c600940a9844d195200ac6e283dd0052361463d860503c617b435180030ebe1dac314862d0b2a159481388b5104a085438341e3889a17b4001802900561f643ea875f0da6))))) (q (q (q (ReplayFast.packedGroup 6 0x398440d873e88031004440858c87d7193412683ea84171804105455d84ba15723a2c6c70bcd1d0e08690028e8308b461f45358a6a353a247c48f1af51cfe69b8d0b0272359a396c64d22291c9e40d869e8cdf143c313c81b1af516c60f787608abb376c6d586271bd1156e2ae855b0b621d722d7c1bb0ec1070618e83190cde0ac4134855d0eba07042d741ad835a0c62242c485091a120c24585df0cb912163b684848e3b180c3754715879e364a381cedd141501fe02e807e81a7175406943d387a601b2378c6030c0e259a36ec4930f5a0a9236dc2f5061a0c244fd4657824602da2dcc4270cae0dc214ac5b905291b6616c83188da31aa483b46bd825a34ca35dc479053113de1e284f70b651ae67cc817509f5035e0fd8f14816f02dc06b90e719c515561fe859d0bda155435946a388f2112c18b45e18bfe384a2ebc7d1110104be6ae8ca1025e34ca2e7c7e50bad16fe2e785e104150f8e736812286db0f8c4e1423384660db22b4c5690b7e11244a843b79f9e26da1d1c6a319d908061db83a283df07bc1004485890a0a92351cd2f02563272342c1751f3213f21f5c3eb1101162618a812286db1aa4342866506da162234ec601080d092e339824a8407080c8054371803209641b84187a00219cc0c345f58bda3e9c2fa43fd98760ff461a45f58cda17da2dac3c51d79169e1e285b52032013c1ea43a18b5a169a008c0a30136093c044808f0022019c1d08e188b4f157c76a84fc873b05741db839c8b4b2a7410343d5876e334a1cec61d087605741ea83a086db0db41ce41438286359a15ac2b50b3b1a7410340718b4e16942ce8c3280b33324652805900e1026e01985f4812f3914711834a812b025404d8097191d025664e809519851a7e69b8cc9026e342a257c4af0e911a762cd8c1e856b0ad42d08b828d3706dc0de81c68d1f17b433087728cf3091412089cc80e3329467a80711a1514d66b0835b1aa904460888c6889cf041c27e41118222139c35485e30bb232242a5829d19063fdc21d44e78222139c643850f0a1a0f6c6448477094e152c64184c3091631dc63a840f0e91139e329864b09aa321c0ad85e30ba21434287848b157d100e28d84e6822331e435486530c9614d433c84d518a60444201814518a119e608180ed0186316c2018c79027e31422efc5cf0bbe101233bc001051619720fac1f51cb900e608380388ce30fcc28f4663a1f214cc5e3433589c60cd215ac229089a11245c242a98d2a135a07cc2b5055203e434e40d7825a04bc64840b78e4e33a205ac0b501ae02da05accb719fe051469a4071816a01c21efcddb19560f7c6e34659805a2702321c2690c8625320f0c2b303c1190e13486431285195e1be80188c8709a44918643129e3f943ea86d30fae1d343c18d8711aa2514370859512961984819464384d2250c32b82690c861b1c3f5826b04da196432a834b02aa35ec28784270dca235418c830b1ac1195e01089488c87195c4788269124618e413586430c2e1bac0cf81931b21190e134865711e2248c31c86431276020c4a58155056632f46a98f77011d190e134826d0c7219442b089230a7a190a32bc61f04d21fac31c826b04da196432a81551ac6143c21386e511aa0c641858d568c8703cc49f80eb02aa340a31fc4490c0e0f342098ecf14950a7e2d583b9053e384a31dc33b066e23ba31cc32504d20cac4914637823a3a9c70e8dfd1be50e1e2cd838682a3109c736410f821e02bc0a8463188d614b4281462f8002442a1c9c46d09e21282001c03300050de61b3873f0e860de41c9416582ca060a315c6490cb6126a2ebc5df0bae10e2309c4890a1905ae0b5819a8c1b04ac67545f5814601522f5c5eb1f86250a2f5c117023a26422e2c5350b8a2fcc2968c0a806f00dc0da80548313059c0c445e9826233ca2e2c53317cd16fe226844312d115a64d18955088a258a2b2c26503921e5a012c0251eda2db2012c025166e112459945358a4e148428d8bec853b2e9414e44f7809e13da14ec535053a302a074c23101d2179a142c7291d02046c81785030b920a1227cc4f9143d14062dd86330a0113e650b88e30aca15a4517433f867e149c08e84f88b7309ac0c245758efa2d8a2b2c5b90a2615943498a170aea274474389f513ca099472c8a2c8acb283c50b8a1f0aea27444f2832b0aca045408e8f2113e915d651589e5056615d45008211010616fc6668a8b011d16fe7bb808f1c6233222bac9e50962285c50f8575141d16e650f80211451165e7a2871c8ad315a43ea8e81209628b22b4c5190ad116062a887c50d6515d615984e30d1e0cd4516874b0cc2240a2b4cf5f13c9159e3b6865c8acb03ac23585211d95158e1e58557889a14ae28d81190db21412133c2671f12148e3e187128a3f01446f541c1837607040e345119bfe127a283c1bd03720812272c32d1bdd094e17d825287ef18bc31b83f6896f146425b86bd0d7e1dd45fe44b9836e0a5a25bc5190fb6057c7488228859b18f416642a185ee17b435987cf0e7a0a8211fc23f15850e0e0588fc107061182255c0df0026060a251c5fd0d56179c73681dd002e00620b9c44502e50c8e1918baa88ff0c0488742858c7a0b420c0c5ff03a20c5484181810ad239f2131c66d04c60a12001c0030e8900e600180388733000c1cc41d58006) (q (ReplayFast.packedGroup 6 0x19e2f68e82806f292400e83c11f7e01d401b8073079e02c422082ef09ba056420f842501f601fc0d0806709fd06862d6817f98d2035a0acca49028503ee34a8e8b08ae08ac12d4075949200741e08fbf016206c4745807308820bbc26e803900fe019e68d8074807314346bd4037949235ec524801d0782041c01a83b3036e13142618457037e01cc22082ef09ba0fcc1f7817f00e9008e09f8cbc803b0074011875d1492319a011cfcd003b055487a8023003a0f1437790f7091a11b424580370d2a083a01bc3c50dda16ac2da85e103c500c62e885e30809008e87a803121ee123427980231fea00e2011d0f521ee122c279846d091a00741e280310e021bbc1ff80230d2a03440e0807900ee00dc045869e8073034434f4031a1ea007487b8031078a1bbc287848b09e611b424683c501a60e9401181590d2a070434e86010072178c03383d10d461212011c5ab0bfa008a018d0f7003a43d407d850f21ea13cc018869e81f743dc87a848d09e60342018d007091a00c412883f31f66000a04cc3cf0d9d00ee6328c59027e313a00ec03b149243dc279846d21ea123401d801d1fd6029407d80d104f5007687a90f7091611b4246803b07821bbc380801d013203ee10784bd098a03d204cd0f521ee1234279809901a313146348fb8813300ec1e090f508821c0437790f71a36122c00e809905de137405a84bb0a8a084c03a409985de13747b180758aaa35fa00ec3db09e60f0425381ed083e007201dc1551a2500c62458472803b344c00181a103da10341d5801d194a33d46bf8d4f1ae235b40fe809906f200c437480fb01a2355403a81b90e3100c6018803a84f701c413d869e856b0f3c70c427b884607b201bc023006e3a2a128c5ab1ec23bec0da8e8a849f093c4b185311321093e28d852512c1092e12489a90a662642124c51b0a4e2672054ce2f015106c60d88e7a847f0cdc2b242378be208fa119c5ed0ab103be28d80ee8463199c13d42258c061a82107c19f024508065d68527080507f66b887491ad907d62ec85e3087d02be0578460804f009c6a741ed814a1d3a0cfc6ab1e79067633987328167090412289ca807302cc01c414584a2093c02a411399e21af46ae40a98ade067c1358296812b1d1c31640118022136203ecd331a0e04ec6bc40719a6e342c09d8d7c8023206c247801080b30f7c6ed8d1f1bce373c6e3840f095d008e1e28e130b5500467308059004601f4038801107fe0fb4089868480ff0f14646407180b201f4054802319a200440a281ed18fd004602c807d03fa008c00880a900463344038809509b2067403f80b48227345c1128f8c80ff017403f81f504960ad203ec1fd00b2044c119802319a21aa403e8f8b1fb63f5463f858b0462193412684b31a26080424584f680fb008c668869f1a2601742d3804700f907b60f683f1041d07b60f68f9c84670fd41ee420189ee16d42d5848d1b85044e0118cd102260f0410081ed1181083e44084d88403008c02c855f19a21aa408983c1028a31fc30e864d086e15343dc807c828b008c02c8f8b0289044e08981fd9f3e01620f6c5d709b1066e18c831703fe071a0a2ccdb1a3e05146f3418582f205f202cce6100b2206c01186850d92345c091822d0d3d016602c86271036008c66885a70d52157c689874f07e603d4633858b0c3a061207acd0b1afa051466440599cc2008c07a80590023162c6688fd7073a08b412a8f9902ea004204ac3c108b9016601180f500b201c63a08d17187d0166011881b00b2048c05a405987ba206c04a80230d9202d412b82d900e201641cb418581d21eea07ac3dd01e9044e0118cd10e4d03d60118cd110361c9a038cc93197500e67e58054804700e401180bd1e6619bc01c80231f1e043436e84fb204a1d2a011c0390d52044c01190210afa10dc2ad872c804700e4089805d004615042af8f93024601ec7e6861d1d11008e01c811300ba0614107855f10363ffc7c98ffd07b60fb41ff80711a2607b401140718c3a173c1f140238072044c2af8ffd09b23d7423b881b1f6a08cc1008cf51afe342c6ba8d711ada167403880f508a6008a0c2c11300721db40c28e4303360f04049861d07c641ea0cdc19b0d8e0614721876d0afa157c01c83e30ab9066e26c818500723ed420083bd032a050a0c2c0390abe3e4c089c0390cde1ae408985a71dde375c2a0812320761da42178d18822700e435c8063204219bc35481130a82048c81d84d90abe15f430e842f0916022433285df01a60d240cd83a1046d044e01c86b9204219bc37986a903fa0a9412483bd00c613642af857d1c8613f4044869d0226048c81d8769030a078a124c3bd1a360dfc7ee824919011d2e1de82a48d7300e433784d91c8615040918a950d720f0427e811310363ed40a182d906921a1429a46b98c3a1aa421c8c571dde1a441708484856b35fc15a8d7480b309046a782550d72077c23b80588e4f067468945a7878a13dc2d981bb201906663fb88d50616253201cc03909b105a60b48198807300e41e085410846206c27e81070d3d00e62be874b0b4e00e42adc6a9086e3f54116855a807315f42af866f0a820f3c30e843900721c9a1d0c68508160e822d3c81b0afa157c3378541079e1a7412e8d130b4e0e14863469d8c021a742458404852b0a547cb84788e97) (ReplayFast.packedGroup 6 0x179c21085448387023c18a84f682d70554047816b21ea0c547898f070526143c3008209039a0d3a0b5c589011d035632a80c9222d023e3b681550386035404785050d5610dc0b582a28387023c18e81f902aa070c87a8505033e0fb473686c7081d070e0478155063a07e420780d502aa023c28286ab086e05ac0aa90f5011e067c1ff83f507da0fec1ed80d50a0a1aac21b83510686151c253869f038613341ec419f8a1e43d20b5cfbb0d3d03560aa808f0a0a1aac21b90f51e66143c1ff83ed018603540a186ab05c61d1206ac08f21ea3ccc06185050a1e0fb41ff81550d5610dc0a1854506860d42047c76d01aa067c7dd81550e7e055406a84c102aa067c7dd80d50a0a0c746bd869f04720d24363816b011e1264256423982aa35ec282815705de0c7c28982bf1aaa2a8c0af87d50da6047c550419f81aa0554789416b8d561b1416a865d0912429206ac15518ce43d4286850f01aa0554282819f07423eec05e859109963da424b84891e123e44027816b0f3a187477c83a482d70b9432885450a860aa426b816b085a08e474482550a69067e87a850d01aa055428286ab05c20e8405e8591093212240358f090cba1b142948350804f15f42af825d004d061e20d84210311035628282d905b643d4287850d01aa061c242850521ea143c06a81870a1a0c7430082d905ba05543558e8904760eec30e8487092a150c0cf84cf0285061e28484210a8a187c7cd40d5863a43d428786010a1a141416c82db05ba40ec104818701aa12162a284850a81035687a850f0c02055428283bb01aa344c0ab418785b20fbc28484210a8a3bec7778e35030d15562d680268a9b055401345298d56150c2a284c70686188433884388a130fcc1f28188890b1a4c2368411090a1632282c317086614060aa8d6089ff1b14013420d8d8e083225ec0f10d3d11ee1a68026869f0d3c01342a39ac212f467a4091891a0a8a047c0911a82023a1ecc47b07b207f2260c4c11ac113ee02884aa873b19041ce44f782463c4a277c259096513ae30084592116139624b83ba89b3046408b8b6483170594731818a85530e6c15444c393a6143a260cf2b1a6d12fe0e88cd8897b04b469b44b3870a19cc25044af9df2037a1d3c64908da44246b5437786ce0e9c1bb8394892711b426b42bd82160af222ecd5b08ba357a094c54b0251062635590ec82cf124c6ac407f8312059c03f44939a5e04b46764433860a10ca247c5170c7d121624a83a488e70ebc275445d8a96356222bca9905662aca229c49f07d21282221c2af056e2bfa219c2f5061a2aa201bc2f5006d10c62cd8a4b1ce208ca217c595071a1994375442b88b6143c6ec43e78b2a0f9a214c67d0cc207da1e0c7311f910396007800d07820392211c23d1421103e15f8026880f218c16c8d6287c7166c159832907c50d76159835c8807198479743f187e22a6c1598ab686bb0ca41ae43e79a360f9a200c30d1d7d0ff6194860f1e150fc615b8fc68583184408d83cd0a5e0b021d0ccf5074235821f3c3fd18710e7632784a085830bd4160856b0739016618680588487180412143e38e4218d454f43238f4a437a130c26505660c8a015c26100550f7e08d902b07bd0f062fe83c087530abc1d443df8d5e1f0c753811b0a0a140c2e4863d0c890f76300820308090f463ba87cd1be90f061c2867320d505c62d08170808317bc02043bd8b361a3a1d9c6d305d10eae33087671d7d0e860988ca4873b0c9c7e286be87073b943e7811e86ff14a45da43799a52183464d42f99abe17a465142c58bb2178c21d413b9a4e04ec680413982723592107c20f1a52051c67f429180021caa142c1dd00d908162df8677040909ee4fc84e313e1096e5a984e316990946283820505220b12109c2131aed08ae0ec83d2844f17b45cc42139afa152c6ba420f82760504681420d9a6e332409e8d66830b17fc0c2402d805a081a040c0ab010233641f341399a6a04e468441e3929226fc17f88e4839f1f044c541c18bda17c447441bf8706116a0dcc2f9123626fc17d8948836f27dc1878aa6836306844a540a3929a028c4e141a18cc23daa0ccc6db033100660e78018832f1dd4284417f861a0bdc4a141599696110c59f40fb81f608a20a2c2b309c904ae1148b7d041a2caa092c031074a422207dc9490cb224c2058c0770b71028e27789c6813733cc651812b1a6900b64d4892d005a250a03fc5fd20d501d635985010d6100de1428327006d016672a8f5e806f1f5425b401d8eda007403f8de502fe13c423684f3016200cc01b84bd086610ac07d8145063a0ac418c4037803a05fc27984f10162026c0db8033014604942368477006e01d42b9901b032e051418e831903c60ac47c7805880eb01fc00e817f09e613c4058803302b237940d08429086203ec1138074834300746f28d7b08ee1034253848b0a1e0f6c0fe40b182b200746f281a10161056603f84b1003a3df400e8de502b202c20d0c4bf028505fe00e8de50071056625f8dd70d3d03ee0bf825480ff007487b84f109e601fc07d84bf003a37940a18dd701f612fc00e8de50d3d03ee87b84f309e20074058807f80661d046e686cb00fd03462878d7a816300746f290f71af613cc24680d101e9016624984c100b101fe61f8075828a06b2039c5db0b9a101c1d2848b0a19))) (q (ReplayFast.packedGroup 6 0xb3419287c30f5217dc3978633032d01ae260806a8607199c1818da48ab70f2c29542a382aa17ac5b98d2880d701ac151455984aa3e82272c0b5017613922aacdd31eb21a4c0634305860a1314730454d875e03fc37144c1885a13020b4c6191d160fec2cf81688a8f1a24707453b86120c0c093891e8a6b026c6eb82f88a5301a409044518c1e064c386435d9856138c1144305818e1b32174cef901e102e618780b883cf17ec6c7870903cd051606380f2820b43e407bc10514da03dc1208bd081ef2f5481a82070cc203dc22886ae81ef2f5410380f7169e2bb40a28a05020a29b43e587cf0ebe1cf41ae8307155e06045e7905d17a105165ea830b020a29b411e820705d21f3c39e835d15d904160828aed0a522f5c17782070cc60512082c10512e62abc5768155055e0c147ec452982aa03dc5a78349020a2abc57682af065639aa082c0f7169e40d4134820717aa04145eb8d9f05de25cc7f387cf0e7a3eb4576410597aa081c4b981a5178d03de576810501ee25ca166ce1d023a0c941668636877b180c1de44e1823a165c17143e38cc219f488143e18602389c0e483e105a21dd42db43638a4a1542197c2f32129098619784e0831b2e440c6815517122e4c29385431af906364a98155031a298c56b82b3065603dc6b38349166900de28c8036831b2e3c1208b91065e2b5c15983e3031a43645c68aab00561ce20c6c18d166a14a4130418d87c62e3430b869105660ca412083630e761ce40c6874d13fa09d40c08b8a8a530bd44a9439791e218ec1cb834b02aa23ec091811d1a511426235852d0c6d141632d8489053113fe1858b25048a3a6200cc1d3003113de6628d7909d704fc69944e599e632c409f8ce2899f366c12b44cda192253c08c8b6a8997387c11444c9862a0ae2193c3270a6614e45f444c78002413225dc39b19aa214c0ae85d30092106a256c67914fd128e1a183508933241447c88f11c0e23bc4af88fa868f11b486a423b9c3a08ea11ac347046a03a2243c1811325051e6be8d0b028e359a070c76d01c103563b680d483171db40c543dd8eda0f72148c76d052102063b68080824b1db409244858eda16c223dc76d0da1080e3b6820283df1db40f741518eda0542239c76d0c5d025e3b6809681d31db407444578eda128a1a1c76d068507a63b681e888231db4208444f8eda4222221c76d1d1101a63b6806888171db420542b18eda0ac220ec76d0839032e3b680ca886f1db47f144318eda241a063c76d018d10b63b6843688431db4372424d8eda093220dc76d0f7503063b680c088331db4736440f8eda131a1ffc76d1ad10fee3b685e687ef04642e043eb86563cfa1f2c33912690f66186860b17f10e961868ebf17f208a20a6c11902990e560c98d4a86cf0d9c1ca42a998360aa4200438790ae1c44200435787ee3bd21a7c6610cd62f8a02cc05900cf0464033433b8eda1aac67c840b06a10b5617b82d4866319f43448932811703cc078800d0092022a193cc170a5a3002170c3371e71069629981a485531f3c39e82e0829b1704723814c834b19f43308799209500be3308a4b0f921d343e5875f0bda1a2c19882251582429c01781a5089e0aa2171c32b06ad0b867d68b0c85bb181420c811e85ab001c29142d3870e1baa154c0ff08e5019e2998066852b046447685c080b3038c2998058851f3a1c1cb42898c06446a12ed0f912fd083e19389228273083c09c413d9a1e04f211dcb8121822cba09ec7070a762b92011c023027a05040a48cb6827b008c69a813d198d008e6b280231a5108e6221845682032914080420d80f213aa03fc64900fd082613282d283f739a43e38eb283f3033c05b41f3852a0a6207cc68301f1070e32583ea83131a6c836418793620bdc4a24105840e43e481640d786261c447b9402782aa319c0aa80d71e06009a068c0bb1e2501ae05d869e804f034405d806b011e035c18c80271af6184c39f86c50561034604780d7063209a403580d10d26241c01c40d1804e035c18c808f04d20004068869f020a03c407981c70092003471d8f1281a3016c789406b81ae009c6bd808f00020c641348543098e0344070806b094e14341ed84770a8a125c20681fc81c3133c26482b080d7070c78940278312009c047828f01ae01ac3498dd702463a1c12a854c80d7038406b8319004e02f4035808f051200040c484c71af6125c799850f1e1215140c383a5087106260c480e1804e0384047828f01ae1b642aa4189804e02f404780dd0c46035c36c8f090285009e0478d7b03e6009c3498123056211b428640279af614340f98d7b01ae023c00083190db2143c2a091151c861874327818907f212842be86e7004d061e1f9818683e735ec04780010246375c2a2854304d20b746b4850f0a1a34ac48383f9099e08ec0a141eb8cc210c20e1c05b0d3d05ae1a0833b1599035e0aa80d703e605ac6bd808f062a1aa409184370a1e0834126416b82aa023c06b81f9062a05ac783847a82d743d404780d70002143c28685430a8a0f6c1fd847708da274c253840d097607f206bc15503d643d40b586a9011e00040e182890c26197420886c301ae390c28741eb82aa43d40b586a9011e0c5400081c31e0e0a2430984ff0cb905ae0aa90f502d607ac0fd81c30412143c28684e50a890826634850f07ca) (q (ReplayFast.packedGroup 6 0x187c28986910082039e4d387810a261542042c51302e611dc01583c90c0e0ec42f786610346039c755856d03d61f2c27487510eb21d7c809841305920d9c38280848347187c330851300560ec42a0822514961a4c4d080410f9501160178513034600aa017ccd1008a0ec40158173005e0084103402f894e11dc14489a70fde00bc4d0428988da1a4c35485ef065e1374215859b0cfe0a2484e838d0f4a136c3a686990cbe1044063837a885726e42408994865f0f243038347071a0a244dc8eab0f961d64209851713290a2633f8288808b0f6c22d802b07920ec4008842b19a201141978982808b14dc0228dd509c62682215c3db00560ec44c582070a3a10aa144c5ef0b360a243b1909c82e705cc4e18173005610bc36b87c31d4e31044cc442f92f605ce01583b121f225f433082251ade25dc3e586910c2e0104289805702e60e5c49385cb0692009220ac8df041e2672015c96d0bde25ac3308415085e25bc01585c30c121bc41cb86911e92249449d82f7208500ae4b584470b4200ac4b24447876225ac33085ef0c521e943a69033124900ae1d8896b0cc2403c46c85ef085e25bc20a85950b361b844b3890f00ae0c7c0158924885f1984302867d06aa083c1a183cb09be168446c87d9121e24ec4b2831503a2168a20ac5130762258407e896287970e6c24843b187b615a21cdc7c31bda0d0e3028b2320d224aa10fc5fd0429083e10f87d50da6083c2b5421fa0d224cc107c24503be3e842d6820f043e0acc3bc82759c923552107c1df0332078410783e31269087e1228fa103be09d410f853b063a3b0c10d8dae84eb0c7c49a830b07c5087e0ef840720ca0bbc49a833307c5073e68d89b282fb26240e7893f131a09d40be8928810f020c12086070892021c29287a10e161d4c728821e854f187422142758bda148a0bece1d1e1e23744c5898d131e19841a187c90e3e1d3413a893f125205f4819826506421a0c8538595054e3ad44c34275931a0d0c3e4874d0cc224a40be8275214e26144c381810d2224441d4828e868717b42488fe712220bbc17b893f0c8606046cf89851252417c1cb432f931211242928d7285c71cd4197427188e209c42b3421b855e24cc15782b7121108561e78342834f14cc2938c0682b3242c49f8433127903f62a8821b0ef903e625384e31aee398468540e78cc2138c1cd4025804a039c5b380fd0eee1bf45b3852d15a2252c08c827e81cf03e40738b7081f303e410a802481f32da43308acb1282142c6b740e7804a0f6c28784e3094e189c6f0402587b6009407384b116d22dc40ac855b1299039e49f8b5907962d6c2ab8b5c804b00941038b5f096234f45b38b490a26086c2ba40258bf2187c33082e30d2612c469e858d0a260c7c012886910ce2b345b090e5020a43e45a28d6f0d060f2c38d846d0f961f243e1863d0eb21c7c3a68ea7054e03e48198f410b82069c1d8844701cd009675587cd0daa0f6c012855085c72b2475587cf0e7a3eb449f40e79e820b8c26e80e7026e135c1c68414873714742b6416982d2295a169d0e90f9905a61cb816914aa29642358a5d09c6332a13ec1190c6105a652f82d321f2294a001c6170d521a5429e839b000609f4429816909750b4e52c8a5b0bda2974330846d14ae1ab43e587c90f863b8c3af874d1bda15e4530842f14a214f4169827d0e3910be330848f03d610bc11942d38d2614f413e82d28ab30c2484a4407848a15620a4c407198a05246bc45979a5204b467543d78a4e35f20e9c1d307ae0fea2c4c44d1c3515f615b8ab08ae7023c74e44ef86920cac6d8432f864a0cba254c2b702aa3f6223dc4ad0ab1007e5e68bc90bda007c5e586ad0f9e1cf45758fad12e1000e1cd8002883717742ea80a5083511e6034847a88cf09047d04019804e0082004c0090031043e004810e88c7002427740b1801202c222bc0090d7507ce00481f286e300241b84455801216e20a8c00902a1112e004845684870024121443f80123fb21ccc009073110f60048478886b002423344278012118a1f0c00908a90dbe004836e85d7002422542598012109a0fac00904b101560048054836b1aa434984310a1905f64c582b3125100f67158ea50b6500d6224858080673e9c7f3400b82360f82004c03d0012002c0908033006a1a7a04ac6050129058e6f184a91ba1041e0688070810f181c79d40618a2e32d2001cf63078a3a2c0da86950c3242fc0b18061020e0154001815d010e09f2001c16300c2041c7b190071d1606d40018f6103ea19cc18241639ec611b4803846d08ea191c7b18e8b0d2a186485f8169086a3cd417585d3087a058c0be909a845f1a0c1d541698ca6191c7b18e8b0c32426c28f83cf0bfa10fc1fd822f02d1068e04181a28adf09544ec8fa086db0db418682f516fd0abe15982af0ab915ae3c189c2847b08f44724423884629da2b2c241072d114626e83aa888b0bdc186892287070f3c30083fa8597072417f838305950c8e34682411e3a114472d85bd064510ce32184308057124401587c8882f17f4709438193323f244c542b58fa20fbc15a42f185e20e04219894c870310cc18382f71215068e1c081a30c0e0f24222841687a30f4407e455d923a081c04781551afa146c55b43d987b208a2260c11d0a36389c07787750f9a3dc20cbc2f7023a) (ReplayFast.packedGroup 6 0x198459287c91dd605fc4a7894b012a248c19a84b102f903be0d0809503920bfc28d811d1c4e03bc16887750c6a1f3419e41a191aa064e091811d0325065e71387c31d4e03ba0c9c19906320554693417f832602540bf892b12661464214893082ff02540c9817f11be239c28c842911c905fe0c9817f072e3a543ec87d50ebe1b4c6c38b250cc226bc68d8595046e08a20bfc1930bf605fc1968095034214640cb81b08343266433085c7132d065e28c845f0a8e0684334896b043e26ba0c9c9bf030f083c474417f812a05fc4cd88e90fee061c25b87d50e523fbc49a418787ca05fe163817f03320ce4132868904cd05fe04a833f125505a648f81690cc215720b4c91b005624841cd8a4a810f0d0c3888712805724242ae8913010e242c19b826500562444075846b0a5a1382043c91b0d6e05a2015c0950962246c015890d1226243c48f8449079a145c0cb85ed0b020b9c485808705de049c48b8435072d05a62ae892102d2166c48c8eef0d220d241478175857e086c0ba4169924224240b489191dde1a441a4828f057e0abc0bac2411f4205d413a41699242242415f82af02d213bc1cb41738aee40f41c4416b84aa3e841cb8565047904de13281cb0c1e064c78e86a705561e5409b8222816702cc211416986520c8a050c0a103c505760ef853a82b71aa42aa4117850e045a0a4c6ab04e1050618083de8217042c128412f84b2112a08bc655090903b6324888a818b046408b8b668143028418082fd146502864fb831316f5027e07680f108ea0314208409982aa318a03ec07d014210b43548c5d18e602642a1814119090266097802700fa10b402d8fdb1faa192c7fa809f013218040a481d502b6318a0a4c07d085a0244631412f80fa016c0508f67085a1aa462e8c7306661332050c07d1c7e10b203ec0a1029202ec097802700f903a621280e908361072050c0a102930554431410583be101a056c259218d029e05380510159040e0aa809a814f0e142fe8d1b0ce63ecc07283bb00b6029c1e780ad07720e4c0ae84390c3a150a072c3c308b20152056c3850ce6105a053c5fd0ce60e147d98d1b1c6a17f433983851f66346c70283bb00f612ac149828b008e33647fe8191007a06646b0407b80920374072807a812338ac75281031fe2374a02bc33306562c5a012c0950d521a4c0128211020a11b40b480570122023c01382b1086209ac136816b0bd634e44f980ad19ca04c469d8c970b2e3f540538172815b34a405686df040902460b486930b1d015e7fd846d0d26048c54a8d9b0562023c02b8149017602420a4c46d09aa136c278839e81231a4c23681230562023c02b8ffb0d52030c090805d0122192418283a681231a4c23681230562023c2b085db0bba173402b8a951ff60b9420881550ce605242878091092a0d1c1da840482e711b40008e2b1d4a05cc287817f09e60f542458cdd08aa034c1e9417f80021284259837d03e505ce21f84c3093d05a6082846d004a0844349815506960ac415f85a51aa903f61208bb4804b05a428980fd004a1a4c3548095020a023c23684310562097c6038b1105c22db20b4cd3d004a2a1207ecc2b004b0094544802501fa43cc5b8402581fa1a4c04a81691d0e05542f686a9012a00945b085eb02462cdc0bf8df11a4e1f0c18c8ea7081617045a241698bda29f40b4830d023237c43e187cd0f9e3a9c37a873d0b8242c453380cf1ff60c7c52390ad06c2189415689cf099228f207ec095022e0b1c72740959346269c2f680950cea02144a189a71db6264204ac08502fe269a016c02d010b24b44d189a7040e1984159809511c2021448a83a909220f2c1cb87c913521d341a490a71dde268204ac2b3134e19844d1820f1e5e39044d481e5134102160428397040e24b415989a319f2060418f8349133e09e44d44085840e24b44d189a70422417c0428181133d02164d1840711c101062ca85a1039d00be01786070cc200ac80788d7008216542d084f91a3643e446d40418cc2403c2f686290f4a1d3481988d2805f181c33085ed005600bc0208095010a18a204ac5950b42432a020c6070bda02542ca859b0b421b844d589570d22185c30080e7030e3f9c3e587590081039e354800108f2420a04ac6070cc217b431487a50f461e8436987530bee0bbc3a6866120660bdc32184451b3e3a7c1cb402f8c0e19842f6802f012a18a43d287a30e9a1b4c8198491121102562cd85950c0e025448484910f961d64020892e812b19842f68095072e43743d186d3149502562d085950c0e198404a80410eaa1b4c47985f70922242c177890d086a245a04ac59b0b2a0edc4ac8d1b21f225da020c3cd0cca0e342988412805f248418385f500820972015c3b1005600bc04a80fd01ce097207ec6070bde38444cc86610cfa0d541e5841509be16844898487128102564e3899b0bde181c4e1867d0a5e025479187d90ebe1f5c38f83c90eb2104c1c68375136218a42cd89b90c521654107824111d20e5c49a86e107160cb4670891e81cf00bc4e286610056181c1d885ef00824274042c7a50e9a0116819893680832714330900f11d616542d089b30ce617fc370892109220c1c3e48281126d00be020802f0762270c289820701fa2662020c02f00560ec40228397010a17bc02089b90b3642743af80e68083)))) (q (q (ReplayFast.packedGroup 6 0x56409c86210d6e04fc05480d71425056609c8c03063e0d2457f8c05061a05642bf80f30fa9056609c83490b8904fe601844319f206342ae85f90ef61f0c753857117d504e66018b5f15fe091c77287cf0749041e601830d131503ce3698e810346300a054cc051fca2bfa04fce810da601d2044c26d04d610f41b48454810b02a40ac86a9010a05541868089063e1b142808d7d1e7e0b6409f8107085a3322044c0a902b202141868155011214040bf81390b16345c267408982b21a4c32886411d72056c04f80f309ea05fc024800d1d36022401140a982b22c5410380a90d2603ac0aa82b31aaa3eac685415983ee05640c081eb034202a42718933165a0c4c0ea87c31d4e2c2408c8fc883d707dc0c080a9040a087c2718b2d0a420c340f58572843f07dc0ac420582aa24cc2718d7683ef1a4c00880e30303060436281f386562b3a0c0c0a902aa14846be417f804e0212054c6910d2602a46018b0117f60acc0f981551aaa3dec0bf8a1503022fd469185991afd05fe34980a918062c0419582b30d2226345fd817f0e761c3c1fe8a7b06922b3a0f9c2bf0d2602a45808c0305660412054c0a9057e1a4c11c810582aa3552054c1050d221a4c32881f71b3e02a40f98499130e05541ca41f38ca207dc6cf830d03d607ca0fbc693062a05dc3288d9f063a19446cf86910d260414364802711ba262c4c38403131107ce3498176820b1a4c5808929061a07ac0d281f3004e1b240828afc83e71a4c580830d0a0107ae18a850083c32b140938b41167e2cec0f08b390cd208820f0c1e11679079628c81f683c32cfc0f289ef024e2d0418581e1167507960f28b3f024e2d04370859506aa2cea0f2c12716822cfc3308689154a2cec2f6860503d607943c841eb824e0cb45a04127967e2cf40f5818d166e148409341eb967a2cec59f8661166e3ec42588b32824f049c49c41e5862224e20f1c99d055230720efc51b185900fe01f8c0706fe2fba0ecc4c30a1904a61d18129013504ee09d8d5e80db076403641cf812a09240d8824e839304641ab41a593c606864f381a503be073c0aa853d11a627840e481190f3e06820d2c9e113da27ac4f481a511a5077e4ef89eb13ce27844f481db8cc2138c1698a4a83ab3dcc75f89e8839f277422481cf0f9a1b541b141cf93d62fe446941c993ce063c4e4407f8ce601fa0bbc25502ed0706179851b059a0b8a0dec02f11ad03a60748234836703041398566836318741c141718a42146c5f54021811e0082089c171022506be251834c80371f0c00d41a380ea2faa0d0c123042d01fe702801700fd066608c82168327023c6af418f84aa119a0bfc309215101160cc804480371ac435986330c6a16f400d82d082ef02cc7d0410b8b2a1684370810a82e70c8413282ca82db09ac0b68177052e06cc2634167823a0bdc29685090f863f9c2de85bb094900ce2f68032825b12b44eb83d10165010628780410a1902e622e8167017204b4698854b1a6900be01788da82e302dc1fa816682bb01ec0728d92824f2bc43e2840082172c6c5878b1d024e2bec0858b210022138c0ac4127963e2c74330815d02162c8429e8127161d0576587810b00422c82093cfb115c1042e58f810b0cc22c72085ca4b0f8637b43028b23160903be0138d78817333cc2a58cee812717940ee81db06e102060de84b8808b0c642804043808607441058fa10a02143c1ad8db88087141c6fb81d10416141c08583a10dce0b0c28f8213010900fe01f8baf0a2a2e9a01fc51d0a2e2fa2017c8e50086025401f804511d200bc473407b9a360e142fe8d9308120f0c0494043807e23ac3548041079e187402185fd070a020438a4043807e23a427c8d870f921d3404a88eb11ce010c25888dc807f011429988e5008223a40e0803f11ce346c2ca8e05070a181433e91190cc21f643eb875f0e9a18a434c8859088213742388d93054a127412c807b02f6037a01fc8e511d20704302804109f2239c33e9119007e168423e823111fa0dcc26e816905de18ac14d4045808a266a040c081081101fe0d78172808b02e44ce86a91332265c46f8661008a2604236869301de1f2c3e187891c3a049c0ae816902e201fc4c9415d88da0ac4218894104be18e4719412785fe0c3c4a082b102d103be0c78d8f02d20bfc2194045932e266433088df012a01141d987b68173265c10788de808b12d402185951a36264a020c04111be266c4cc8661164a1f3c39e830b132e24ac46f82452169010605c817f01de23ac4e28661164a1f243a689c10cc2010402240b981720b1c093864301de06d404a816b0ed20d2474d86c905de3bbc08a851302ba1f0c75385031f920e0431988dd12522624797898682bb3afc7b988e6824f03bc18e81270a0101fe33983851c0a01fc208402f91b2112401740ef938605fc4e380b9012a03bc4c684e3137e00440acc1551aed03be474817f138e11b434982b102d2057418e84a88173025405c80ef02fa1454235894d11d207243d9893481df02e44a6817f138e0254077896d0a7a048c0aa851b1cad03be05c8095129a23a449a83cd1dae1cc411f40b9832603bc0bf88d5129e24ec4a580950a2e1aa42fd84770cc21c6c1c88b2508ca18f40be87c90f9a1a4c38b86d502b23d4c15b830309ba02e406784b3128903be0d080ef1296) (q (ReplayFast.packedGroup 6 0x2b201ec0e7006d00c65588ab5157606a4556400d836e0bec17f89da801738146c6800d014201740068d8d00be0284020803d00e6346c2ca803700d200c41f6805b00f2029c30c843b0a26002a03cc00d1b1a017c050804100e6346c2ca8037007e002e03c8c0716da002c5104079806e08a43308ebf0f921f0c3a68ea7096a2fa40a08b5c806338140bd83850bfa19cc09280ad006209b423880c7019901a668d83c300be01e40578ef900e600fc1fa8d8d001a38140bd81bb0bfa16cc7f984b308c6194c0348617002901a60348319013d01e602f8d1b078611046c68041007a003403983851c0a17f433980a70c3201e42508195200a024c634847281270a6406a811280f33634053861900be346c2208041007a00342fe86730ca6113c18c8505021e044a02fce0502f6346c0dd83850bfa01e40ce849d0ca611c40fa83c504b2364c20480ab00be01542da8d451df101e6702817b1a3606ec06d80dd04b2057201ec00d1b1a0e1468d80a1007a381402ec2930a0100f633d8595006e0e7426e83ab0451005629f8d7c801b1aac0398d1b0bfa00f42d4800d0b0e0eb42c282b1084e0fea006c03d00e608a4702817b1b1a346c2ca83850bfa19cc01b807900ba005400680db1f02401422b405d806e19cc2fe8e05070a346c2ca80731b1a05ec114803d00f209a43558259012611541f083fb0322185c2c1805d0562102405683270a9212240208505021e0be203cc6ab05de01e412c809307f6185c30d856f08f61ad40bb407982923e0433d8450807b01cc6c68d1b014e00fc2a0803d1af901ce7028d1b03760e142fe8673016601cc1348d8d02f6012c05385b30b6a0a7c1c983c31f02024c22a8293015a01740c84073816611b47028d1b03760e14339807309423eec15e80790d2a16cc1dc84d3011e0554265893080f30e14236867300e612847dd86ab1a361efc0a485670926014413784170b0a04ba039c6ab08da381468d81bb070a17f433984f109e616d402a86950292159c13782eb0ec20e640978ebb00f218640398e0303da0b6c14240b39a3638143398385016603a426e81b90452165401b822f01c503a623684a101d21aa434981b281d303ec091808f09b201f469f40b39b1a011201bcc15137e30ac0598c4b006e2dec0aa90f502ae0f5a059c0b301d243cc0598693137e3054549814d02c22efa074c9bf16f60bd460a811b185605540918159004e085a061c15501e902ce5ff835d045230ac07180eb01f2206c14140a387e603a204fc0b7029d027614e853f1b7501f60d381df182d006e3758b4716ca06a45ae4007800e006a031c0e70a0100be12b80630242030c0a3400585de00bc5988af7126e0d3c36087c3000a2b5400381e2800b2cc457b8315005a001427f80e2800b2cc449b86c10f9a1bd43e7873d062a00b41308a4f00fa0ab40eb85fb04d20bbc18f8359035a045409980cf038e05bc0f385c9000a078a03ecb31005a0bbc1b2824501c500be01789c50146271c195866105660c540168e41138100be177807d005e1dbc360838f0f860acc11d402f80fa0c54016807d069e0cac27f802e80fb43e45f24053861a0c2451c402f84522f7c159838f138100b60be802f01de00b4017c02f21ed00b6073802d00a60ccc03e801f034a054c50c407d8a660722029ca27005a039c0aa850d1dee0c6403e90c30666078c50486c11c9a39da016c0e708ee00b404f83330a4e3dbc3ba904b100e201402987cf0fba3802029c52706663dbc36a854f0aa20ebc37d80e705ba0e1c391873d06be0d8407f809d0356153427680530e4a1a1c7b286350cda041c15d409f805a055407381e30a3614040138d7c805b00bc0168a270666039c10390511f5a0692017c185013e28340be80e707a227fc23b8a2101661f0c753827d005d02ce2f684771be200ba04fc18502fa039c28d84c1013e1df47a9827b01ce05f428d807501ae02ca03ac7770f9e01d206bc0851d0d02ce39e86fd030a05f423b80e7034a0cac85a812d016606f408c80d682ff039c0bf8ed8830b11b434980e70a02060602282b1063905fe74b861482fb069446f8a1b01ce19847d687370da617dc50c40ef91ce23ac33e83330a66333c64c8e690379039e0cf80ef061a05f40bf80e702aa092c6be833b0a89039e3008cf9010a0a9c0738155049e1b1c6be417f86160c3487c802e82fb0c1c186816881df0c340a740619d021b4c6df806080fb055403e8cc509d603ba0a7c14f010e05f2051c087014505f68488e4e810f02540be85ed029e0bdc0bf80870982078a0bfd0f70d5201140a782f7033e0c9426082a1072e073420581cf12c211240bf87370efa1e8c1af855304661a5c4cc417f8da6094c78c81691b1a264a0bec14f05ee13044cb415b82aa35720acc1232122349a0a7c095129225044a58159029e253c4a684b103b605f20acc94b129a198449d8fb11291053e4a5867d129a19844a481e51281052e3398385030a090c24d413f88d2146c3d94107868203ac290814f1d91035e0758521029502a64c582071806056453c80d7175214940548b5f01e70c0411485ed006902a60ac8a7901ae2ea429280a9069204fa054c0a90faa041c079415987b2300a09cc70308fd035e09c80d70a261b242e240d782b204e406b8c05027f02147a4802720ca023a06bcc03040e) (ReplayFast.packedGroup 6 0x55401d86a9003a0804632401d807a107c632803d08821aa4329864b049617142688037000e0074631878f022500f635486ab006a04442f58c5f04020b140488c58806f143c04c403582aa01c2018c31d005f00bc008c2bf00220412017c155062a00dc6bd800b21061aac01a8043085a03d40178030806f35ec18a800b04d207442c9908301021e3401a8031806203d201ac1d1062a164c355850f06a2102c2a240319ef202ec15c401f9af60e8421680f5003e0762017c04f151d00ae18b82f10a0100a6216850d10c5008628d8197023d007e1ff85428037091483c8fa08023086c0aa808f0b4a007c1f881990022006c091401f95422a8c10d805907e1006e2d2851b010a086c0aa808f003e064c16c81988023039c550400b833e035c005861d0886095400d8fa0801700441cb800700560084014802f0eea1f34005402f80220e5c1fb8a668053004453e4021800e17b4008802114ca039c22485250b01008628d800701ce00a400587c31d4e004404281190a0611941588021147500a62f68028805700441cb8a8900222a0c53583cd000e112429540298a3600d2010cc2502fe290200fc08f0b1d006e00389d7048a00b200ac4490a2e01847514011802a008400d82110a82001c008801f02aa01c41748212803f13d46cd80c2802b008400a82bf0b4a007c6aa4021802a001c108808518fe023c0ba4015800e005413480850562006c0038211062a420c0b684f506de008430e84670d56407c0f480288043150483080c2803f08447ab8e0d199a3e8404180fc8037001c012801b004209a40da90f480370554163801b0c8606d46bd401b82aa086c6fd4009823a002200bc0e709810056108818e801f0d0409b400d8d5206c2005c0e7023d002671382cf0b7a1a92003c0370016021c0078119006e00240058017007a003400380370be617e400a8126801b003c08c80370012002c091803d05aa1acc3e18ea704fa0fdc5ae8b470a7a08745b6400980160024095400b801601f40aa90f502ae35f2005c03d001e00dc07190f70016046400d800d004a1acc5f787c30a5a1be413f401b801e002c08c803702aa00f428d80750dee04cc09a80cf00de35ec007811902aa055c69a8535005d002e01b800f02aa038c04a851b02fe002c6bd802b062a010200bd0f9007a003c01b8b51098203da004c01b002e038c0078533006e3d7c3ea8e690da6256c6c380091359006e0718689068a003c2998efd006d005e0718689068a003c29990f9006e3bf44bc401580122dd2007c229160e0cac01b80e70cc20acc85b800e80271234182400fa1f2007c01b8f190d5e30342fc80091729003601b85f3044e0024610400b806e039c0ad81571abd002633985fd1c0a346c1c28073003600340078179007e002c238846f03ea09640048077080a0f0c0df80af08c20294105801306d60b642a0802e8027053c09185410135002e68d8385003619cc25083c5001a01cc01f8e050b6a065400586910029002e006801b001e004c68d83850ce6128403990031df20f14273855f032a38142da803f02f2002c018869d002e01dc2ec86170c3616142b3853f011a115406480b48063178c12c83ed019605240a7808f0135005e006800f1a3601cc8018ef90016381434e841903fe024a009ce0502f2090c0ce400f9a3601cc005800d002e003c2ed85e31c0a06ec0c1816500360e142fe80130b6a1272009c03f0026010412685290a82040a007c0171c0a346c0dd800b0306003c1c286730bfa105c02383c30f25005e68d800d00e6002c3398017207a38140dd8183002616bc00d838507b611dc01b857b00d208a429f829d191237446e483770062176c2c1807b0ace120c0b1877f1af900c61ed838500d214fc68d8673002e40f414e8dd10af611dc6e483770d0233ec70281bb02ca165403f81c3073a220465684dd008204c41d5400d879e002c7028d1b037600c40538619001900c603983cf0036002c7028d1b037617f43398179006201442d98619088606e40a7812300ba136402a820303a607bc23181950cad0156329865500b500c670281791a3606ec1c285fd2006039423180770775006e00d8d1b1c0a06ec01885b30c320f3c005800d088606e402e812300a9017632581ef0a01003601b818b0d56003418d850080ab002c7dd801b1a3638140dd80310b6618641e78673041a110c02a81b9029e0434084808f02961364244805b022e04ea02dcc610acd00c600d800b070a346c70285fd00a20f0c2d483bb014e07fc0f880df0b2202fc04f401b819e002c0398d1b0b2a0e14702867300be01e402883c507860ee42d4803f00b63eec2c880bf00ba0284069801b0a7e023c042814e803700fc114816f003602140b18191051a15f404e401b806200dc0a78263003502860ff81f1013f0644049c1b90a0101e668d8e05037616cc02f817900e6002c1c28673007e01e402e825900b6161406f81511df206e40a780ad07ba023c0ff8c7080f3346c70281bb0b6615ec1c283db08ee1a442c38fb70a7e016c6e88dc901b20ddc27e816280bf01cc0058e051a3606ec1c2867307b611dc00b903d007e017c2d9857b00d214fc6e88dc906ee3edc3a1816280d31a4430b807e80bf381468d81bb001613ea02ec0bd01820524354814f0a7e136462f405b9c0a05e41c280b1095e))) (q (q (ReplayFast.packedGroup 5 0x2d22006c0030bda002c054800d040e05c4007846b0056053c0628563199609f448087750f9a361c5058b7703c2363412d400f80162d9c1038171001a000c2f686a9029e048c09c830100262a042c08541089a102c5cb400d800600b40068003001602a40a7827d1c9a1e0a006ca1b0006002c5b381731611000e014800b16fe30640118035001e1aa4006840b0006081c0e280a9165a04741e0820880532f0c60c8031040d003e0118c190d52081c007861f006a102c2108bc3078e00a201ac00b16fe081c60c81c1146d003e1038c1900162dfc0118a970396003c5f0813f1659003e0058b7f188a0f9c0078b2c80630f34014c4490a56270a011c00b16fe30645cf8589040d007601688e8802700d400e80bb02aa004c0158001006200a401b80390a1e143401d8023085a05140128d2b07de04a2011c0390a1a143c0148031002600ac0008155006a007405d8023007a11b4695843103b20d2c1158088807b0a44015403b807200dc009802b0002007401a8029018e00c40aa80bb0076008c13b803d148a04042e2819b013500f6286850f005600042368d2b08620764229808900da0d4a01dc0390a1a143c01b80290062004c015800102aa00d400e80bb085a026c2e2820108da34ac21884d107f202240328436807300dc00e803502aa02ec431842d09ed00de009814e8053004c0aa802909ee053c3278031002600ac0008155006a02ec0ec80d0805300d401b80310026055400e80bb085a053c0148863073a143c1f483f9012d00de009814f003a0554011842d0c9e194401880130056000401a80bb0052218c1ce850f07de04a415180251c7a0ad40454031802600ac0008035003a0c12009c1551af600d400e90f70026007401a80bb006243dc01b80390562143c01f842d02aa00ec094803c807f0fbc05180ed043100ee01c8037003a00c42168155006a02ec04a80b7005e060201cd0f7006e0074018842d02aa00d405d80850072143c009839d07f20fbc01d809b0252080402b821506a20de201dc035003a02ec01b90f70072143c009839d07de055410980948073190440e8511098a139a01bc155007200ec01a4031806e00c401ec02f008100ee23683be806300dc0aa84e5004600d401d80f1077e012401882d7097e07e2018c01d0a1a00d4009850f02aa02ec018403b803a00dc28680350026143c0aa8023017611b401e8031806200ec4e9809a807b007401b850d006a004c0aa84e5004602ec16b82df03ba36b40fc804d0172009201dc01d0a1a00d4009850f02aa02ec01884a113a6114c1fc83ef0252002c0d78bac806319240008031032100de0aa84f6803b) (ReplayFast.packedGroup 4 0x53c0178331041e0082002c011029e00bc00588eb138a006c0738063048a0ef44dd804b0009008e0a7802f00161052010c1bd21fe237a00dc14f0016271c017818680333c2405e8188801f006c031400d82d2382c49a4003800624dc75789288013003449a800316620ccc0048155162a31a4293815f0fb61f7436a873d1d421564007400d8032003200dc14f041e0f2c0b483150059006619980e707c624cc0338b08802f006c016400d800624dc0318155162e009c6be851b03c50026001800916622cb449a8ae7161619f416086ff15a600bc0d240098006039c004833307c604f458485331ca900265978937161a2ba433082948007000c2588009001a081c57c8b0308d6002c566832502cd003600480e70a02001c00580188013000c5968b15161612c458084e308d6332c49a400380062c2c573800d000d000e004802100060b1c073801716122b7400380450c0e1124085803280132c0c56f8b1501ce000c19285310011008600182c70055000e003800b15a6000c005866100c6008400cc019029d00865a28b61052a053a00ac1230025003e0d2840b15b500360058123002600340128540801b002c1e684490a56053a001c00d0006002c09180130a2614f4103800f002a26640798bb0802b002c08e836d0041003e2f68b67002a)) (q (ReplayFast.packedGroup 3 0x4c1eb81150ade014c00483eb0a01001618c86d9001607cc58b4003800e00140a7800b000626344e3818706861f5c38f800f19f20032007c005029e002c00189c706861f5c38f898d001a053c0058351000a053c0058003138e061c4c6853906861f6c37d9083022a09fc0044003800a053c031800305b2003c18a816b003a005c1228fa10b5a08b425e400f829e002c00780108007053c005800f000609a4008c1690c4a24da001c005002200640b484910f921f0c38f8ded1c16000a00cc005029e33e40b5801d002e075c12282ed1f4216b4311801902850046002814f0016003c4c74005800a008c00d853303f6) (ReplayFast.packedGroup 2 0x6001c0aa8d7b000a023c0138001001231a403581230a1e143413485430a8a0f6c23b84a701c211b4207840d03fa125c00f4009800a009c354800b024601aa002c015005e0024009800505b2289428040058026002400a802f0d56095c0a3842d01760e846b383330009002600a800b005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23021 : (runProg 6 (evenMask 217) (s23021,get4 s23021 0) p23021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h64 h78 h91 h96 h109 h112 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s23021 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4142,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1120,Z5142,Z1120,Z1120⟩,⟨Z1971,(R Z5813 u120 120),Z1971,Z1971⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z280 u78 78),(R Z4522 u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1310,(R (R Z5289 u109 109) u124 124),Z1310,Z1310⟩,⟨(R Z2161 u46 46),(R (R Z6686 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4780 u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1510,(R (R Z5479 u91 91) u126 126),Z1510,Z1510⟩,⟨(R Z2316 u46 46),(R Z7192 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3491⟩,⟨⟨Z908,(R (R Z4868 u78 78) u109 109),Z908,Z908⟩,⟨Z1746,(R Z5585 u124 124),Z1746,Z1746⟩,⟨Z2635,Z7514,Z2635,Z2635⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4222 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1154,(R (R Z5174 u112 112) u120 120),Z1154,Z1154⟩,⟨Z2011,(R (R Z5839 u112 112) u120 120),Z2011,Z2011⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z365 68),(R (R Z4622 u109 109) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1344,(R (R Z5325 u91 91) u126 126),Z1344,Z1344⟩,⟨Z2186,(R (R Z6789 u16 16) u46 46),Z2186,Z2186⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4798 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1554 32),(R Z5498 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u15 Z2408 15),(R (R Z7291 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3577⟩,⟨⟨Z970,(R (R Z4884 u78 78) u112 112),Z970,Z970⟩,⟨Z1815,(R Z5714 u124 124),Z1815,Z1815⟩,⟨Z2677,(R (R Z7642 u64 64) u128 128),Z2677,Z2677⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4310,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1191 32),(R Z5211 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2030,(R (R Z5864 u120 120) u126 126),Z2030,Z2030⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4709 u120 120) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5415 u124 124) u126 126),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2223,(R Z6939 u16 16),Z2223,Z2223⟩,Z3237⟩,⟨⟨(R u15 Z721 15),(R (R Z4818 u78 78) u109 109),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1570 15),Z5531,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z7398 u16 16),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3633⟩,⟨⟨(R u68 Z1016 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R Z5749 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4374,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),Z5234,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z6292 u64 64) u128 128),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z488 u78 78),(R (R Z4761 u78 78) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1485,(R Z5458 u91 91),Z1485,Z1485⟩,⟨Z2245,(R Z7038 u16 16),Z2245,Z2245⟩,Z3355⟩,⟨⟨(R u1 Z819 1),(R (R Z4851 u78 78) u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5559 u109 109) u112 112),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7452 u16 16) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3712⟩,⟨⟨Z1082,(R (R Z5094 u91 91) u109 109),Z1082,Z1082⟩,⟨(R Z1945 u46 46),(R (R Z5786 u124 124) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2748 117),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4162 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,Z5156,Z1125,Z1125⟩,⟨Z1975,(R (R (R Z5820 u109 109) u112 112) u124 124),Z1975,Z1975⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z328 u79 79),(R Z4542 u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1320,(R (R Z5296 u112 112) u126 126),Z1320,Z1320⟩,⟨Z2169,(R (R Z6708 u64 64) u128 128),Z2169,Z2169⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z4784 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1514 32),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2321,(R Z7199 u16 16),Z2321,Z2321⟩,Z3534⟩,⟨⟨Z915,(R (R Z4872 u78 78) u120 120),Z915,Z915⟩,⟨Z1762,(R Z5673 u112 112),Z1762,Z1762⟩,⟨Z2658,(R (R Z7566 u64 64) u128 128),Z2658,Z2658⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4238 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,(R Z5179 u120 120),Z1160,Z1160⟩,⟨Z2016,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2016,Z2016⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4650 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,(R Z5338 u126 126),Z1364,Z1364⟩,⟨Z2194,(R (R Z6873 u64 64) u128 128),Z2194,Z2194⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4804 u78 78) u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1558 32),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2412,(R Z7298 u16 16),Z2412,Z2412⟩,Z3591⟩,⟨⟨(R u4 Z986 4),(R (R Z4888 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z5722 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R (R Z7681 u64 64) u128 128),Z2695,Z2695⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4330 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1200 32),(R Z5217 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R (R Z5870 u120 120) u124 124),Z2038,Z2038⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4722 u124 124) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1455,(R Z5422 u91 91),Z1455,Z1455⟩,⟨Z2228,(R (R (R Z6945 u16 16) u64 64) u128 128),Z2228,Z2228⟩,(R Z3258 u128 128)⟩,⟨⟨(R u15 Z725 15),(R (R Z4822 u78 78) u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1594,(R Z5539 u124 124),Z1594,Z1594⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z7421 u16 16),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3644⟩,⟨⟨(R u53 Z1032 53),(R Z5058 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R (R Z5764 u109 109) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R (R Z7816 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4395 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),(R Z5265 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),(R (R (R Z6348 u16 16) u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u15 Z500 15),(R (R Z4766 u78 78) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1497,(R Z5463 u91 91),Z1497,Z1497⟩,⟨Z2259,(R Z7072 u16 16),Z2259,Z2259⟩,Z3375⟩,⟨⟨(R u65 Z849 65),(R (R Z4855 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5564 u109 109) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R Z7461 u16 16),Z2582,Z2582⟩,Z3729⟩,⟨⟨Z1103,(R (R Z5099 u91 91) u124 124),Z1103,Z1103⟩,⟨Z1955,(R (R Z5792 u109 109) u120 120),Z1955,Z1955⟩,⟨Z2753,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2753,Z2753⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4182 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z5161 u120 120),Z1129,Z1129⟩,⟨Z1984,(R (R Z5829 u109 109) u124 124),Z1984,Z1984⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z333 u79 79),(R Z4578 u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1328,(R (R Z5307 u120 120) u124 124),Z1328,Z1328⟩,⟨Z2176,(R Z6733 u16 16),Z2176,Z2176⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z590 68),(R Z4790 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1519,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1519,Z1519⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R Z7226 u64 64) u128 128),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,Z3543⟩,⟨⟨Z930,(R (R (R Z4876 u78 78) u109 109) u112 112),Z930,Z930⟩,⟨Z1787,(R Z5677 u124 124),Z1787,Z1787⟩,⟨Z2663,(R (R Z7604 u64 64) u128 128),Z2663,Z2663⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4254 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1169,(R (R Z5187 u120 120) u124 124),Z1169,Z1169⟩,⟨Z2022,(R (R Z5851 u112 112) u124 124),Z2022,Z2022⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z379 68),Z4674,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1398,(R Z5386 u120 120),Z1398,Z1398⟩,⟨Z2210,(R Z6886 u16 16),Z2210,Z2210⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z669,(R (R (R Z4809 u78 78) u91 91) u120 120),Z669,Z669⟩,⟨(R u32 Z1562 32),(R (R Z5508 u91 91) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u15 Z2416 15),(R Z7302 u16 16),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3596⟩,⟨⟨(R u68 Z1002 68),(R (R Z4892 u78 78) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R (R Z5729 u109 109) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2716 u124 124),(R (R Z7704 u64 64) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4350 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1211,Z5224,Z1211,Z1211⟩,⟨Z2047,Z6080,Z2047,Z2047⟩,(R u121 Z2938 121)⟩,⟨⟨Z453,(R Z4752 u78 78),Z453,Z453⟩,⟨Z1472,(R (R Z5428 u91 91) u124 124),Z1472,Z1472⟩,⟨Z2236,(R (R Z7015 u64 64) u128 128),Z2236,Z2236⟩,Z3263⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4838 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5547 u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7434 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u117 Z1058 117),Z5067,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R (R Z5770 u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),(R (R Z7831 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3880⟩⟩,⟨⟨⟨Z249,(R Z4414 u126 126),Z249,Z249⟩,⟨(R u121 Z1280 121),(R Z5274 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6560,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4770 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1501 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2270,(R (R Z7078 u16 16) u46 46),Z2270,Z2270⟩,Z3417⟩,⟨⟨Z882,(R (R Z4860 u78 78) u109 109),Z882,Z882⟩,⟨Z1706,(R (R Z5570 u112 112) u126 126),Z1706,Z1706⟩,⟨Z2607,(R (R (R Z7473 u16 16) u64 64) u128 128),Z2607,Z2607⟩,Z3737⟩,⟨⟨Z1108,Z5106,Z1108,Z1108⟩,⟨Z1963,(R (R Z5799 u112 112) u124 124),Z1963,Z1963⟩,(R u53 Z2757 53),(R (R Z4034 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4206,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R (R Z5168 u109 109) u120 120),Z1134,Z1134⟩,⟨Z2003,(R (R (R Z5835 u109 109) u124 124) u126 126),Z2003,Z2003⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z346 4),(R Z4594 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,(R Z5318 u91 91),Z1337,Z1337⟩,⟨Z2181,(R Z6783 u16 16),Z2181,Z2181⟩,(R Z3073 u64 64)⟩,⟨⟨(R u15 Z603 15),(R Z4794 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z5494 u91 91),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2404,(R (R Z7277 u64 64) u128 128),Z2404,Z2404⟩,Z3570⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4880 u78 78) u109 109) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,(R (R Z5689 u112 112) u120 120),Z1805,Z1805⟩,⟨Z2668,(R (R Z7631 u64 64) u128 128),Z2668,Z2668⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4290,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R Z5192 u126 126),Z1181,Z1181⟩,⟨Z2026,(R (R Z5858 u120 120) u126 126),Z2026,Z2026⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z404 1),Z4690,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1413 32),(R (R Z5400 u112 112) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2216,(R Z6935 u16 16),Z2216,Z2216⟩,(R Z3232 u64 64)⟩,⟨⟨(R u15 Z717 15),(R Z4814 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1566,Z5526,Z1566,Z1566⟩,⟨(R u15 Z2420 15),Z7353,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3616⟩,⟨⟨(R u68 Z1010 68),(R (R Z4896 u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5737 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4356 u91 91) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5228 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2060,(R Z6236 u16 16),Z2060,Z2060⟩,(R u121 Z2943 121)⟩,⟨⟨Z470,(R Z4757 u78 78),Z470,Z470⟩,⟨Z1476,(R (R Z5450 u91 91) u120 120),Z1476,Z1476⟩,⟨Z2240,(R (R Z7030 u64 64) u128 128),Z2240,Z2240⟩,Z3341⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4844 u78 78),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1611 32),(R Z5551 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7447 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3684⟩,⟨⟨(R u117 Z1065 117),Z5072,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1919 u109 109),(R Z5777 u126 126),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2743 117),(R Z7837 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3884⟩⟩,⟨⟨⟨Z270,(R Z4498 u120 120),Z270,Z270⟩,⟨Z1296,(R Z5282 u124 124),Z1296,Z1296⟩,⟨Z2145,Z6664,Z2145,Z2145⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u4 Z555 4),(R Z4775 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1506,(R (R Z5474 u91 91) u112 112),Z1506,Z1506⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z7166 u64 64) u128 128),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3460⟩,⟨⟨Z897,(R (R Z4864 u78 78) u120 120),Z897,Z897⟩,⟨Z1735,(R (R Z5581 u120 120) u124 124),Z1735,Z1735⟩,⟨Z2611,(R (R Z7483 u16 16) u46 46),Z2611,Z2611⟩,Z3756⟩,⟨⟨Z1116,(R Z5112 u124 124),Z1116,Z1116⟩,⟨Z1967,(R Z5808 u124 124),Z1967,Z1967⟩,(R u53 Z2761 53),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4150,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z5145 u124 124),Z1121,Z1121⟩,⟨Z1972,(R (R Z5814 u124 124) u126 126),Z1972,Z1972⟩,(R u53 Z2807 53)⟩,⟨⟨(R u15 Z301 15),(R Z4526 u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1311,(R (R Z5290 u109 109) u126 126),Z1311,Z1311⟩,⟨Z2163,(R (R Z6688 u64 64) u128 128),Z2163,Z2163⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4781 u78 78) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1511 32),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2318 u46 46),(R Z7193 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3496⟩,⟨⟨Z911,(R (R Z4869 u78 78) u112 112),Z911,Z911⟩,⟨Z1750,Z5657,Z1750,Z1750⟩,⟨Z2644,(R (R Z7521 u64 64) u128 128),Z2644,Z2644⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4226 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,(R (R Z5175 u112 112) u124 124),Z1155,Z1155⟩,⟨Z2012,(R (R Z5840 u112 112) u124 124),Z2012,Z2012⟩,(R Z2857 u120 120)⟩,⟨⟨(R u68 Z366 68),(R Z4626 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,(R Z5326 u91 91),Z1346,Z1346⟩,⟨Z2187,(R Z6790 u16 16),Z2187,Z2187⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4799 u78 78) u91 91),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1555 32),(R (R Z5499 u91 91) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2409,(R (R Z7292 u64 64) u128 128),Z2409,Z2409⟩,Z3579⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R Z5717 u109 109),Z1816,Z1816⟩,⟨Z2678,(R (R Z7659 u64 64) u128 128),Z2678,Z2678⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4314 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1195,(R Z5212 u91 91),Z1195,Z1195⟩,⟨Z2032,(R Z5865 u120 120),Z2032,Z2032⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4711 u120 120) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5416 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2224,(R Z6940 u16 16),Z2224,Z2224⟩,Z3254⟩,⟨⟨(R u15 Z722 15),(R (R Z4819 u78 78) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1571,Z5532,Z1571,Z1571⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z7400 u16 16),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3635⟩,⟨⟨Z1018,(R (R (R Z4901 u78 78) u124 124) u126 126),Z1018,Z1018⟩,⟨(R u68 Z1863 68),(R (R Z5750 u124 124) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R Z7795 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4382,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),Z5249,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6336 u16 16) u46 46),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u57 Z2948 57)⟩,⟨⟨Z490,(R Z4762 u78 78),Z490,Z490⟩,⟨Z1487,(R (R Z5460 u91 91) u120 120),Z1487,Z1487⟩,⟨Z2248,(R Z7053 u16 16),Z2248,Z2248⟩,Z3357⟩,⟨⟨(R u65 Z840 65),(R (R Z4852 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5561 u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2560,(R (R Z7457 u16 16) u46 46),Z2560,Z2560⟩,Z3716⟩,⟨⟨Z1088,(R (R Z5095 u91 91) u112 112),Z1088,Z1088⟩,⟨(R Z1949 u46 46),(R Z5787 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),(R (R Z7847 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,(R Z5157 u109 109),Z1126,Z1126⟩,⟨Z1976,(R (R Z5822 u109 109) u112 112),Z1976,Z1976⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z329 u79 79),(R Z4558 u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1322,(R Z5299 u120 120),Z1322,Z1322⟩,⟨Z2173,(R (R Z6710 u64 64) u128 128),Z2173,Z2173⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z586 68),(R Z4785 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1515 32),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R Z2395 u109 109) u112 112) u126 126),(R (R (R Z7201 u16 16) u64 64) u128 128),(R (R (R Z2395 u109 109) u112 112) u126 126),(R (R (R Z2395 u109 109) u112 112) u126 126)⟩,Z3536⟩,⟨⟨Z916,(R (R Z4873 u78 78) u124 124),Z916,Z916⟩,⟨Z1764,Z5674,Z1764,Z1764⟩,⟨Z2660,Z7576,Z2660,Z2660⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4242 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,(R Z5180 u124 124),Z1161,Z1161⟩,⟨Z2018,(R (R (R Z5848 u112 112) u120 120) u126 126),Z2018,Z2018⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z4654 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,Z5354,Z1367,Z1367⟩,⟨Z2196,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2196,Z2196⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z657,(R (R (R Z4805 u78 78) u91 91) u109 109),Z657,Z657⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5505 u91 91) u120 120),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2413,(R Z7299 u16 16),Z2413,Z2413⟩,Z3593⟩,⟨⟨(R u4 Z987 4),(R Z4889 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5724,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4338 u91 91) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1202 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2042,(R (R Z5871 u120 120) u126 126),Z2042,Z2042⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z431 65),(R Z4726 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,(R (R Z5423 u91 91) u109 109),Z1469,Z1469⟩,⟨Z2232,(R (R Z6970 u64 64) u128 128),Z2232,Z2232⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z4823 u78 78) u124 124),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5540 u126 126),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2459,(R (R (R Z7422 u16 16) u64 64) u128 128),Z2459,Z2459⟩,Z3645⟩,⟨⟨(R u53 Z1038 53),Z5064,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R (R Z5765 u109 109) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4398,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),(R Z5266 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u15 Z512 15),(R Z4767 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1498,(R (R Z5465 u91 91) u109 109),Z1498,Z1498⟩,⟨Z2264,(R Z7073 u16 16),Z2264,Z2264⟩,Z3376⟩,⟨⟨(R u65 Z851 65),(R (R Z4856 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5565 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z7466 u16 16),Z2585,Z2585⟩,Z3732⟩,⟨⟨Z1104,(R (R Z5100 u91 91) u126 126),Z1104,Z1104⟩,⟨Z1957,(R (R Z5793 u109 109) u124 124),Z1957,Z1957⟩,⟨(R u53 Z2754 53),(R (R Z7852 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4190,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,(R Z5162 u124 124),Z1130,Z1130⟩,⟨Z1998,(R (R (R Z5832 u109 109) u120 120) u124 124),Z1998,Z1998⟩,(R u53 Z2821 53)⟩,⟨⟨Z334,(R Z4582 u126 126),Z334,Z334⟩,⟨Z1331,(R (R Z5308 u120 120) u126 126),Z1331,Z1331⟩,⟨Z2177,(R Z6749 u16 16),Z2177,Z2177⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z4791 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1520,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1520,Z1520⟩,⟨Z2401,Z7236,Z2401,Z2401⟩,Z3550⟩,⟨⟨Z935,(R (R Z4877 u78 78) u109 109),Z935,Z935⟩,⟨Z1788,Z5679,Z1788,Z1788⟩,⟨Z2665,(R (R Z7617 u64 64) u128 128),Z2665,Z2665⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4258,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1172,(R (R Z5188 u120 120) u126 126),Z1172,Z1172⟩,⟨Z2023,(R Z5854 u124 124),Z2023,Z2023⟩,(R u57 Z2917 57)⟩,⟨⟨Z384,(R Z4678 u120 120),Z384,Z384⟩,⟨(R u32 Z1401 32),(R Z5387 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2212,(R Z6902 u16 16),Z2212,Z2212⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R Z4810 u78 78) u91 91) u124 124),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5521,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u15 Z2417 15),(R (R Z7303 u16 16) u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3613⟩,⟨⟨(R u68 Z1004 68),(R Z4893 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R Z5731 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7711 u64 64) u128 128),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4353 u91 91) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1229 u96 96),Z5225,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2050,Z6212,Z2050,Z2050⟩,(R u121 Z2940 121)⟩,⟨⟨Z459,(R (R Z4753 u78 78) u91 91),Z459,Z459⟩,⟨Z1473,(R (R Z5429 u91 91) u126 126),Z1473,Z1473⟩,⟨Z2237,Z7019,Z2237,Z2237⟩,Z3331⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4840 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5548 u124 124),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7435 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3680⟩,⟨⟨(R u117 Z1059 117),Z5068,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),(R (R Z5771 u112 112) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3881⟩⟩,⟨⟨⟨Z251,(R Z4482 u109 109),Z251,Z251⟩,⟨(R Z1282 u91 91),(R Z5275 u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2123 121),(R Z6588 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4772 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1502 32),(R (R Z5470 u91 91) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2272,(R Z7079 u16 16),Z2272,Z2272⟩,Z3420⟩,⟨⟨Z885,(R (R Z4861 u78 78) u112 112),Z885,Z885⟩,⟨Z1712,(R Z5571 u112 112),Z1712,Z1712⟩,⟨Z2608,(R Z7476 u16 16),Z2608,Z2608⟩,Z3738⟩,⟨⟨Z1110,(R Z5108 u112 112),Z1110,Z1110⟩,⟨Z1964,(R Z5801 u112 112),Z1964,Z1964⟩,(R u53 Z2758 53),(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4209,Z35,Z35⟩,⟨Z1135,(R (R Z5169 u109 109) u124 124),Z1135,Z1135⟩,⟨Z2005,(R (R Z5836 u109 109) u124 124),Z2005,Z2005⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z347 4),Z4598,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,(R (R Z5319 u91 91) u109 109),Z1338,Z1338⟩,⟨Z2183,(R Z6784 u16 16),Z2183,Z2183⟩,(R Z3074 u64 64)⟩,⟨⟨Z609,(R (R Z4795 u78 78) u120 120),Z609,Z609⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5495 u91 91) u120 120),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u15 Z2405 15),(R (R Z7282 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3572⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4881 u78 78) u109 109) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,(R (R Z5690 u112 112) u124 124),Z1808,Z1808⟩,⟨Z2671,(R (R Z7632 u64 64) u128 128),Z2671,Z2671⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4298 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,Z5197,Z1182,Z1182⟩,⟨Z2027,(R (R Z5860 u124 124) u126 126),Z2027,Z2027⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4692,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1418,(R Z5408 u120 120),Z1418,Z1418⟩,⟨Z2220,(R Z6936 u16 16),Z2220,Z2220⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z718 15),(R Z4815 u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1567 15),(R Z5528 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2421 15),(R Z7366 u46 46),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3617⟩,⟨⟨(R u68 Z1012 68),(R Z4897 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z5744 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),(R (R Z7731 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4358 u91 91) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5231 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6272,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u121 Z2944 121)⟩,⟨⟨Z476,(R Z4758 u78 78),Z476,Z476⟩,⟨Z1479,(R (R Z5452 u91 91) u126 126),Z1479,Z1479⟩,⟨Z2241,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2241,Z2241⟩,Z3351⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4845 u78 78) u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1617 32),(R Z5552 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7448 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3686⟩,⟨⟨(R u117 Z1067 117),(R Z5084 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R (R Z5783 u120 120) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3885⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z4502 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1299,(R Z5283 u126 126),Z1299,Z1299⟩,⟨Z2151,(R (R Z6669 u64 64) u128 128),Z2151,Z2151⟩,Z2999⟩,⟨⟨(R u4 Z560 4),(R (R Z4776 u78 78) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,(R Z5475 u91 91),Z1507,Z1507⟩,⟨(R Z2292 u124 124),(R (R Z7171 u64 64) u128 128),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3465⟩,⟨⟨Z899,(R (R Z4865 u78 78) u124 124),Z899,Z899⟩,⟨Z1736,(R (R Z5582 u120 120) u126 126),Z1736,Z1736⟩,⟨Z2613,(R (R (R (R Z7485 u16 16) u46 46) u64 64) u128 128),Z2613,Z2613⟩,Z3758⟩,⟨⟨Z1117,(R Z5113 u126 126),Z1117,Z1117⟩,⟨Z1968,(R Z5809 u126 126),Z1968,Z1968⟩,(R u53 Z2762 53),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4157 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,(R Z5150 u112 112),Z1123,Z1123⟩,⟨Z1973,(R Z5815 u124 124),Z1973,Z1973⟩,(R u53 Z2808 53)⟩,⟨⟨Z304,Z4530,Z304,Z304⟩,⟨Z1313,(R (R Z5294 u112 112) u120 120),Z1313,Z1313⟩,⟨Z2164,(R Z6692 u46 46),Z2164,Z2164⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4782 u78 78) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1512 32),(R (R Z5482 u91 91) u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2319 u46 46),(R Z7194 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3498⟩,⟨⟨Z913,(R Z4870 u78 78),Z913,Z913⟩,⟨Z1755,(R Z5660 u124 124),Z1755,Z1755⟩,⟨Z2645,(R (R Z7556 u64 64) u128 128),Z2645,Z2645⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4230,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1157,(R (R Z5176 u112 112) u126 126),Z1157,Z1157⟩,⟨Z2013,(R (R Z5843 u112 112) u120 120),Z2013,Z2013⟩,Z2865⟩,⟨⟨(R u68 Z367 68),(R (R Z4634 u109 109) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,Z5328,Z1349,Z1349⟩,⟨Z2188,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2188,Z2188⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4802 u78 78) u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5500 u91 91) u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u15 Z2410 15),(R Z7296 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3586⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5718 u112 112),Z1818,Z1818⟩,⟨Z2679,(R (R Z7672 u64 64) u128 128),Z2679,Z2679⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4322 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1197 32),(R Z5213 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2033,(R (R Z5866 u124 124) u126 126),Z2033,Z2033⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4714 u120 120) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5419 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2225,(R (R Z6942 u16 16) u46 46),Z2225,Z2225⟩,Z3256⟩,⟨⟨(R u15 Z723 15),(R Z4820 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1572 15),(R Z5535 u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z7409 u16 16),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3641⟩,⟨⟨Z1023,(R (R Z4902 u78 78) u124 124),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5758 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4386,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R Z5260 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6340 u16 16),Z2083,Z2083⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z491 u78 78),(R (R Z4764 u78 78) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1495,(R (R Z5461 u91 91) u124 124),Z1495,Z1495⟩,⟨Z2254,Z7059,Z2254,Z2254⟩,Z3359⟩,⟨⟨(R u65 Z843 65),(R Z4853 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5562 u109 109) u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2576,(R Z7458 u16 16),Z2576,Z2576⟩,Z3719⟩,⟨⟨Z1093,(R Z5096 u91 91),Z1093,Z1093⟩,⟨Z1952,(R Z5788 u126 126),Z1952,Z1952⟩,⟨(R u117 Z2751 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4174 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z5158 u112 112),Z1127,Z1127⟩,⟨Z1977,(R (R Z5824 u109 109) u120 120),Z1977,Z1977⟩,(R u53 Z2818 53)⟩,⟨⟨Z330,Z4566,Z330,Z330⟩,⟨Z1325,(R Z5300 u124 124),Z1325,Z1325⟩,⟨Z2174,(R (R Z6712 u64 64) u128 128),Z2174,Z2174⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z587 68),(R Z4787 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1516 32),(R (R Z5487 u91 91) u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126),Z7215,(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126)⟩,Z3539⟩,⟨⟨Z917,(R (R Z4874 u78 78) u126 126),Z917,Z917⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨Z2661,(R (R Z7577 u64 64) u128 128),Z2661,Z2661⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4246 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1163,(R Z5181 u126 126),Z1163,Z1163⟩,⟨Z2020,(R (R Z5849 u112 112) u120 120),Z2020,Z2020⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4658 u112 112) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5369 u120 120),Z1394,Z1394⟩,⟨Z2198,(R (R Z6882 u64 64) u128 128),Z2198,Z2198⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z658,(R (R (R Z4806 u78 78) u91 91) u112 112),Z658,Z658⟩,⟨(R u32 Z1560 32),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u15 Z2414 15),(R Z7300 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3594⟩,⟨⟨(R u4 Z989 4),(R (R Z4890 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z7687 u64 64) u128 128),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4342 u91 91) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1205,(R (R Z5219 u91 91) u124 124),Z1205,Z1205⟩,⟨Z2044,(R (R Z5872 u124 124) u126 126),Z2044,Z2044⟩,(R u121 Z2936 121)⟩,⟨⟨Z436,(R Z4730 u126 126),Z436,Z436⟩,⟨Z1470,(R (R Z5424 u91 91) u112 112),Z1470,Z1470⟩,⟨Z2233,(R (R Z6991 u64 64) u128 128),Z2233,Z2233⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R (R Z4824 u78 78) u126 126),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5542,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7424 u16 16),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u117 Z1053 117),(R Z5065 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R (R Z5766 u109 109) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3878⟩⟩,⟨⟨⟨Z225,(R Z4406 u120 120),Z225,Z225⟩,⟨(R u121 Z1271 121),(R Z5270 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4768 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1499,(R (R Z5466 u91 91) u112 112),Z1499,Z1499⟩,⟨Z2266,(R Z7076 u16 16),Z2266,Z2266⟩,Z3382⟩,⟨⟨Z859,(R (R Z4857 u78 78) u126 126),Z859,Z859⟩,⟨(R u65 Z1698 65),(R (R Z5568 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,(R (R (R Z7467 u16 16) u64 64) u128 128),Z2600,Z2600⟩,Z3733⟩,⟨⟨Z1105,(R Z5101 u91 91),Z1105,Z1105⟩,⟨Z1959,(R Z5795 u109 109),Z1959,Z1959⟩,(R u53 Z2755 53),(R (R Z4018 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4194 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,(R Z5163 u126 126),Z1131,Z1131⟩,⟨Z1999,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1999,Z1999⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z335 4),Z4586,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,(R Z5309 u120 120),Z1335,Z1335⟩,⟨Z2179,(R Z6764 u16 16),Z2179,Z2179⟩,(R u121 Z3039 121)⟩,⟨⟨Z599,(R (R Z4792 u78 78) u112 112),Z599,Z599⟩,⟨Z1531,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1531,Z1531⟩,⟨Z2402,(R (R Z7237 u64 64) u128 128),Z2402,Z2402⟩,Z3557⟩,⟨⟨Z938,(R (R Z4878 u78 78) u109 109),Z938,Z938⟩,⟨Z1789,(R (R Z5683 u109 109) u120 120),Z1789,Z1789⟩,⟨Z2666,(R (R Z7622 u64 64) u128 128),Z2666,Z2666⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4266,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1175,(R Z5189 u120 120),Z1175,Z1175⟩,⟨Z2024,(R Z5855 u126 126),Z2024,Z2024⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z389 1),(R Z4682 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1404,(R (R Z5393 u109 109) u120 120),Z1404,Z1404⟩,⟨Z2213,(R (R Z6916 u64 64) u128 128),Z2213,Z2213⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R (R Z4811 u78 78) u91 91) u126 126),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1564,Z5523,Z1564,Z1564⟩,⟨Z2418,(R Z7304 u16 16),Z2418,Z2418⟩,Z3614⟩,⟨⟨(R u68 Z1006 68),(R (R Z4894 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z7722 u64 64) u128 128),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4354 u91 91) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5226,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2052,(R (R Z6230 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2941 121)⟩,⟨⟨Z461,(R Z4754 u78 78),Z461,Z461⟩,⟨Z1474,(R Z5430 u91 91),Z1474,Z1474⟩,⟨Z2238,(R (R Z7021 u64 64) u128 128),Z2238,Z2238⟩,Z3337⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z4842 u78 78) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1607 32),(R Z5549 u126 126),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z7443 u16 16) u64 64) u128 128),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3682⟩,⟨⟨(R u117 Z1062 117),(R Z5070 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),(R (R Z5772 u112 112) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z7834,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3882⟩⟩,⟨⟨⟨Z254,(R Z4486 u112 112),Z254,Z254⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z548 4),(R Z4773 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1503 32),(R (R Z5471 u91 91) u126 126),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R (R Z7081 u16 16) u64 64) u128 128),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3456⟩,⟨⟨Z887,(R Z4862 u78 78),Z887,Z887⟩,⟨Z1729,(R Z5573 u120 120),Z1729,Z1729⟩,⟨Z2609,(R (R (R Z7478 u16 16) u64 64) u128 128),Z2609,Z2609⟩,Z3739⟩,⟨⟨Z1114,Z5109,Z1114,Z1114⟩,⟨Z1965,(R Z5805 u126 126),Z1965,Z1965⟩,(R u53 Z2759 53),(R (R Z4042 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4211,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R (R Z5170 u109 109) u126 126),Z1151,Z1151⟩,⟨Z2007,(R (R Z5837 u109 109) u126 126),Z2007,Z2007⟩,(R u117 Z2846 117)⟩,⟨⟨(R u4 Z353 4),(R Z4606 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1339,(R (R Z5320 u91 91) u112 112),Z1339,Z1339⟩,⟨Z2184,(R Z6787 u16 16),Z2184,Z2184⟩,(R Z3075 u64 64)⟩,⟨⟨(R u15 Z615 15),(R (R Z4796 u78 78) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R Z5496 u91 91) u124 124),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2406,(R (R Z7286 u64 64) u128 128),Z2406,Z2406⟩,Z3574⟩,⟨⟨(R Z968 u91 91),(R (R Z4882 u78 78) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1813,(R (R Z5702 u120 120) u124 124),Z1813,Z1813⟩,⟨Z2673,Z7635,Z2673,Z2673⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4302 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1184 32),(R Z5201 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2028,(R Z5861 u124 124),Z2028,Z2028⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),(R Z4698 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5412 u120 120) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2221,(R Z6937 u16 16),Z2221,Z2221⟩,(R Z3234 u64 64)⟩,⟨⟨(R u15 Z719 15),(R Z4816 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1568,(R Z5529 u124 124),Z1568,Z1568⟩,⟨Z2444,(R (R Z7391 u64 64) u128 128),Z2444,Z2444⟩,Z3619⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R (R Z5747 u120 120) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4362 u91 91) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5232 u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2079 u120 120),(R Z6280 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2945 121)⟩,⟨⟨Z482,(R Z4759 u78 78),Z482,Z482⟩,⟨Z1481,(R (R Z5456 u91 91) u109 109),Z1481,Z1481⟩,⟨Z2242,(R (R Z7035 u64 64) u128 128),Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u1 Z814 1),(R (R Z4846 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5555 u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7449 u16 16) u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩,⟨⟨(R u117 Z1069 117),(R Z5091 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R (R Z5784 u120 120) u126 126),Z1931,Z1931⟩,⟨(R u117 Z2745 117),(R (R Z7841 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3886⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z4506 u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,(R (R Z5285 u109 109) u112 112),Z1302,Z1302⟩,⟨(R Z2157 u46 46),(R (R Z6670 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4777 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1508,(R (R Z5477 u91 91) u120 120),Z1508,Z1508⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z7172 u64 64) u128 128),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3467⟩,⟨⟨Z903,(R (R Z4866 u78 78) u126 126),Z903,Z903⟩,⟨Z1743,(R Z5583 u120 120),Z1743,Z1743⟩,⟨Z2623,(R (R (R Z7487 u16 16) u64 64) u128 128),Z2623,Z2623⟩,Z3759⟩,⟨⟨Z1118,Z5129,Z1118,Z1118⟩,⟨Z1969,(R (R Z5811 u120 120) u124 124),Z1969,Z1969⟩,(R u117 Z2785 117),(R Z4130 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4159 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,(R Z5154 u124 124),Z1124,Z1124⟩,⟨Z1974,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1974,Z1974⟩,(R u53 Z2809 53)⟩,⟨⟨Z317,(R Z4538 u120 120),Z317,Z317⟩,⟨Z1319,(R (R Z5295 u112 112) u124 124),Z1319,Z1319⟩,⟨Z2167,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2167,Z2167⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z581 68),(R Z4783 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1513 32),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2320 u46 46),(R (R Z7198 u16 16) u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3501⟩,⟨⟨Z914,(R Z4871 u78 78),Z914,Z914⟩,⟨Z1760,(R Z5669 u124 124),Z1760,Z1760⟩,⟨Z2647,(R (R Z7560 u64 64) u128 128),Z2647,Z2647⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4234,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,(R Z5177 u112 112),Z1158,Z1158⟩,⟨Z2014,(R (R Z5844 u112 112) u124 124),Z2014,Z2014⟩,Z2878⟩,⟨⟨(R u68 Z371 68),(R (R Z4638 u109 109) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,(R Z5336 u120 120),Z1363,Z1363⟩,⟨Z2189,Z6831,Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4803 u78 78) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u15 Z2411 15),(R Z7297 u16 16),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3589⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R Z5721 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,(R (R Z7677 u64 64) u128 128),Z2684,Z2684⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4326 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1198,(R (R Z5215 u91 91) u112 112),Z1198,Z1198⟩,⟨Z2034,(R (R (R Z5869 u120 120) u124 124) u126 126),Z2034,Z2034⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z428 65),(R Z4718 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5421 u91 91),Z1447,Z1447⟩,⟨Z2226,(R Z6943 u16 16),Z2226,Z2226⟩,Z3257⟩,⟨⟨(R u15 Z724 15),(R Z4821 u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1573 15),(R Z5538 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2452 u79 79) u112 112),(R (R (R Z7410 u16 16) u64 64) u128 128),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3642⟩,⟨⟨(R u53 Z1027 53),(R (R Z4903 u78 78) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R (R Z5761 u109 109) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4393 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1256,(R Z5261 u112 112),Z1256,Z1256⟩,⟨(R u57 Z2086 57),(R (R (R Z6346 u16 16) u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2950 57)⟩,⟨⟨Z493,(R (R Z4765 u78 78) u124 124),Z493,Z493⟩,⟨Z1496,(R (R Z5462 u91 91) u126 126),Z1496,Z1496⟩,⟨Z2256,(R Z7071 u16 16),Z2256,Z2256⟩,Z3372⟩,⟨⟨(R u65 Z845 65),(R Z4854 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5563 u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R (R (R Z7460 u16 16) u64 64) u128 128),Z2581,Z2581⟩,Z3722⟩,⟨⟨Z1098,(R (R Z5098 u91 91) u120 120),Z1098,Z1098⟩,⟨Z1954,(R (R Z5789 u109 109) u112 112),Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4178 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z5159,Z1128,Z1128⟩,⟨Z1982,(R (R Z5826 u109 109) u126 126),Z1982,Z1982⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z332 u79 79),(R Z4574 u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1326,(R Z5303 u120 120),Z1326,Z1326⟩,⟨Z2175,(R Z6716 u16 16),Z2175,Z2175⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z589 68),(R Z4788 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1518,(R (R Z5488 u91 91) u112 112),Z1518,Z1518⟩,⟨(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),Z7225,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126)⟩,Z3540⟩,⟨⟨Z924,(R Z4875 u78 78),Z924,Z924⟩,⟨Z1782,(R Z5676 u120 120),Z1782,Z1782⟩,⟨Z2662,(R (R Z7587 u64 64) u128 128),Z2662,Z2662⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4250,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,Z5182,Z1167,Z1167⟩,⟨Z2021,(R (R (R Z5850 u112 112) u124 124) u126 126),Z2021,Z2021⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z4666 u112 112) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1395 32),(R Z5375 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2207,(R (R Z6883 u64 64) u128 128),Z2207,Z2207⟩,(R Z3180 u64 64)⟩,⟨⟨Z660,(R (R Z4808 u78 78) u91 91),Z660,Z660⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5507 u91 91) u124 124),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2415,(R Z7301 u16 16),Z2415,Z2415⟩,Z3595⟩,⟨⟨(R u68 Z999 68),(R (R Z4891 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),(R (R Z5728 u109 109) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2715 u120 120),(R (R Z7696 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4346 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1209,(R Z5221 u91 91),Z1209,Z1209⟩,⟨Z2046,(R Z6044 u16 16),Z2046,Z2046⟩,(R u121 Z2937 121)⟩,⟨⟨Z440,(R Z4751 u78 78),Z440,Z440⟩,⟨Z1471,(R (R Z5427 u91 91) u120 120),Z1471,Z1471⟩,⟨Z2234,(R (R Z7008 u64 64) u128 128),Z2234,Z2234⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z4825 u78 78),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5544 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z7433 u16 16) u64 64) u128 128),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3671⟩,⟨⟨(R u117 Z1056 117),(R Z5066 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z5768 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3879⟩⟩,⟨⟨⟨Z228,(R Z4410 u124 124),Z228,Z228⟩,⟨(R u121 Z1279 121),Z5271,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R (R Z6529 u64 64) u128 128),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z543 u91 91),(R (R Z4769 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,(R Z5467 u91 91),Z1500,Z1500⟩,⟨Z2267,(R Z7077 u16 16),Z2267,Z2267⟩,Z3413⟩,⟨⟨Z864,(R Z4858 u78 78),Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R Z5569 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z7472 u16 16),Z2602,Z2602⟩,Z3735⟩,⟨⟨Z1107,Z5103,Z1107,Z1107⟩,⟨Z1961,(R (R Z5798 u112 112) u120 120),Z1961,Z1961⟩,(R u53 Z2756 53),(R (R Z4021 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4198,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1132,(R Z5166 u109 109),Z1132,Z1132⟩,⟨Z2001,(R (R Z5834 u109 109) u120 120),Z2001,Z2001⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z341 4),(R Z4590 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R (R Z5310 u124 124) u126 126),Z1336,Z1336⟩,⟨Z2180,Z6770,Z2180,Z2180⟩,Z3072⟩,⟨⟨(R u15 Z602 15),(R Z4793 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5493 u91 91) u112 112),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2403,(R (R Z7247 u64 64) u128 128),Z2403,Z2403⟩,Z3566⟩,⟨⟨Z941,(R (R (R Z4879 u78 78) u109 109) u120 120),Z941,Z941⟩,⟨Z1799,(R (R Z5684 u109 109) u124 124),Z1799,Z1799⟩,⟨Z2667,(R (R Z7626 u64 64) u128 128),Z2667,Z2667⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4282 u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1177,(R (R Z5190 u124 124) u126 126),Z1177,Z1177⟩,⟨Z2025,(R (R Z5857 u120 120) u124 124),Z2025,Z2025⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z398 1),(R Z4686 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1407 32),(R (R Z5394 u109 109) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2215,(R Z6917 u16 16),Z2215,Z2215⟩,Z3211⟩,⟨⟨(R u15 Z716 15),(R (R Z4812 u78 78) u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1565 15),(R Z5525 u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2419 15),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3615⟩,⟨⟨(R u68 Z1008 68),(R (R Z4895 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R Z5735 u112 112) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3859⟩⟩,⟨⟨⟨Z175,(R (R Z4355 u91 91) u120 120),Z175,Z175⟩,⟨(R Z1231 u120 120),(R Z5227 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2055,(R (R Z6232 u64 64) u128 128),Z2055,Z2055⟩,(R u121 Z2942 121)⟩,⟨⟨Z462,(R Z4756 u78 78),Z462,Z462⟩,⟨Z1475,(R Z5445 u91 91),Z1475,Z1475⟩,⟨Z2239,(R (R Z7026 u64 64) u128 128),Z2239,Z2239⟩,Z3339⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z4843 u78 78),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1608 32),Z5550,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7444 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3683⟩,⟨⟨(R u117 Z1064 117),(R Z5071 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),(R Z5773 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3883⟩⟩,⟨⟨⟨Z264,Z4490,Z264,Z264⟩,⟨Z1291,(R Z5281 u120 120),Z1291,Z1291⟩,⟨Z2136,(R (R Z6652 u64 64) u128 128),Z2136,Z2136⟩,(R u121 Z2982 121)⟩,⟨⟨(R u4 Z554 4),(R Z4774 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),(R Z5472 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2290 u112 112),(R (R Z7127 u64 64) u128 128),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3458⟩,⟨⟨Z895,(R Z4863 u78 78),Z895,Z895⟩,⟨Z1734,(R Z5574 u124 124),Z1734,Z1734⟩,⟨Z2610,(R (R (R Z7482 u16 16) u64 64) u128 128),Z2610,Z2610⟩,Z3741⟩,⟨⟨Z1115,(R Z5111 u120 120),Z1115,Z1115⟩,⟨Z1966,(R Z5807 u120 120),Z1966,Z1966⟩,(R u53 Z2760 53),(R (R Z4044 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4214,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,(R Z5172 u112 112),Z1153,Z1153⟩,⟨Z2010,(R Z5838 u112 112),Z2010,Z2010⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z361 68),(R Z4610 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1340,(R (R Z5323 u91 91) u120 120),Z1340,Z1340⟩,⟨Z2185,(R Z6788 u16 16),Z2185,Z2185⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4797 u78 78) u126 126),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1553,(R (R Z5497 u91 91) u126 126),Z1553,Z1553⟩,⟨Z2407,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2407,Z2407⟩,Z3575⟩,⟨⟨(R Z969 u91 91),(R (R Z4883 u78 78) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1814,(R (R Z5705 u124 124) u126 126),Z1814,Z1814⟩,⟨Z2674,Z7641,Z2674,Z2674⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4306 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1186,(R Z5204 u120 120),Z1186,Z1186⟩,⟨Z2029,(R (R Z5863 u120 120) u124 124),Z2029,Z2029⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z421 65),(R Z4702 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5413 u120 120) u126 126),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2222,(R Z6938 u16 16),Z2222,Z2222⟩,(R Z3235 u64 64)⟩,⟨⟨(R u15 Z720 15),(R Z4817 u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1569 15),(R Z5530 u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z7396 u64 64) u128 128),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3620⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R (R Z5748 u120 120) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4366 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5233 u126 126),Z1235,Z1235⟩,⟨(R (R Z2080 u112 112) u120 120),Z6284,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z2946⟩,⟨⟨(R Z487 u78 78),(R (R Z4760 u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1484,(R (R Z5457 u91 91) u112 112),Z1484,Z1484⟩,⟨Z2243,(R (R Z7036 u64 64) u128 128),Z2243,Z2243⟩,Z3353⟩,⟨⟨(R u1 Z817 1),(R (R Z4847 u78 78) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5556 u124 124),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7450 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3710⟩,⟨⟨Z1076,(R Z5093 u91 91),Z1076,Z1076⟩,⟨Z1937,(R Z5785 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨Z277,Z4510,Z277,Z277⟩,⟨Z1305,(R (R Z5288 u109 109) u120 120),Z1305,Z1305⟩,⟨(R Z2159 u46 46),(R (R Z6672 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z566 4),(R Z4779 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,(R (R Z5478 u91 91) u124 124),Z1509,Z1509⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7173 u16 16),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3489⟩,⟨⟨Z905,(R Z4867 u78 78),Z905,Z905⟩,⟨Z1744,(R (R Z5584 u124 124) u126 126),Z1744,Z1744⟩,⟨Z2634,(R (R (R Z7488 u16 16) u64 64) u128 128),Z2634,Z2634⟩,Z3760⟩,⟨⟨Z1119,(R Z5131 u112 112),Z1119,Z1119⟩,⟨Z1970,(R (R Z5812 u120 120) u126 126),Z1970,Z1970⟩,(R u117 Z2786 117),Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23021 ok23021)
