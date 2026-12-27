import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s34161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 6936642382528994508814) (lf 90117)) (node (lf 88255274414891845003001860) (lf 918829992098775070) (lf 6936804530807277813808) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 927853685504589876) (lf 14161584323) (lf 14161584323)) (node (lf 128108541542600) (lf 117655798153302) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 116558836850718) (lf 8559982885914686996500) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1026907583976079390) (lf 7969885255928744820796) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 138552290164790) (lf 13893198019) (lf 13893198019)) (node (lf 13577312604388730732592) (lf 124804099981326) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 98964099989511) (lf 8560117995003019984918) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 16913104940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1135024766324490298) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609606975676) (lf 140752723410980) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 221197) (lf 117655797940229) (lf 936845484885409824) (lf 221197)) (node (lf 1548349) (lf 8412553062806469427246) (lf 1548349) (lf 1548349)) (node (lf 69825364353055) (lf 123159531077710) (lf 69825364353055) (lf 69825364353055)) (node (lf 3391789) (lf 6493920523659648335884) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3424615) (lf 8559982882616152113166) (lf 1204363)) (node (lf 96218610196643) (lf 123155905953822) (lf 1153024870511509552) (lf 96218610196643)) (node (lf 8412634141899923931268) (lf 138552693653556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 16913268856) (lf 1958125) (lf 1958125))) (node (node (lf 43433863667727) (lf 98964972404780) (lf 6936768486617095995412) (lf 43433863667727)) (node (lf 97318524510351) (lf 927837185984806956) (lf 1153035867104346182) (lf 97318524510351)) (node (lf 52232238784583) (lf 125359358771254) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023651) (lf 124804636344342) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 963872583764852794) (lf 1153049058022850582) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 139652204838956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 9371981919621785370682) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118554302) (lf 1022431476434206768) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 52229017165851) (lf 139653010219134) (lf 103360401735712) (lf 52229017165851)) (node (lf 1564735) (lf 927837188266770478) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 138553499172942) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 693631314737446924) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3391859) (lf 7674638246268285353998) (lf 1105927)) (node (lf 7046766629) (lf 963882481047224350) (lf 1153040263674527792) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 9371981916323250487348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 1144040757646000230) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600842271574514024582) (lf 8053424133) (lf 140747421237268) (lf 7600842271574514024582)) (node (lf 8781505959233624260750) (lf 138550545121324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656526) (lf 139646433361974) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980549813) (lf 1022424877887946778) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 13691297912) (lf 8560081968405024210970) (lf 5972893717)) (node (lf 3825655849) (lf 126451354222636) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 126458065944678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 891816086956720188) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431759) (lf 1144040757645852677) (lf 140750776483872) (lf 52231030431759)) (node (lf 69823216672815) (lf 138553498910766) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 117661972234326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522881) (lf 6789194529629104635916) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1153035863346249742) (lf 1253511)) (node (lf 3154485291) (lf 116558836727838) (lf 8560145035292481929272) (lf 3154485291)) (node (lf 14027399367) (lf 1144016568389681206) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 1022424876948422668) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 95666438012974) (lf 972859988789952534) (lf 14026940557)) (node (lf 1466419) (lf 963872580610506796) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 927843785336537146) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783959) (lf 124807320944672) (lf 17114783959) (lf 17114783959))) (node (node (lf 102815008776339) (lf 15034122373) (lf 8560226083593100328986) (lf 102815008776339)) (node (lf 11584834534455803985946) (lf 810743598491795502) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 977398781112287384) (lf 16913268940) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227927) (lf 140752723689542) (lf 3227927) (lf 3227927))) (node (node (lf 2214846489) (lf 783713199668428830) (lf 846766896207855652) (lf 2214846489)) (node (lf 4228325409) (lf 837768490630168628) (lf 4228325409) (lf 4228325409)) (node (lf 1908841) (lf 1144040763417411686) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 7674692288364302270476) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 675618011578810382) (lf 155659)) (node (lf 810740302977712260) (lf 1135002774212558878) (lf 7674674293757002055728) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 112162266546228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541313192) (lf 1144031961552978006) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403045515) (lf 123155906617374) (lf 828743699054985236) (lf 10403045515)) (node (lf 1433647) (lf 1035914783767707678) (lf 936852082894962748) (lf 1433647)) (node (lf 114912724082829) (lf 126458065109046) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1022401787740766228) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 102263507337270) (lf 846759199626461206) (lf 117108257235091)) (node (lf 101716973740197) (lf 123159127375916) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 123157785477178) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884563640414) (lf 1022421580158320678) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 270357) (lf 138552827101191) (lf 140749299908640) (lf 270357)) (node (lf 4094124085) (lf 1135009372356165678) (lf 4094124085) (lf 4094124085)) (node (lf 15101264080) (lf 116562057953358) (lf 15101264080) (lf 15101264080)) (node (lf 3359023) (lf 7305577262904345001996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3309929) (lf 846754799298019342) (lf 1597587)) (node (lf 783718705347707014) (lf 86869472100382) (lf 855780692532379696) (lf 783718705347707014)) (node (lf 56630151028807) (lf 963869284357554228) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941675) (lf 1135033565236215908) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723245044590043142) (lf 102258474057735) (lf 1153018271562596372) (lf 81605370723245044590043142)) (node (lf 131404458762415) (lf 1026916379263352876) (lf 140751447769168) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 16913268790) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056403) (lf 1022435872735952918) (lf 2056403) (lf 2056403))) (node (node (lf 711652314142883974) (lf 102263507845178) (lf 855768595756744730) (lf 711652314142883974)) (node (lf 34638441930791) (lf 138552827101228) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 138550948331578) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249059068) (lf 846777891659677752) (lf 17249059068) (lf 17249059068))) (node (node (lf 34636831121423) (lf 125353251962980) (lf 972881979022753824) (lf 34636831121423)) (node (lf 8523341883) (lf 123159530815534) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1035941171509903438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309881) (lf 828739301008474124) (lf 3309881) (lf 3309881)))) (node (node (node (lf 581639) (lf 3252619) (lf 6936804512115580141582) (lf 581639)) (node (lf 11342766245) (lf 112160790216734) (lf 7010609525898806263864) (lf 11342766245)) (node (lf 1646665) (lf 138550545678388) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 139654889193584) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 139646432804869) (lf 6936669408524805292054) (lf 3288473615)) (node (lf 3288719401) (lf 113254932594732) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434569) (lf 927853685907243066) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1130522264061280282) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 139651668025470) (lf 7674674281662374150170) (lf 10268893333)) (node (lf 8120639529) (lf 8053981228) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882121) (lf 139652205478014) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 1044938474623098940) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572064459407374) (lf 8053981191) (lf 127550328913952) (lf 86441664369572064459407374)) (node (lf 140200551866543) (lf 1026916380605972526) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 15034122352) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 7674638245168773726220) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253509) (lf 3539327) (lf 5682272796012252938260) (lf 1253509)) (node (lf 11745452195) (lf 8412679154799943008286) (lf 7969885253729721565240) (lf 11745452195)) (node (lf 14564270277) (lf 125358016593974) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 137998105296908) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 138550143131694) (lf 7674593214670058078230) (lf 1543675923)) (node (lf 3691405347) (lf 102262098051116) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322190992) (lf 963886880972783674) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13872496543863466164312) (lf 124808529051680) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102265185853586) (lf 14228168816) (lf 1153049058291286042) (lf 102265185853586)) (node (lf 105016045559979) (lf 927837185984872494) (lf 105016045559979) (lf 105016045559979)) (node (lf 778315) (lf 125358016757860) (lf 778315) (lf 778315)) (node (lf 3490079) (lf 124809066037336) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 112160789594142) (lf 6936768496512700645414) (lf 1335331)) (node (lf 4094042145) (lf 1026919677798301748) (lf 4094042145) (lf 4094042145)) (node (lf 62129454243913) (lf 16913170552) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342673) (lf 7231979437793722482700) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7010438366023221690382) (lf 77978150488493595035746308)) (node (lf 1026919682362613892) (lf 7896017198347805163550) (lf 1153022671488221232) (lf 1026919682362613892)) (node (lf 1459221259681832964) (lf 7896134304032744914996) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 892971) (lf 125359358935140) (lf 892971) (lf 892971))) (node (node (lf 13624369291) (lf 86870344990750) (lf 936830091722489876) (lf 13624369291)) (node (lf 34637770711055) (lf 1144001175227334686) (lf 1153040264479834172) (lf 34637770711055)) (node (lf 130306155323533) (lf 139652204838966) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 1022418280415428628) (lf 679987) (lf 679987))) (node (node (lf 954846693886673028) (lf 14228168758) (lf 8560145016600784257046) (lf 954846693886673028)) (node (lf 99517816152213) (lf 138552290164780) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 8486529196882861523002) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884494345342271550) (lf 828759095103651888) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4093812749) (lf 15033491568) (lf 936849882931986464) (lf 4093812749)) (node (lf 499757) (lf 123158993944622) (lf 499757) (lf 499757)) (node (lf 140752589619408) (lf 8486466157483194499150) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522863) (lf 1153002877862707212) (lf 3522863) (lf 3522863)))) (node (node (node (lf 106501) (lf 3285391) (lf 972855590743441422) (lf 106501)) (node (lf 1035923583015338118) (lf 7896044219945569435678) (lf 8560172052492199690288) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 123157382889524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 1144039658134306916) (lf 1958059) (lf 1958059))) (node (node (lf 96217938911371) (lf 15033475116) (lf 1153022669609173012) (lf 96217938911371)) (node (lf 105015105872015) (lf 1144009971319816236) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 125352379449398) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 137999044313114) (lf 1728691) (lf 1728691))) (node (node (lf 963857191810515078) (lf 117661435469910) (lf 972862187813208090) (lf 963857191810515078)) (node (lf 34638307581975) (lf 15033303084) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 963883583645859918) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249042656) (lf 1022424879901212728) (lf 17249042656) (lf 17249042656))) (node (node (lf 34636696870935) (lf 138553767010404) (lf 891820483057057824) (lf 34636696870935)) (node (lf 4228243487) (lf 138552693604398) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132933) (lf 113257751642190) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 936825693675978764) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3449251) (lf 7674692289463813898254) (lf 1630343)) (node (lf 11879653541) (lf 1008919576832491550) (lf 7969840217733447778360) (lf 11879653541)) (node (lf 7047028807) (lf 927843783054671926) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 1022398488668962828) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 95666437537838) (lf 8559982887014198624278) (lf 5435957261)) (node (lf 7583703085) (lf 125351036895276) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226540187664) (lf 1035940076964331578) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147447) (lf 140754333941786) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 1026933973664432206) (lf 7231970438291049119770) (lf 14563877013)) (node (lf 12416614568) (lf 139646433427500) (lf 12416614568) (lf 12416614568)) (node (lf 119311441764553) (lf 117661435297878) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162383) (lf 1022431477776384068) (lf 3162383) (lf 3162383))) (node (node (lf 105014031999119) (lf 139646903238768) (lf 6936768495413189017636) (lf 105014031999119)) (node (lf 139650796044462) (lf 1035923579860729902) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288167) (lf 1035953272848695396) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 1153018271025725452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384593) (lf 9060614149) (lf 7674521155976508391444) (lf 1384593)) (node (lf 12550758539) (lf 9371909846634584522782) (lf 1153040264211398712) (lf 12550758539)) (node (lf 15638143177) (lf 16913104950) (lf 15638143177) (lf 15638143177)) (node (lf 62129856913457) (lf 1022401787338113038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 116560312565765) (lf 7674638250666331865110) (lf 10134659219)) (node (lf 12148170899) (lf 113263388508204) (lf 12148170899) (lf 12148170899)) (node (lf 712787) (lf 116560715776058) (lf 712787) (lf 712787)) (node (lf 13872496542763149099064) (lf 127558583386144) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214813717) (lf 16913170565) (lf 828753594659684384) (lf 2214813717)) (node (lf 103916399583387) (lf 95665028251694) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523604055) (lf 126457528385638) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 140753059471464) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 123155905871902) (lf 6936804525309719674918) (lf 12013838499)) (node (lf 1441185969646010400) (lf 1144013269854765108) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66528037642341) (lf 123159664525398) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490135) (lf 8560181039900245147660) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 6493947546356924235790) (lf 1597573)) (node (lf 56628540203047) (lf 9371756724247253647390) (lf 7674692308155511570480) (lf 56628540203047)) (node (lf 117111747322053) (lf 123159530864692) (lf 117111747322053) (lf 117111747322053)) (node (lf 811083) (lf 138553901973606) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 138549069389854) (lf 6789140490831622602772) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 810743593928343596) (lf 140750239809598) (lf 91277957943850287122169870)) (node (lf 1062963875027697804) (lf 117655261069366) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 1022425976996937748) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 16912523318) (lf 936831192174034966) (lf 1237015)) (node (lf 134702591025301) (lf 126458065109036) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721043) (lf 9371972912422530613306) (lf 52232775721043) (lf 52232775721043)) (node (lf 140204310388927) (lf 855780692867924016) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 15033491576) (lf 140749836845088) (lf 1302559)) (node (lf 138551150198964) (lf 954876382377787438) (lf 138551150198964) (lf 138551150198964)) (node (lf 811075) (lf 9371909873022863589454) (lf 811075) (lf 811075)) (node (lf 3473717) (lf 6493947545257412608012) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155205) (lf 3457393) (lf 7305658328797149446158) (lf 1155205)) (node (lf 3825541159) (lf 837756400163045406) (lf 8560181059691454447664) (lf 3825541159)) (node (lf 127007486173379) (lf 1026919679140855860) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056363) (lf 126451891175526) (lf 2056363) (lf 2056363))) (node (node (lf 6420178585566483398790) (lf 126450682658821) (lf 7674701299961603538964) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 116560312565804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 138553900974134) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131061) (lf 846761398985261082) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410071) (lf 126457528238085) (lf 6789194537325686030362) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 125351842578476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 113263388852302) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 140752723574840) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431771) (lf 126452763590758) (lf 140750642249760) (lf 52231030431771)) (node (lf 69823216705591) (lf 1026943872020545582) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307497435301) (lf 1144052857642664014) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 6789140486433576091660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598041) (lf 3219847) (lf 1153024868229808142) (lf 598041)) (node (lf 15637815465) (lf 9371873817837565493278) (lf 7305766438277950718008) (lf 15637815465)) (node (lf 5973352521) (lf 1035930175722176566) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 1022413881831981068) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 116559909863429) (lf 846759197344530454) (lf 9731956877)) (node (lf 11879694504) (lf 139646432886828) (lf 11879694504) (lf 11879694504)) (node (lf 114912858316945) (lf 1144026468021420090) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798679) (lf 124806918242336) (lf 7986798679) (lf 7986798679))) (node (node (lf 253979) (lf 113258758340686) (lf 1153024869035114522) (lf 253979)) (node (lf 101716906541208) (lf 7600869301964008489006) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622493337) (lf 125359359623268) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 1022431477910601798) (lf 3326223) (lf 3326223))) (node (node (lf 104464276209806) (lf 139646433427461) (lf 6936804524210208047140) (lf 104464276209806)) (node (lf 4228358201) (lf 1144009971320356910) (lf 4228358201) (lf 4228358201)) (node (lf 9076870068535266394278) (lf 1144039663905783908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 7969822179145682452492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646761) (lf 837756401169678366) (lf 6789095454835348815892) (lf 1646761)) (node (lf 26941055082509) (lf 123155906494494) (lf 7969849227131725791292) (lf 26941055082509)) (node (lf 614411) (lf 1026933971449659446) (lf 614411) (lf 614411)) (node (lf 13577312605488510992432) (lf 1022413881966198798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 1035926877187244037) (lf 7305739397988488773654) (lf 10403111059)) (node (lf 1482805) (lf 125358016593964) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 8412679170193105797178) (lf 14430134467) (lf 14430134467)) (node (lf 141304224719037) (lf 1022413883442593828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1812111373) (lf 1026938371710943318) (lf 846773490995822624) (lf 1812111373)) (node (lf 9224227824150620029082) (lf 7600896323561772761134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523603999) (lf 139651667968112) (lf 8523603999) (lf 8523603999)) (node (lf 3227943) (lf 7674485122781442850828) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 138549068660766) (lf 7969840207837843128358) (lf 8338730055520019054755)) (node (lf 1597507) (lf 837768494254080052) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 1135032464785047638) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 1153049057351761932) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7674512145478718750734) (lf 155653)) (node (lf 99517145063587) (lf 954858789117739038) (lf 7010591507102250238000) (lf 99517145063587)) (node (lf 13624729795) (lf 116561924227124) (lf 13624729795) (lf 13624729795)) (node (lf 128108541542568) (lf 138552827314262) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10403029131) (lf 963857190602063902) (lf 1153006176934510612) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1026907584512950302) (lf 891816086621175868) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 1144027563506122806) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 137998239514638) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 98965107179572) (lf 1153022669743390742) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 139651667968044) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 9371909862027747311674) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609606910140) (lf 1022413883576811558) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 499739) (lf 117655797940231) (lf 972874282441244704) (lf 499739)) (node (lf 4094124085) (lf 8486340039101441851438) (lf 4094124085) (lf 4094124085)) (node (lf 12913288357382309134366) (lf 1026937277098262606) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440941) (lf 6789068428839538032652) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3457383) (lf 1153006176531857422) (lf 1335435)) (node (lf 127004935774371) (lf 1026907583170396190) (lf 7231979457584931782704) (lf 127004935774371)) (node (lf 8412670170696942895236) (lf 1144030865665278004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941731) (lf 139653010145400) (lf 1941731) (lf 1941731))) (node (node (lf 81604190059559036492267526) (lf 8925921324) (lf 7010555462912068419604) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 116559909863468) (lf 1044943972181196870) (lf 105015240155303)) (node (lf 44535523106831) (lf 126458870415414) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 846759199962005526) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 1026922978548154426) (lf 792718200034033690) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 123159664312364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470487) (lf 102262635364410) (lf 52232641470487) (lf 52232641470487)) (node (lf 1148555360443678910) (lf 96763667791920) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18144022421519) (lf 1035953265466703877) (lf 1044938474622779424) (lf 18144022421519)) (node (lf 4228341815) (lf 927837188803641390) (lf 4228341815) (lf 4228341815)) (node (lf 1859747) (lf 1144037464479875150) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 8559982881516640485388) (lf 3473719) (lf 3473719)))) (node (node (node (lf 122887) (lf 3424627) (lf 7969786151448175050766) (lf 122887)) (node (lf 3825606697) (lf 123158993813534) (lf 1044931877553291312) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 98964100481076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 1144052859253276774) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 8926461996) (lf 1153049057888632852) (lf 1187857)) (node (lf 1450033) (lf 1144013269854748716) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 16912416822) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443547861) (lf 1022431474957811738) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825475609) (lf 13691191303) (lf 1153018271965249562) (lf 3825475609)) (node (lf 3825655833) (lf 126451891093548) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270018969750) (lf 14228750448) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3383707) (lf 936852083230507068) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550798358) (lf 1144040758115811430) (lf 114355518177312) (lf 86441664369572614550798358)) (node (lf 69823216672799) (lf 1144037462332391470) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 138552828133462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 6936768482219049484300) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1044913185855619086) (lf 1384583)) (node (lf 3959791659) (lf 138552693473310) (lf 1153025970560024632) (lf 3959791659)) (node (lf 14564270279) (lf 14228750390) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 1022425976460066828) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 95666572230702) (lf 82469680578582) (lf 14027202705)) (node (lf 3691421747) (lf 123157785034796) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 927843785873408058) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781975) (lf 138001460477984) (lf 16577781975) (lf 16577781975))) (node (node (lf 102815008776331) (lf 15034122375) (lf 1153035864151556122) (lf 102815008776331)) (node (lf 11584825526706189451290) (lf 1135006073821233198) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008925627905540248) (lf 139653010784382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277079) (lf 1022435876628267088) (lf 3277079) (lf 3277079))) (node (node (lf 2214846481) (lf 810734797835304990) (lf 1153024869706203172) (lf 2214846481)) (node (lf 4228259873) (lf 927840484519755828) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243941) (lf 14228062320) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211601) (lf 846753702068322316) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 6493929531958414721038) (lf 286731)) (node (lf 1026913085091496068) (lf 9371729702649489375262) (lf 7969822198936891752496) (lf 1026913085091496068)) (node (lf 1613893) (lf 112162266611764) (lf 1613893) (lf 1613893)) (node (lf 128108407095464) (lf 1144052858179534934) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11476787339) (lf 1026907585385365534) (lf 846758097832902676) (lf 11476787339)) (node (lf 34637904994343) (lf 1135033560538595358) (lf 8560226102284798001212) (lf 34637904994343)) (node (lf 112713566560397) (lf 14227996726) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 124804502126612) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 13691297846) (lf 1153024868766679062) (lf 117110136283283)) (node (lf 101716973740181) (lf 1035941170838618156) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070630109380) (lf 123157785542714) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1720444884563640382) (lf 1022431475763118118) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4093911053) (lf 1144031962022789206) (lf 846777889042399264) (lf 4093911053)) (node (lf 4094124077) (lf 9371783754641110941742) (lf 4094124077) (lf 4094124077)) (node (lf 17181712600) (lf 138552693866574) (lf 17181712600) (lf 17181712600)) (node (lf 3408175) (lf 7674512144379207122956) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597603) (lf 3359083) (lf 855761998686978062) (lf 1597603)) (node (lf 8486285992611741450374) (lf 138549068742686) (lf 8560145030894435418160) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1135024765921837108) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 9371981942711529554020) (lf 1958115) (lf 1958115))) (node (node (lf 113809185431691) (lf 113258757996588) (lf 6936804515414115024916) (lf 113809185431691)) (node (lf 131403519221903) (lf 95665028186156) (lf 140753058463838) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 139653010145334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056371) (lf 124804636852246) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 102262634921991) (lf 882790193923620890) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 1144031961552699436) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 1144016568390189114) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304291885280) (lf 1022420481854636088) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 52229017165839) (lf 125351842578439) (lf 104459913379872) (lf 52229017165839)) (node (lf 4228309039) (lf 1026937274950778926) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 1035941172046774350) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 846753699786391564) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3375481) (lf 7305739393590442262542) (lf 1171591)) (node (lf 11879653543) (lf 138552156602398) (lf 7231970454783723536440) (lf 11879653543)) (node (lf 4899528773) (lf 1144013269855305780) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 139654889193592) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 139646903238700) (lf 7010456384819777716246) (lf 5435957263)) (node (lf 7583703087) (lf 14227521580) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434513) (lf 116561924276282) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523817079) (lf 124804905287706) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393367) (lf 963883578881130574) (lf 8560117997202043240474) (lf 12416393367)) (node (lf 8120639513) (lf 16912351276) (lf 8120639513) (lf 8120639513)) (node (lf 1549287205854838808) (lf 123159665279062) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3260681) (lf 140754334220348) (lf 3260681) (lf 3260681))) (node (node (lf 87421577519247) (lf 16912523376) (lf 17180639264) (lf 87421577519247)) (node (lf 140200551866527) (lf 1135032462100693038) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 15034122360) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 7969786150348663422988) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384581) (lf 113258757996549) (lf 675621310113693716) (lf 1384581)) (node (lf 12550791339) (lf 963857189192777758) (lf 891813887597920312) (lf 12550791339)) (node (lf 15638012101) (lf 126457528238134) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 1044959917515800588) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 1144009971790233646) (lf 6789194535126662774806) (lf 3422724115)) (node (lf 3691405331) (lf 102262634922028) (lf 3691405331) (lf 3691405331)) (node (lf 1008921229322158224) (lf 123159530913850) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13872496543863466164280) (lf 124809065988128) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102265185853578) (lf 14228185200) (lf 828752495148040224) (lf 102265185853578)) (node (lf 105016045559963) (lf 963865983540707374) (lf 105016045559963) (lf 105016045559963)) (node (lf 778267) (lf 138553767592036) (lf 778267) (lf 778267)) (node (lf 3522847) (lf 1044959922616074328) (lf 3522847) (lf 3522847))) (node (node (lf 2617548835) (lf 927828389891768350) (lf 7010555472807673069606) (lf 2617548835)) (node (lf 3825606689) (lf 98963563135028) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243881) (lf 139652204839032) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359063) (lf 855760901323079692) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 675618015739559950) (lf 1138821)) (node (lf 1368103) (lf 1008905283181117470) (lf 7010609521500759752752) (lf 1368103)) (node (lf 117111747289283) (lf 927840487338524724) (lf 117111747289283) (lf 117111747289283)) (node (lf 909411) (lf 138553767755876) (lf 909411) (lf 909411))) (node (node (lf 7453250302387237781643) (lf 86870479208478) (lf 81370168950804) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 138549069283358) (lf 1044938474623057980) (lf 91276186993368266130636814)) (node (lf 130305886822541) (lf 123159664312374) (lf 130305886822541) (lf 130305886822541)) (node (lf 13651122103079349665842) (lf 846758100450377748) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7822230218758660702340) (lf 15033491510) (lf 1153025968278323222) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 1144027563506122796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 1026922977138868282) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358953199) (lf 1022418282294476848) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 172045) (lf 15033368581) (lf 972878680487821344) (lf 172045)) (node (lf 4094074925) (lf 112161863893038) (lf 4094074925) (lf 4094074925)) (node (lf 1859683) (lf 963883577471844430) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 675616912067182604) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3375473) (lf 78071634067470) (lf 172037)) (node (lf 1384489) (lf 1008908581716049950) (lf 1153029268558086192) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 138553498959924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859787) (lf 138553766903908) (lf 1859787) (lf 1859787))) (node (node (lf 113810124955787) (lf 125351036813317) (lf 7010609506107596963860) (lf 113810124955787)) (node (lf 131403384938639) (lf 98959670804524) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 138553766740022) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 1022407285701640218) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 15034056837) (lf 84668703834138) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 15033368620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 123159128408142) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 1022425979412856888) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915351) (lf 1144039658604183652) (lf 936856480001851424) (lf 52228882915351)) (node (lf 8523341871) (lf 1008923975952810030) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 138552290443342) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506491) (lf 76972122439692) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3473785) (lf 7969840194643703595022) (lf 204817)) (node (lf 12416524453) (lf 927828392173748254) (lf 846777891324133432) (lf 12416524453)) (node (lf 5436416069) (lf 116560715268150) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 1022401787203895308) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 837765197128482862) (lf 1153006177068728342) (lf 3288604689)) (node (lf 7583703081) (lf 7516635180) (lf 7583703081) (lf 7583703081)) (node (lf 1513271052884049936) (lf 112162669199418) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8523800679) (lf 124805575901216) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 1035941170838618117) (lf 7674692296060883664922) (lf 14564139161)) (node (lf 12416614552) (lf 139654889193516) (lf 12416614552) (lf 12416614552)) (node (lf 119311441764505) (lf 117661435363414) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244303) (lf 124807723860036) (lf 3244303) (lf 3244303))) (node (node (lf 855771350710796430) (lf 16912416773) (lf 7010555471708161441828) (lf 855771350710796430)) (node (lf 139650796044446) (lf 1135033561612337198) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108608413863) (lf 125358553563236) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 6936804511016068513804) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646737) (lf 86870478651422) (lf 675621314274443284) (lf 1646737)) (node (lf 837765199679471754) (lf 1026943870946803742) (lf 140749837156408) (lf 837765199679471754)) (node (lf 1663051) (lf 139651667968054) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 1130488178395004942) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 116560313229364) (lf 792716004097916950) (lf 10403094675)) (node (lf 12550824099) (lf 14228750380) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 138552693702714) (lf 14430150867) (lf 14430150867)) (node (lf 2072827) (lf 17181728800) (lf 2072827) (lf 2072827))) (node (node (lf 2214813709) (lf 139652204896382) (lf 936839987327189024) (lf 2214813709)) (node (lf 105015911276699) (lf 138550142484526) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054815) (lf 138553901809766) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 140754334580840) (lf 3309861) (lf 3309861))) (node (node (lf 11476983971) (lf 1026907583170314270) (lf 7010591501604692099110) (lf 11476983971)) (node (lf 1441185969645944864) (lf 954865387663999028) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454227529) (lf 123159664590934) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178841) (lf 1153035863212032012) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 6936669404126758780942) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 837756396002263070) (lf 7969840213335401267248) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 1026937275353432116) (lf 125907840344261) (lf 125907840344261)) (node (lf 811051) (lf 15033368688) (lf 811051) (lf 811051))) (node (node (lf 112159649513604) (lf 138549069406238) (lf 7231862348601457147924) (lf 112159649513604)) (node (lf 91277957943850287122137102) (lf 95661135872044) (lf 1153049060707205182) (lf 91277957943850287122137102)) (node (lf 1062962225558880396) (lf 117655797940278) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 1022431474555158548) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 139646903238710) (lf 1153035863883120662) (lf 47832447049751)) (node (lf 103915996881045) (lf 14227996716) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 1035930176393625658) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153061709118619886) (lf 1022421580829409328) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 18144022454295) (lf 16913268741) (lf 855787287454646304) (lf 18144022454295)) (node (lf 138551150198964) (lf 7896134300734210031662) (lf 138551150198964) (lf 138551150198964)) (node (lf 811043) (lf 1035951073422786638) (lf 811043) (lf 811043)) (node (lf 3522869) (lf 6789095450437302304780) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3482023) (lf 747675609777618958) (lf 1220741)) (node (lf 7046766631) (lf 1135009371282423838) (lf 1153030368069730352) (lf 7046766631)) (node (lf 127008023044291) (lf 1035926877858742324) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 138553901056102) (lf 1663147) (lf 1663147))) (node (node (lf 7600770206283894702214) (lf 7516553221) (lf 8560145015501272629268) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 1026919677798285356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656582) (lf 1144040757645852726) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852564533) (lf 1022420479841370138) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 126457528508518) (lf 6936768489915630878746) (lf 5972893719)) (node (lf 1515577) (lf 125352379449388) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 138552291197006) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3449251) (lf 855787289937690684) (lf 3449251) (lf 3449251))) (node (node (lf 34636696838159) (lf 126451891093509) (lf 936857579513495584) (lf 34636696838159)) (node (lf 69823216705583) (lf 1035951071275302958) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 123159665344598) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 7231862344203410636812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598057) (lf 3416479) (lf 855762000834707470) (lf 598057)) (node (lf 15637881001) (lf 123159530684446) (lf 7674701319752812838968) (lf 15637881001)) (node (lf 7047094345) (lf 102262098051126) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 1022418279878557708) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 116559910576174) (lf 855766396733489174) (lf 11879456911)) (node (lf 11879694480) (lf 112162668757036) (lf 11879694480) (lf 11879694480)) (node (lf 123709085573321) (lf 954876383183093818) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 103360737280032) (lf 7986798647) (lf 7986798647))) (node (node (lf 221203) (lf 138552290631758) (lf 855768597904474138) (lf 221203)) (node (lf 1531963) (lf 7896017207143898185774) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638600) (lf 126458871251046) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3277077) (lf 1022435875957178438) (lf 3277077) (lf 3277077))) (node (node (lf 104464276177038) (lf 139646903238776) (lf 7010591500505180471332) (lf 104464276177038)) (node (lf 4228358193) (lf 138550143025198) (lf 4228358193) (lf 4228358193)) (node (lf 8781695141208057757862) (lf 126458065191014) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457359) (lf 8560117989505461846028) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7379454317793767374980) (lf 927828393583034398) (lf 6936669407425293664276) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 138553498779678) (lf 1153025970828460092) (lf 33538393350157)) (node (lf 13893214411) (lf 1035941170838618166) (lf 13893214411) (lf 13893214411)) (node (lf 111225344864161882050265136) (lf 846754801915494414) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 98964972896308) (lf 7674674279463350894614) (lf 12013723795)) (node (lf 31339638579237) (lf 126457528238124) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 8486466146488078221370) (lf 14430134419) (lf 14430134419)) (node (lf 141304224653501) (lf 1022418281489170468) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4093861909) (lf 1035945568885194757) (lf 855780690384781344) (lf 4093861909)) (node (lf 9224227824150619963546) (lf 954865387261345838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 16913105016) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 7969633027961332547596) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 1144001175226777630) (lf 1153024869840420902) (lf 1351717)) (node (lf 4765294659) (lf 837768494790950964) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 9371972927815693402198) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293529) (lf 5534689832924518449166) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 666610816484802574) (lf 286725)) (node (lf 125906229436579) (lf 1008901984646184990) (lf 7231952435987167510576) (lf 125906229436579)) (node (lf 14161600707) (lf 963882482523619380) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 1144031961552912470) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 963857190736281630) (lf 738671705165398036) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 9371972897029367824414) (lf 8560181066288524214332) (lf 90673421238057828838834188)) (node (lf 927853687049044106) (lf 117661971955766) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 1044959917650018318) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 138550545784884) (lf 7305757412386998288406) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 116562057609260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 1026943872825851962) (lf 119311307415701) (lf 119311307415701)) (node (lf 1139548161054703804) (lf 1022418281623388198) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214764557) (lf 117656804851798) (lf 96763331870752) (lf 2214764557)) (node (lf 4094124077) (lf 837765195719196718) (lf 4094124077) (lf 4094124077)) (node (lf 141302345441489) (lf 1035944476353019982) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 6936642381429482881036) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3506535) (lf 792711602964267022) (lf 1597579)) (node (lf 127005338443943) (lf 1035914782559354910) (lf 7674701315354766327856) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 1008923976355463220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056429) (lf 139654889996414) (lf 2056429) (lf 2056429))) (node (node (lf 81605370651179753903570950) (lf 102258474057733) (lf 7674638249566820237332) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 963865983540641836) (lf 140750776680518) (lf 97318524477583)) (node (lf 52232238784527) (lf 15033303094) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 1022425977131155478) (lf 2023603) (lf 2023603))) (node (node (lf 118208171548823) (lf 102263507779642) (lf 828746997589868570) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 117655261069356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 138550948266042) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304359002337) (lf 1044959919931719728) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 34636831121431) (lf 1035953267681312868) (lf 140750105313312) (lf 34636831121431)) (node (lf 4228341807) (lf 1135020367472607278) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 1026933972255146062) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 1153006176397639692) (lf 3506487) (lf 3506487)))) (node (node (node (lf 188423) (lf 3506547) (lf 792711606051405838) (lf 188423)) (node (lf 7046832169) (lf 1026932875830525982) (lf 140749300285488) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 138550545612852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693613) (lf 16912416880) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 8053424135) (lf 693636808134836246) (lf 1140973581)) (node (lf 3288719405) (lf 102258474139692) (lf 3288719405) (lf 3288719405)) (node (lf 1071970524325265550) (lf 139646433427510) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443547829) (lf 1130517866014703642) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972959257) (lf 13691314296) (lf 6936804518712649908250) (lf 5972959257)) (node (lf 8120639543) (lf 138553900974124) (lf 8120639543) (lf 8120639543)) (node (lf 1108003719927611542) (lf 14228750456) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 972880880249536572) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798350) (lf 1144040758250029158) (lf 1044949469739221024) (lf 86441664369572614550798350)) (node (lf 69823216607263) (lf 8486529190285791756334) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 1144031967324389462) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7010555458514021908492) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646727) (lf 3473791) (lf 140747018584078) (lf 1646727)) (node (lf 3959808043) (lf 1144030864188882974) (lf 1153029269094957112) (lf 3959808043)) (node (lf 15638012103) (lf 117661435084854) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 1022431474018287628) (lf 17114718439) (lf 17114718439))) (node (node (lf 936845489248256140) (lf 95666438078510) (lf 1044917583901622294) (lf 936845489248256140)) (node (lf 3959857203) (lf 1026922976333217836) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1135020368277913658) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139654554501334) (lf 124807723647008) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 837756402512576650) (lf 125358553735268) (lf 1044919782925385754) (lf 837756402512576650)) (node (lf 11584834533905444192282) (lf 9371756733043346669614) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008925627771322520) (lf 1035953272311824484) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293463) (lf 124808529166416) (lf 3293463) (lf 3293463))) (node (node (lf 270361) (lf 86865042833438) (lf 140748494979108) (lf 270361)) (node (lf 4094107697) (lf 116560312582196) (lf 4094107697) (lf 4094107697)) (node (lf 66527500755045) (lf 16913170544) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 8560136003903971360780) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 6789077437138304417806) (lf 548875)) (node (lf 8412526037914533249156) (lf 810734797969588254) (lf 828759094768107568) (lf 8412526037914533249156)) (node (lf 1459205866317692932) (lf 1144026467618766900) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 909421) (lf 1035953273654001764) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 1035914784640122910) (lf 855765297221861396) (lf 13624270987)) (node (lf 26941189316623) (lf 86869472575518) (lf 1153035866433257532) (lf 26941189316623)) (node (lf 130306155323589) (lf 14228062262) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 1022407285298987028) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 113258757996598) (lf 7674701301061115166742) (lf 117110136316053)) (node (lf 103915996995749) (lf 113257214492716) (lf 103915996995749) (lf 103915996995749)) (node (lf 972894631594852500) (lf 138553499009082) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1720444884563509310) (lf 1044959919260631078) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 270349) (lf 126458870415365) (lf 855785088431357984) (lf 270349)) (node (lf 4094074925) (lf 116561924177966) (lf 4094074925) (lf 4094074925)) (node (lf 17181712592) (lf 1008923978100293710) (lf 17181712592) (lf 17181712592)) (node (lf 3440943) (lf 666609716973174796) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 891790796242812942) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1144001175226859550) (lf 1153025970023153712) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 9371909858729212428340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056431) (lf 125352379547748) (lf 2056431) (lf 2056431))) (node (node (lf 96217938927759) (lf 14228168748) (lf 7010591491709087449108) (lf 96217938927759)) (node (lf 105015105904807) (lf 95665565057068) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 1035953265466703926) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859795) (lf 1044959918186889238) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 138550948438074) (lf 891797393312579610) (lf 963853893275631750)) (node (lf 31339772698647) (lf 125359358771244) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1144052856300486714) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304291885280) (lf 855785090914435128) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 52231030448159) (lf 125352379449349) (lf 1044939574134423584) (lf 52231030448159)) (node (lf 4228309023) (lf 116559910404142) (lf 4228309023) (lf 4228309023)) (node (lf 107598382910851810972958756) (lf 1135033563759820878) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3391803) (lf 855760899175350284) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3408249) (lf 7674674275065304383502) (lf 1237127)) (node (lf 12416524455) (lf 1144026466142371870) (lf 7305757431078695960632) (lf 12416524455)) (node (lf 5436416071) (lf 1144052855897833524) (lf 5436416071) (lf 5436416071)) (node (lf 138554371768524) (lf 138001326563388) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 2214731789) (lf 139647037456428) (lf 7674539171474529533974) (lf 2214731789)) (node (lf 3288703017) (lf 117653515976748) (lf 3288703017) (lf 3288703017)) (node (lf 1513254010252492816) (lf 963882482926272570) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 137999044821018) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877015) (lf 963883579015348302) (lf 1153022670011826202) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 139646433361964) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1549304248486395928) (lf 1026938376475672662) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3293449) (lf 138001460740158) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031895) (lf 16912539760) (lf 140753058463776) (lf 105014032031895)) (node (lf 140200551768223) (lf 9371972905825460846638) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 16913268948) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293509) (lf 792710506539778060) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646725) (lf 125353386082309) (lf 6789077440436839301140) (lf 1646725)) (node (lf 11745452171) (lf 963857189729648670) (lf 936849883871707192) (lf 11745452171)) (node (lf 14564335817) (lf 13691125814) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 140754333827084) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 1144009971924451374) (lf 6936768487716607623190) (lf 1812127763)) (node (lf 12550840499) (lf 138550947823660) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 1035944475010842682) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13872496543863466033208) (lf 15234482208) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 14228062213) (lf 846766893925957664) (lf 102264984453258)) (node (lf 103916399648939) (lf 123156979695662) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558297153620230170) (lf 1144039663368912996) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3178789) (lf 127558583386206) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 116558836105246) (lf 8560081975002093977638) (lf 11208532131)) (node (lf 11806195463340117327904) (lf 98964100005940) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 66527500755017) (lf 139654889898110) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424599) (lf 7674728317161321299980) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1153003977508569102) (lf 1204357)) (node (lf 30239724216359) (lf 810734801861902366) (lf 7231970450385677025328) (lf 30239724216359)) (node (lf 125907840311491) (lf 1135020367875260468) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 126458870497382) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 86870345056286) (lf 1044916484389994516) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1144001175227400222) (lf 140750105591868) (lf 91277957943850287122169894)) (node (lf 1062963875027697860) (lf 1026938369496236086) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023669) (lf 1022420479438716948) (lf 2023669) (lf 2023669))) (node (node (lf 954862087049461892) (lf 9060614198) (lf 7674737329858134196246) (lf 954862087049461892)) (node (lf 103916265447573) (lf 15034122284) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070629994644) (lf 1026922977675739194) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141304358953151) (lf 846773493613166640) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 499733) (lf 15033475192) (lf 101161378447392) (lf 499733)) (node (lf 139100906021045) (lf 112161863958574) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 963883578008715342) (lf 827491) (lf 827491)) (node (lf 3391797) (lf 7969669056758351577100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 303109) (lf 3408241) (lf 1044913185855111182) (lf 303109)) (node (lf 2751782949) (lf 8486340030305348829214) (lf 7674737344151785357360) (lf 2751782949)) (node (lf 127008023060679) (lf 8486529193584326639668) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 1144039658134372452) (lf 1859755) (lf 1859755))) (node (node (lf 113811198697611) (lf 125353251864620) (lf 8560136008302017871892) (lf 113811198697611)) (node (lf 131404458745999) (lf 837768490630152236) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 1144039658134208566) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 1022413882771505178) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 125358016864356) (lf 1044919782924877850) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 16913268780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1026933978429161550) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 1022435875017654328) (lf 3187075) (lf 3187075))) (node (node (lf 34636696870927) (lf 1144039658738401380) (lf 107758448312352) (lf 34636696870927)) (node (lf 8523341855) (lf 963865985285799982) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 138552290508878) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522875) (lf 1044912086343483404) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3539321) (lf 846754801579950094) (lf 335889)) (node (lf 15637749925) (lf 927828392710619166) (lf 8560136028093227171896) (lf 15637749925)) (node (lf 5973286981) (lf 123157785034806) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 124803965255692) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 112161864065070) (lf 792716001010778134) (lf 5436088337)) (node (lf 7583703057) (lf 8053506092) (lf 7583703057) (lf 7583703057)) (node (lf 114912858317001) (lf 112162669264954) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 124805710135328) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 1035941173053407310) (lf 846761398649716762) (lf 1269787)) (node (lf 101716906541208) (lf 810743594062610478) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509721) (lf 138552828067926) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 1044959921273897028) (lf 3260687) (lf 3260687))) (node (node (lf 87421510402190) (lf 16912523384) (lf 792723700679311396) (lf 87421510402190)) (node (lf 1144019321196232862) (lf 95665565597742) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407143297191) (lf 125358553628772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 7010591487311040937996) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384601) (lf 86870344515614) (lf 693635708623208468) (lf 1384601)) (node (lf 26941055131685) (lf 1035951070201561118) (lf 1153049060304551992) (lf 26941055131685)) (node (lf 647243) (lf 116562057609270) (lf 647243) (lf 647243)) (node (lf 62129454063665) (lf 124804099473422) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 116560312565767) (lf 1153018271696814102) (lf 12013707411)) (node (lf 12550824083) (lf 117661435084844) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1144030866067931194) (lf 14295916739) (lf 14295916739)) (node (lf 2089211) (lf 17181925408) (lf 2089211) (lf 2089211))) (node (node (lf 4093911067) (lf 139652204912766) (lf 972868784883023904) (lf 4093911067)) (node (lf 105015911211163) (lf 1144009971319881774) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604047) (lf 13691191408) (lf 8523604047) (lf 8523604047)) (node (lf 3162407) (lf 5460875833932270125068) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 86868935147550) (lf 7674674288259443916838) (lf 12013854883)) (node (lf 1441185969377509408) (lf 1008908583192444980) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454227497) (lf 138553499238486) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211609) (lf 1044912086343991308) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 7010456380421731205134) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 112160789676062) (lf 846773493277622320) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 116560313057332) (lf 125908377247941) (lf 125908377247941)) (node (lf 614443) (lf 16913268848) (lf 614443) (lf 614443))) (node (node (lf 112159850864772) (lf 95666437472300) (lf 8560027921910960783380) (lf 112159850864772)) (node (lf 91277957943849737030778894) (lf 837765192095219756) (lf 140750642462788) (lf 91277957943849737030778894)) (node (lf 1062963875027648652) (lf 138552827101238) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007219) (lf 1044959918052671508) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 139647037456438) (lf 1044917583902130198) (lf 84022336846697872777953286)) (node (lf 6936804533563976614036) (lf 14228062252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 1035930176930496570) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445881521099734106302) (lf 1022424879364341808) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18144022454287) (lf 16913268743) (lf 936852081955274784) (lf 18144022454287)) (node (lf 16912982202) (lf 1008919577906233390) (lf 16912982202) (lf 16912982202)) (node (lf 1876195) (lf 123159127654478) (lf 1876195) (lf 1876195)) (node (lf 3359031) (lf 6936669403027247153164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1351813) (lf 3539313) (lf 6936768483318561112078) (lf 1351813)) (node (lf 3288670245) (lf 9371783745845017919518) (lf 936845485825196080) (lf 3288670245)) (node (lf 127008023109831) (lf 1035926878395613236) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023323630321834) (lf 1144040757645934694) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 8926396460) (lf 8560226080294565445652) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 98963563118636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936862535504150670) (lf 8053981238) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980549861) (lf 1130506870898262042) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797333) (lf 13691297904) (lf 7010555466210603302938) (lf 2214797333)) (node (lf 3825655861) (lf 138553766740012) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 117661972922454) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3482023) (lf 882808887701962812) (lf 3482023) (lf 3482023))) (node (node (lf 52228882882575) (lf 138553900974085) (lf 108857959956512) (lf 52228882882575)) (node (lf 69823216705567) (lf 123156980170798) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 1026938377012543574) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 738667311011233804) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 1153025967741452302) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 1026937273877037086) (lf 7969849224932702535736) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 102262634922038) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 846753702403866636) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 963865986829303854) (lf 891795194289324054) (lf 14026940559)) (node (lf 97318457376912) (lf 927843783054671916) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085573265) (lf 7896134307331279798330) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986667575) (lf 124807186710560) (lf 7986667575) (lf 7986667575))) (node (node (lf 483355) (lf 1144027563976278094) (lf 8560181047596826542106) (lf 483355)) (node (lf 11584834534455804051498) (lf 1008905284254859310) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8265118743802991411352) (lf 15034056816) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3293461) (lf 124807858077766) (lf 3293461) (lf 3293461))) (node (node (lf 855771350710796430) (lf 139654889250942) (lf 8560118002699601379364) (lf 855771350710796430)) (node (lf 4228358177) (lf 1144009971320422446) (lf 4228358177) (lf 4228358177)) (node (lf 9076843046387410583718) (lf 126458065256550) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490127) (lf 1153022669072302092) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1006739467) (lf 927828393717252126) (lf 7674539170375017906196) (lf 1006739467)) (node (lf 33538124849165) (lf 1144037461258649630) (lf 882808887366418492) (lf 33538124849165)) (node (lf 13758980291) (lf 113257214492726) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510795824) (lf 1022431474152505358) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 98964099989509) (lf 7969822184643240591382) (lf 14161207443)) (node (lf 31339638464533) (lf 13691125804) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 963872582355566650) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609606975724) (lf 846766896543399972) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221205) (lf 1035945571099918422) (lf 882802288551657504) (lf 221205)) (node (lf 9224218816401005428890) (lf 7896044228741662457902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232641437727) (lf 139651667968120) (lf 52232641437727) (lf 52232641437727)) (node (lf 3309863) (lf 5682263784414951669772) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 783713200205316126) (lf 7674701309857208188966) (lf 55528894341157)) (node (lf 13356277955) (lf 1135009372758818868) (lf 13356277955) (lf 13356277955)) (node (lf 108807751456828358694338600) (lf 1035945569556414550) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342681) (lf 5682263785514463297550) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 5682272792713718054926) (lf 548869)) (node (lf 125906229469349) (lf 783713204097630238) (lf 7305739412282139934768) (lf 125906229469349)) (node (lf 14161633475) (lf 123158993993780) (lf 14161633475) (lf 14161633475)) (node (lf 1049465172316979368) (lf 138552827379798) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 123155906600990) (lf 792714901499150356) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 1035914783230836766) (lf 1153030368875036732) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 15034122294) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 1022399588717477908) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 1144013270325116980) (lf 7969840199041750106134) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 963883575726948396) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704738771093) (lf 1035951072080609338) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089087) (lf 846767996055027750) (lf 2089087) (lf 2089087))) (node (node (lf 4093911061) (lf 138552827101189) (lf 1044931877552914464) (lf 4093911061)) (node (lf 499771) (lf 837765196256067630) (lf 499771) (lf 499771)) (node (lf 140752589619408) (lf 116562057887822) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522861) (lf 7010429357724455305228) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3539303) (lf 828740400520101902) (lf 1335443)) (node (lf 127005338427555) (lf 86868935229470) (lf 7969849220534656024624) (lf 127005338427555)) (node (lf 1630279) (lf 963869283820683316) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 1035953266137808996) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723237347941498886) (lf 102263507337260) (lf 8560081965106489327636) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 123156979630124) (lf 1153049061244076102) (lf 105015240155279)) (node (lf 52232104501263) (lf 15033368630) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 1022431474689376278) (lf 2056419) (lf 2056419))) (node (node (lf 118208171532435) (lf 102262634921989) (lf 846761396367786010) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 117655797940268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1144016568390123578) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304291885280) (lf 140749300326448) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 52229017165847) (lf 125351842578437) (lf 936853181466918944) (lf 52229017165847)) (node (lf 4228341791) (lf 963886880167477294) (lf 4228341791) (lf 4228341791)) (node (lf 57731139018789) (lf 1135032464248176718) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 792710503452639244) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3539315) (lf 8560081961807954444302) (lf 319495)) (node (lf 7046897705) (lf 112160790151198) (lf 1153049059767681072) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 1144013269855240244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 139646433427568) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 16912523308) (lf 6493947550754970746902) (lf 2214731791)) (node (lf 62125695688749) (lf 13690650668) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 139654889193526) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 1022435873004388378) (lf 16443416757) (lf 16443416757))) (node (node (lf 5973155865) (lf 16913105029) (lf 7010591495007622332442) (lf 5973155865)) (node (lf 8120639541) (lf 1144040757645852716) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 16913170636) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 103360737558588) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550765582) (lf 8053981189) (lf 140751447654432) (lf 86441664369572614550765582)) (node (lf 105015911243935) (lf 1026916380069101614) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 126458871316582) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 7231916387398939181068) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1153049057485979662) (lf 1187973)) (node (lf 3959775243) (lf 1008923974879068190) (lf 7674737348549831868472) (lf 3959775243)) (node (lf 14027399365) (lf 15034056758) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 1022435872064864268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 138550142418949) (lf 140747554947094) (lf 1204243)) (node (lf 3959873587) (lf 1035930175722176556) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 9371873833230728282170) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66527500640313) (lf 124807857881120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86871821664394) (lf 126458065108997) (lf 140747823890458) (lf 86871821664394)) (node (lf 105016045559987) (lf 112161863417902) (lf 105016045559987) (lf 105016045559987)) (node (lf 778323) (lf 125358016692324) (lf 778323) (lf 778323)) (node (lf 3408159) (lf 1044959922079203408) (lf 3408159) (lf 3408159))) (node (node (lf 270353) (lf 837756396002181150) (lf 6789194543922755797030) (lf 270353)) (node (lf 4094107681) (lf 123157382348852) (lf 4094107681) (lf 4094107681)) (node (lf 66528037642343) (lf 139652204839024) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260753) (lf 1153024868095590412) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 6936651389728249266190) (lf 286739)) (node (lf 1026919682161262724) (lf 954862087652671518) (lf 8560118009296671146032) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 954876382780440628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893003) (lf 125359358869604) (lf 893003) (lf 893003))) (node (node (lf 11476885643) (lf 1035914784774340638) (lf 891794094777696276) (lf 11476885643)) (node (lf 34637904994319) (lf 138549069217822) (lf 972880879913992252) (lf 34637904994319)) (node (lf 114912724033677) (lf 16913170486) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1022413882368851988) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 14227521541) (lf 855766398881218582) (lf 810731505810817156)) (node (lf 103915996995733) (lf 113257751363628) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070630109332) (lf 1144037463137697850) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1720444884026638398) (lf 140752723427366) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 499745) (lf 126458870685798) (lf 882806686598234144) (lf 499745)) (node (lf 499765) (lf 963882482120966190) (lf 499765) (lf 499765)) (node (lf 140752589619408) (lf 8412679181188222074958) (lf 140752589619408) (lf 140752589619408)) (node (lf 3457327) (lf 8559955859918876213260) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3457387) (lf 936826793187606542) (lf 1089541)) (node (lf 1035923583082487942) (lf 954865386187603998) (lf 7674728336952530599984) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 123157382823988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 138553766838372) (lf 1958091) (lf 1958091))) (node (node (lf 113810124972175) (lf 117656804573228) (lf 8560117993903508357140) (lf 113810124972175)) (node (lf 105015105904783) (lf 138550142418988) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 125351842578486) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 124804904779802) (lf 1859763) (lf 1859763))) (node (node (lf 963857191877664902) (lf 113263388975182) (lf 936833390257373210) (lf 963857191877664902)) (node (lf 34638307680279) (lf 126458870415404) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748119) (lf 116562058641486) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249059040) (lf 1022421581366280248) (lf 17249059040) (lf 17249059040))) (node (node (lf 17044242358287) (lf 125353252028516) (lf 140750239547424) (lf 17044242358287)) (node (lf 8523341879) (lf 116559910469678) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 9371981930616901648462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 891789696731185164) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3424633) (lf 828740403070435342) (lf 1368199)) (node (lf 15637749927) (lf 7896134291938117009438) (lf 7674692312553558081592) (lf 15637749927)) (node (lf 5973286983) (lf 112162668757046) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 1022395190134030348) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 810743599364210734) (lf 693636812295585814) (lf 3288473613)) (node (lf 3288702993) (lf 15032827948) (lf 3288702993) (lf 3288702993)) (node (lf 12396716465226540187664) (lf 123158994042938) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 1044959918455324698) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 123159127842894) (lf 7010609509406131847194) (lf 12416393365)) (node (lf 101716906541208) (lf 16912416812) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509781) (lf 1035945575730430038) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 1044959920871243838) (lf 3326217) (lf 3326217))) (node (node (lf 105014032031887) (lf 139646433361925) (lf 6789194542823244169252) (lf 105014032031887)) (node (lf 105015844126878) (lf 1035923579323858990) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777095) (lf 139653010849918) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 8560081960708442816524) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253521) (lf 126452897726469) (lf 6936651393026784149524) (lf 1253521)) (node (lf 12550758563) (lf 1135024764445442078) (lf 972878680890736696) (lf 12550758563)) (node (lf 15638077641) (lf 13691191350) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 1022399588314824718) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570224147) (lf 98964972421172) (lf 7010555464011580047382) (lf 5570224147)) (node (lf 12148170915) (lf 1144016568389681196) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 116560715710522) (lf 1728595) (lf 1728595)) (node (lf 13872496543862660726840) (lf 16845094944) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 837756402512576650) (lf 14228168824) (lf 140748494503968) (lf 837756402512576650)) (node (lf 103916399648923) (lf 1026916379263418414) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376054863) (lf 126457528320102) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 17181925470) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 963857187447603230) (lf 1153018272770555942) (lf 11476967587)) (node (lf 1441185969646010416) (lf 138550545137716) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500754985) (lf 1035951073959657558) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473751) (lf 8560172032700990390284) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 693632410088325134) (lf 1335429)) (node (lf 56628540153895) (lf 810734802398773278) (lf 7305757426680649449520) (lf 56628540153895)) (node (lf 125908377182403) (lf 963886880570130484) (lf 125908377182403) (lf 125908377182403)) (node (lf 909355) (lf 126458870562918) (lf 909355) (lf 909355))) (node (node (lf 79174300680324) (lf 86870479274014) (lf 140747420729364) (lf 79174300680324)) (node (lf 91277957880799342247591950) (lf 1144052854421438494) (lf 1153049060572987452) (lf 91277957880799342247591950)) (node (lf 936861435992506508) (lf 1035945568885194806) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056437) (lf 1022424877485293588) (lf 2056437) (lf 2056437))) (node (node (lf 954862087250813060) (lf 8926462006) (lf 891795195900248086) (lf 954862087250813060)) (node (lf 101716973625493) (lf 125358553464876) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1135032462905999418) (lf 1761367) (lf 1761367)) (node (lf 141304358887615) (lf 1022420481317765168) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 499725) (lf 15033368583) (lf 1044936275599491104) (lf 499725)) (node (lf 12685099188) (lf 138552156733486) (lf 12685099188) (lf 12685099188)) (node (lf 843875) (lf 1135024767666667598) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 693631310576697356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565253) (lf 3441009) (lf 140747018076174) (lf 565253)) (node (lf 3288670247) (lf 837756399626174494) (lf 891809489551409200) (lf 3288670247)) (node (lf 118211393151171) (lf 1026919678603984948) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056395) (lf 1144052859119059044) (lf 2056395) (lf 2056395))) (node (node (lf 113811198828687) (lf 125351036813319) (lf 1153024868632461332) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 112162266054700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 126451354222646) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 1022418280818081818) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 125358016880740) (lf 140747823382554) (lf 2214797335)) (node (lf 93696104730989123407757334) (lf 139653010145324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 113263388786766) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 1044959920468590648) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915343) (lf 126451354222597) (lf 1044942872669356064) (lf 52228882915343)) (node (lf 34638576148527) (lf 1135024765519183918) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 1144027563506466894) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 140746883858444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 3187075) (lf 8560136005003482988558) (lf 598033)) (node (lf 12416589993) (lf 1135020366398865438) (lf 1153024871048380472) (lf 12416589993)) (node (lf 7047028805) (lf 1026922976333217846) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 1022407284762116108) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 927837189810274350) (lf 828744798566613014) (lf 5436219409)) (node (lf 97318457376912) (lf 16911876140) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085573325) (lf 138552156831802) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 124806381305888) (lf 8523800631) (lf 8523800631))) (node (node (lf 3959676955) (lf 113258758275150) (lf 8560136011600552755226) (lf 3959676955)) (node (lf 12416516248) (lf 918833291707449390) (lf 12416516248) (lf 12416516248)) (node (lf 123709622493385) (lf 1144031966787518550) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293455) (lf 140752723673156) (lf 3293455) (lf 3293455))) (node (node (lf 104464276209814) (lf 16912416775) (lf 8560081973902582349860) (lf 104464276209814)) (node (lf 139650795946142) (lf 138550142959662) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394310) (lf 138553767657572) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 7674674273965792755724) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646745) (lf 837756401035460638) (lf 6493947549655459119124) (lf 1646745)) (node (lf 33538393350181) (lf 123155906428958) (lf 7674701321951836094524) (lf 33538393350181)) (node (lf 614467) (lf 123159127375926) (lf 614467) (lf 614467)) (node (lf 13577312605488510992464) (lf 137998239006734) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 1026919680013271092) (lf 6936804516513626652694) (lf 14161191059)) (node (lf 837768498751226002) (lf 15034056748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14295916691) (lf 1008923976758116410) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 1022408385884373028) (lf 2056379) (lf 2056379))) (node (node (lf 270363) (lf 123159664713814) (lf 828759092217905184) (lf 270363)) (node (lf 9224227824150620029098) (lf 918836590242381870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6375989279) (lf 16913105008) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 639588115048153100) (lf 3211559) (lf 3211559))) (node (node (lf 12013887651) (lf 86869472018462) (lf 8560118003799113007142) (lf 12013887651)) (node (lf 1441184869865881632) (lf 8486340042399976734772) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66527500738601) (lf 1144037465016746070) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227993) (lf 140746884366348) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 693632414249074702) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 116558836187166) (lf 8560136023695180660784) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 116560313122868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355938164704931299370) (lf 139653010145392) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1171471) (lf 95666571690028) (lf 6789194534027151147028) (lf 1171471)) (node (lf 105015240155307) (lf 112161863352364) (lf 1153049061109858372) (lf 105015240155307)) (node (lf 1695823) (lf 1144031961552699446) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1022401787874983958) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 116560715882554) (lf 140747555454998) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 16913170476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 1135033562417643578) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118619838) (lf 1022425978875985968) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 34636831121435) (lf 139653010202750) (lf 972880879511109664) (lf 34636831121435)) (node (lf 16912982196) (lf 8486430111093989425198) (lf 16912982196) (lf 16912982196)) (node (lf 1892579) (lf 123159127720014) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 7674539165976971395084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1613957) (lf 3359091) (lf 7010555459613533536270) (lf 1613957)) (node (lf 3825541157) (lf 116561924046878) (lf 8560226095687728234544) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 1135033562014990388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 138553901121638) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174406) (lf 9060614188) (lf 1153035863748902932) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 98964099989548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 16912351286) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980549845) (lf 1130507970409906202) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410069) (lf 13691191301) (lf 792718203121172506) (lf 3825410069)) (node (lf 66524279136309) (lf 1144039658134208556) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068054) (lf 125358554316900) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 1022424880169648188) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431767) (lf 138553901228134) (lf 1044943972181000224) (lf 52231030431767)) (node (lf 34638307647519) (lf 123156980236334) (lf 34638307647519) (lf 34638307647519)) (node (lf 8707908163813707907236) (lf 117661972168790) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473729) (lf 7969741114352389636108) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187975) (lf 3383707) (lf 1153030365788028942) (lf 1187975)) (node (lf 1400875) (lf 116558836662302) (lf 855785090578890808) (lf 1400875)) (node (lf 13490512069) (lf 138550947823670) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 1022420478901846028) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 1026916381478387758) (lf 936831191234117654) (lf 11879456909)) (node (lf 11879645328) (lf 116560715268140) (lf 11879645328) (lf 11879645328)) (node (lf 123709085556937) (lf 1008919578711539770) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 138001326243872) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 117661972340822) (lf 936833391197290522) (lf 3959676955)) (node (lf 11584834534455804051482) (lf 810743597954924590) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1008925627905638552) (lf 15034056824) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162391) (lf 1044959921408114758) (lf 3162391) (lf 3162391))) (node (node (lf 270367) (lf 139654889267326) (lf 1153022670682914852) (lf 270367)) (node (lf 4228325425) (lf 1144052855495180334) (lf 4228325425) (lf 4228325425)) (node (lf 9076870067985174806694) (lf 138553901875302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539279) (lf 7010609501709550452748) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1812062219) (lf 116558836834334) (lf 693635712783958036) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 8486529181489698734110) (lf 1153029269363392572) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 113257751363638) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488242360368) (lf 1022435872199081998) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 98964972961844) (lf 828744801116946454) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 13691191340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530389) (lf 963872582892437562) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445872513900345131196) (lf 1044959919126413348) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4093861901) (lf 117656804786262) (lf 891809487940616224) (lf 4093861901)) (node (lf 9224227823600260169882) (lf 1008908582789791790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418591) (lf 139654889832574) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375405) (lf 666609712812425228) (lf 3375405) (lf 3375405))) (node (node (lf 88253503491431971867082756) (lf 6862972508620426952734) (lf 1153025969352065062) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 9371783757939645825076) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659625) (lf 1135033564296691798) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359067) (lf 666610812324053006) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8861108abe8b270a8c16e4221852e194c2ba873504260a5c2ba8593257e194c480933f0441240642e87431066190c2ca934a844321743a18833052e302c95f86f70442084c2ba85930c7a11f423f84750c86194c480934b98724d2c2de85e126570b4433c49018ca6218439c882d0c86187c1308b6110c61cec41088010dee084c48188ff265630f4113802d05ea4da41bf83c71202285a9b4c15501e604042b684f1183e30a46188c4926cb1afc2a7850ea657178c2e545938ca6164c2ce859f187230f436985e326554d169a78862a57f302c3258c48a3b716842d1802c9203194c1688735076a0e440ef92d691fb1b542bd87088e6b4cfc38444398c961c0a14bd35b04421bdc60992bf187a167c9a28b6104d64d9c3298bed075e1b5c38588630e761e8442e874310661ee41a88227052e084c9b286790cfa17848ed93690e6a0ddc1bd82e10d4a0ce421c85d68e6b2d84135936908b6304c61e859f120623fc48088fd07020fcc06a805d0e8a1cd43a881df142e02a405b905d03b21bdc0b1802d073e120437d863ca6d31bdc17a837706fe0e040b083f303be285a9b3c63f26be18f221cc90311fe10e421e802d1852058c08d8a16a68b4cfc1d9865304264d128edc2470482476a14bcc130ca6084c1d08297142e0f1c5b08bed0dae4d129b2c343066e04dc1fa4297a67e0a5a9b1d2b310654d86321933d0cf21e2442f8832852f4afc61e829726bf11ec605535b85a22afa14bc3a126ae218c39d87ed0f42167c1098297084e10f4614857f17da046c19c86910a554d5e329870aa6971af4624429784422afc32183a10ca6084c9a5870b10ba21943a1873d10661e3c14b8b6105624d5a9acc62708f612042de85bf0d86107a9abc6f70c7a12fc31f8abf098e4d56168867ca57f4afc50b86d30b2e194c10983b50e16218c39d88210b9617842f18c390b3a4d6c624534b8ca6097c1358abf16c20b1c1e29339a6721c2a95fd3570b8a240c9a592bf0dee4d54135837704424d4c55f864305861b4c2e2865305be0e7c039860926b221743a188330cf2178c61c935d8b3a4d6e35e86470b794d66998870aa6af1714481934b045d4d561e3822ea6971b4c32982210426092c9a5935316c24d169a2870aa6a702dc13583c705794d2e125822107421e445b080b7265b09ac15e42978442084c55f8261058e19f414b84c7013e12fa3c8c3c117d908861108c488e831d043c84221920608849968c4b0cda1994118532da6964cfc998822112064cb411885750cde304a9a5d33f2662199c99693418aea304a998c3af17d94cb69988249049e4cb461c85950c9e084c388886310ca1cec39e88210f1e4d045b08225187a310c9a585caa6834d0462142218442310a9a8c3e506650886998822116c22fb41d58223187a1b6c124824f265a30e42ca864f04264d2c9a085cb0f1b1e349a7c85110414d06327821326814d361328294a67b09841638294a663193c109933103da4cf45b082270cde19b461e8c131886312c2cb86d30aea31249a5932ba656172a9a5c5e10bc64cb461c533d92060a2499e8c4b0cca08ba1a9c3530c3d4d1e21585cca67b0a24481933d0aea4d1a9a4c5970c9e18bc385885d10c621943a1873b0e7a20cc410878f0b9a0a5414d84270c22027c25e84c70cf94d1e6098667045d4cf699f933ca68b219439e878f26834d0414a8261157d4d0e06f82dca6830b1c55f533f8dae2fb299ec64f04262afc1308c4317da0b2c1e0933b8e224ce69928294a66f0b9c1ae533584ca0b9c1b2532d8c5618849965333898e19da998c90326454cbe35f86fca65b1af42de532b90421cec4318708a65309941658294a64f20ec3c753258f1e20ec4325323845219a4116474b90621d2a990c3fd08810c9e01e824903da083218ec31d0d3a0c9a98fc0f701ea1aca98ec2ed06ed4c6e35286b10a754c6698c9177048e461a98cc243048a465a98bc03b029e01ea2eac59f0baa18f298ac1ed04154c4e028840308f610fa988c59d0b421082987d30b236e114c8e251b1a362113422591b2a36346ec22991b0a61b3b9c2268ee8a617116c22b91b2a613117c2308494a60f054c2389300a60b199c981c47b0c794c06027824d00f54bfe079810ea5fb0f3c33683d2a5f703cc0a7810ea5f301cc038805f045a00ac22152f7a39a19d48e352f58b3e1bd436f86b2a5e703cc18b810e82cb0dac0b252f188de182204bc039012d1dbe42c876ea5db013c97652ef8492013c0f6822ca5db08b400b807a8fa3215c3e847ad89be01ea3b3c7ad10b61d9a975c6f30c8e1af437f52e98dae0f0c38852e788de01ea972c66f09894b8e42f87aaa5c30b9c36b836525bf4b3c38544e98e722182271c4e300e613a296ec43700594b1e2ca86bb0c8a4b1a96dc2ed06494b660eb82a703a916ee2ce85ba8e0b0de41bd869d0c521c1296bc86907e64b563a087c08387046c0e152d3882a00b2968c59d083a170a967c861259b216c3d652cb85ca0d72964c6f30e094b1e0fe85aea58b11ac30447e18ea2215c3f052c38cc2098438592c18c3e21841a9c85b10590d461a9807506a14afe179822ca57b1ae41a386eca577057c1b052b9858a19841d992b787de1c2c95ac7b92567217c42e52b18d7e1c12957c403088d4ab6037807505bd180e13282631559180630080790c05) (ReplayFast.packedGroup 6 0x480419690eca80b469492b83eb2441500e06e84af280512b625684030881500e04680baa803012c02782baa7ff19140fe8280a7fb014429e53fba4e60fac8e553f9a16205c48a653ad804a120c9d653f788f613027c6c189031a3e329facfad032642329f9c01b003a059a9f8c1df14f54fbe95988128f57165c32e86db0432172a3a1c7430f554fb63cc878590761e129f5c3af11454fa60bc8eaea7cf4ad41f851f3843247ca9f2c26526fd4b2e13292ca8fb720ec3ed53e38ae21c229f0d3df1f5605e489353df82e206147ce53dd8a5a1aca9e9c1fd27a54f6e17b86b2a7b34e1c9e853d785fe206640c883b0f314f56131838526fd4f4e35d85950c8a0b14130838d0b560a0440b88510f054f1e16293c6a7a30b8c19e83328f831f0434987c3108d4f3e99387b08f13217c3c453cd846a3c329e5d1df0b4e49929e4d2e30f714f1e1308294a78b20ec40c53c38cb217223a4c8490e9201729d0d3a100b94f0621384bea77f052c03d53bd8a66076a9ddc7f30ebf215c3af53b990462012420c85b10821a4a9dbc0e9023d4ed69d98da30ade37da9d9c5710aea36329d8c14d02514ebe71285711be94eb622184c4a7570cd443187a190a21e82560c38f07222b029d4c6bb1087214442186928f2b216c3ca47f790921fda3a8c8570ea14e662b89398a74f208c3d853a58a9a1d2e02e874b0ff14e869d08748a7471fdc9d0c8490fc94e7e02582c08ee321243b849b5936626d403d539d81ba01ea9cdd2b507dd05ae0a9807a82d305ac0108168a73315d46cb53978272051c294539586c214569c7856c8a1b143434d8514a72710141fe850aa7230bd41798790a64b1bd43369324a71f1ed43e188088e3b1bd436f86650e394e361dc9340a6f31b749bc532f8de64cba3f6c8510fd91f7640887dca3cb4a742d391e49057194c2b886d510554e2e071807aa7131f0c3da53878f46208e41d8822a66f0ee499b5385858a0a629c1c70b27031a341ae537f87464cda9bec07905bd4d563219354a68f165c9a3537b81b602ea9bcc11b06714dde21585c8a6eb178c33c5373a55a4dc612b8358a6df0b141f9536d88f612529b4c46b00f54d7e3a5805c97db095430447a9901e1ea25b0c4f10a5121762a793688e6b1cd4624482f8dee0f2439047438e861dfa39ec6530e111cd611086f726be1bf4382c6bf183d187e417861e8a871b8438d42219892150c39e8c4b1886194c39a885d0e861ee41108381157e0b445f683af02ee0fca110c2211886150c0ac8a1702aa1c141e38b6105962afc16c936b87224872998c26b0c79157e37b826b079219b439186a506fd150e618855f0a86312a2afc55f188530a605b84c08e73107424a455f8abe0e049988c310442194c55f8735031a190c168885d10c2307c3a187390efe20cc40082830cfa1874614455f8dee157c6244c298ada131c27885890a9e30a2998cc310a864cc29b4c4f30a7d4d6e34e86b10a1d4d6637b826b079219b41bb86a50e454cc66258c4918864d6c329873510ba1d0c3dc933126b24d7e3258c0aa6630e0499883f2a6b31bdc9588c1e8fff217c3ff473584421cd29a4c65f0e1d157e605855f183d1c1637b8704a6831b5c386533981f2059a8ffc0f90261240e35f850e8abf192c958455b8ab601dc2af478f89ea13dc01642db8dee0f2c391422185b6312c2b88c290aea304c1108abf04d62d8416283b30cc218d4318825f17da1b5c3c7933885b70884135826f0c621bdc16d83cb142e15cc6148c310dc24d0216dcb61157e240c39186df17da30f41188219058a0eac8f582d985b601c416c4221a69247fc614822118961bdc2b98c31142e0f2c39187210d4a1c941cf8376a69347fc6148221189619ac2b78c12a3ff47fc50b822118961b8437b8577182630c433593418a861c6a99fc09f098147fe1108c4b0dc21bdc1e5871f0e7b30c42a1c725189108862ba8c130442199c3378c3d18862d8436982cb17da08641e0934884434cfc2a1873d0dee08841bf890311fe058c0b091db257e18f22a1c57526be304a29ec5430d4614f239dc6610dae0f043854221920623fc17982f504424d9c9a04221a6824cfc110857118520bd4179890311fe058c0168437263630c42a78c1e844315c46148bed0dae0bd4179873d120623fc2bc8a1718621cec01684372636076405b8b61078208849ac84ba84432fb41e086af096a16143c78c43044247fa39dc73d0af2285c2b88c2917da1abc48180b3075e4da439d8b60a6d30bcc3379353098a0b04125843d04594d9e241848100594cfe2bc8a1690431b4c32c870a8e771b5c33086f70e16217443187430e7620cc410933f26b3199c6218c3d059608649a4533f8f1e4cfc2618427087a30f42e6c5970b994cfe2638c4326ce0b2c33e478f8426086499f8c3c8e7b15e450b83a1078e2d845f686610dae15d4609870b10ca1cf43c7857118522afc13082c5052a084c10c8c3d2697167c333933f887a1b8c2ef532587921c72960c24f049216f2416c63300f2093c12493588457167c2d1822a90574b0438448078e8620ac30f478b8c3e0a54416885b0f151cfe39f88069203216c4004221844207b447f824904111e4623f847d005913a62748800880f00a40b342978122101c080802c8443084c14b822104d62afc5b086530aea1e4438793252679)) (q (ReplayFast.packedGroup 6 0x537630e8364a9b70f1438654d98cc21c3aa6bc6c10dfd53560fe82fea9a719b41e48722a9a30bb4a05931ca99f11d433184aaa99b0d1437654cb86de1acaa64d1af06d644daa63d40b06f951d626b847b0cce51d2a62c6c50b75530e040802ca98319845e754bf8cbe4ba2a53c2e7294d52f636e86d11c0152ee0a48128a973086414a54b78db608643d59387a70e0ccaa5ac5970db6210aa59c2ed06f1216e331885aa96309c41bd54af8bc21762a56c8170dd952ae03c80750ac952a619686eca94f0b8c5fc54a582362d82a51c4f11b7d5286173835ea93f053409754278f361a4aa11c24d045d4cf62f085bc944f289ca118cbf267a32943929426a67b289ca4f8cc1076a322c65f81df197a1b2c386886110d24b3496a8c6d0c964ac41c0941d07e2316c1a3933ca93f32fca11872519495276287850d29371b0c2105499858a0fbaa4bc4f30a1d5256209850aa92701bc276549185da0c82a47c36b02d152363708722a8e71604a39548b80de1592a44c3952591521e1c2826306c15216337863ca907205c3d7548186d60f4aa3fc2ed0d6551f613583d6a8f7022c060547984de09c43c75477810a025aa11d423197e4f7c6365475887a12eaa39c3b5269151c636f86650e3551be01182f6a8db19a42eb546b83e20822a34c64d0c79519e1fe843ea8cb199436f846308e2175aa31c6650dbe177c2eb9461849e182aa11d423197d517e279850aa8bb093c114545b881a1edc02e54598d6e16a2a2bc7eb1095106e324841b0b75515619d831ea86f191ca1b5453811202e2a28c4d70b0d513e07c814b0251513635b85e50dd5512e12d8608a8930af415f82690459511e0a7810ea88b09ac1bb47b5877a1ed4a0e544381120302a20d31f021d4fee9fd9244a87f135c2c6543d883a142aa1dc75f0e6d50e636185baa86f1af42dd5435883a13cc2a786c30a1550ce26b847b0e73192439c537b81124deaa18c089017550be26b847b097550b63368542a85719b439054298c921b0c20e85baa84f15e466054258c8e4cbaa11c6bf1915508606e80bea83f192c37f54178cd6150a9efc64b0df94f0e21385c8a76f192c24c53ad8d7a191c37e5377a06e069480a536184a2084299ec39517d54cd607c8128a5e7096430452e18cd61c6a42fc0db017d216e130861e897b18bc25e485987fa110a42bc04b282d214600d93ac909f0b1c9b048498db24dda423c3b925c121160c393de907f01149db483b8b2e4f0a41cc657267920c61db9334903b053c97941658106059240ac0df05bd16a62ca85a88b93165c2e44201806a08020ffc03503fd103601b840c881f00dc2074121808a048208fc045023d0476022811c820f00cc08340a38086028a053c043014d029602180a48153010c054421d808e087210fc047043d086e023821a882300dc208442f809210ba218c049086110b6024842c8867012421945cb8b2e172a3c0c85b0f01204642d88148e9b217c3a647eb90be20723f3c85f0fd51e7642f879c8f9720c43e5477b90621dea3aac8310ea91f5e41887e68fab20c43eb47c990921f223bcc8490ef11d8642487608f8721243ea47a78f861e9a3cdc7c30f351e1e3e187868ed71f0c3b547f190221fc23b4c8110ed1187e41d861e905320ec41c481790a2213a3cbc8510f2d1f3e42888168f6f1edc3e747fd8f6e1ff23f4c7b70fd11f663db87d8901f203c414477d901e1df23b9c80f0ee51f1e42c87c68e67215c399480b90ae202a3bac8570ee91a4e42386928e9f2114349474d907e1a4a02ec74f00b91d1e3a6805c8e8b1d1c02e47378e8a0172008c73700211ed63da87c310d21c42a0ec579077a057c1af869106c2187434686170e222006430885b100215b22d5c5950b5516b62ca85ac8b5f16542d744ad80a212b29d8c04d27614dee025937a905f19b441745438dea150a991c04f2645506e06f8096a5631bcc95852c18b3a4b02416c06b10594c860289320a6a719bc9a951ff809a47fa21cc6f3087123f632f88fca63b1bdc98e531584924c5297dc03b25f54bfe01d92fea833020c04b4229809e08a2116c04f045908c6027823088870144221444780a2111a220c051088110fe028843e888b014422252af80a24aba38fc6f50e3d1c8637a87208e371bd438d47238dea1c8a117c04f045d082e01e820a86ff1bdc1bf47018de61c0204dc039013507e62d181f888131684204411580760452088c03b0221043e01d810e817b012c05e40c1809603022efc59f0bbd04ae026812a825b01340964131809a04c2097c04d025d02fe02580be8173012c05c40bb809602ea04cc0390131027601c809c822700ec0894129809a04a208bc03b022d16f62ce85bc8b8316742e045dd8b3e17722edc59f0bb517662cf85d88baf167c2eb4209807a0822108c03d0421083601e820c841f00f41074421807e108220fc03f083d109601f8424884700fc21143778dee0dda1bcc6f706f10dee37b837a86fb1bdc1be45bf8b3a16fa2e1c59d0b851c0e37987028dff1bcc37f46fd8de61bf2a01c04b280508ae027822aa62300fc98847338e660042a0bc0b901165056046863ca827419c0ce9168a823046c890540fa81e0b2c1688aaea81f2f5c1628b4aa81b3e4c83581792189502e31a827104de1acca04c4f909f600b2a03c6350c66024c8ed51e9a3d2) (ReplayFast.packedGroup 6 0x5a1e3b1811ead0b3a2c0be8eaead0701dcb414ecb82ee3b2aae2c6412b895a0e03c83589bab37542f18ddca777047c9dd854aad0303cc08a567f8bc6310ab3ec0c526bd59ee3fc854cace359c401d9658ac6f0524b1b4be7868a2f9ab26c59d0b465932b3bd6792cee3832b3cc5e50bce383ab3bc5f11c2959d60108098ace7169c77256719de2062474e566f80920114752566d8d421ab429f566b815e1302b34c59f0b4608b2b33c59d0b3e1802b32c59d0b46095410656638b3a1684211962926214f6636d83ab0f5608649ec566188ce1082b2fc32d1d41591e01d9646aab311b4aac441180ba1edc208565d88ce038424784ecacb72184966835eacb33bc40bb81892c923b3c74e806125fd39460c4818d1ca1592e1d4964aacaf3cdc1f58f24acab3bec2d38f30aca7594c72a81770312394cb108e50aca706340c081931d5e5884745564982ee5922b28c22d0571593e3ba8736ac9b094c1064f699db23b4c17e8e8a9d573d747b485211d55592e1d78c54869f096c1a756499d9e06240c68e9d1cd6591e079808323b559161d18ca6ac87038c27556418d7a4b22b1fc3a327aa4f269e483f2ac7b194c365870aac771d2c2a5563983ea0bdaab2c14d2ac958de078810eac6b13dc096563387fa108a3e5c7cb0ff158c629b85390d6558be126822cac5b03c40a4812cac5707b410456298d7e4f7a2eec24b04b21772b13c2f304de0ddab12c5df28ba175ab11c5c304aa16eab10c15125fd573e35b95cea3c33f8c8f082792439587e278856ca95b0ebc9a08345295a218ab0ec6d70e155726ae4884aac370e54ac156198b3e1b8ca7454d7872a535aa74c4f329d1585e2b6873f10ce23f2b0ac1fd284d21262cb8848ac2719ac16d561190524caab07c5c90dd2109c2a3853aac1b46048d383df2321582e0a5812ea7834f042955609887a1b8c29d53e38daa4f8ab03c5f10dd14c162cf9304ac0b057c86952d18d864b42b01c3af0e1558062f18651265557fe37494570b9157f6385861706b957ee37595f9902e20daafbc2d1050157d637185d6a657190c99555f38aaa163aaf8c8070efd57bea8f870aa84f552c1719426abdb095410855eb85c61d32aa8c65307525542af4c34507464f54af3d3c907dd5796392932eab8b194c36585f12b8a1c2aaf1c4d726d957861e181c2a8ab219443193c5102e16ac37581fb28a9577e352831eab97572c43255dd883a19242e1831b0a25576e18d850cabb3077c1da92d70e15575e17692db063e053c0884811902220d2aa3d54710c557562f885ab2ba7573437555d189e6158aae7c5f10b515736408884cab9720a433c55c9a5661c22ae3c41d0a25534637b94d0ab8b4d8c33b55c3904e1e9c19c534589c613b406e84c48247009c01081232689544e221843f2626544aae0c12d2b7f03f407d86b2ab7b020406c8096ab7710b4adcc7d90eb156de11395b38cd20ae224ed5b30e6d125e24e8627092d56d6179826f06f94c0e211841f0c924c0aad9c75f0eea047410d8199051202e2ad8c5b1091a1082ad7c6290c761262ad6c027004605b2261c3fb081912f625e84c2ab571994391557387660e941d58c608edb55cc3b655a3ab461822ad4c0e309d9569e07084eaab4b01e4ad1c0750ac55686ac084eca9ff01d4a7f400f823a003c10d559f84ae4ab41ab559d88ca11129fbc66b27ed566e34a86a30a1d566633683cd0e41565e310862f0931565697187b907e1564e33a92aaab2311c4304558f82a60d5aac6c07900e213aaac5c0f9276156262288748ab0f0fdc33c958590521efaac1c6c12591560624484910c7955fe24884e6aafb096ca72450389fa140c359557b896602f2abcc0710c1155de07f80832aeb0dbc0b655738eea0872ab8c0ff0d6555be188810e8b6b16d4106556d849208a2ab5c5b70c1555a62598444aacf141408855658a6604b2ab1c0710c0d558607981108c0b1074302555f81060262aaec08f02cd556e21e8608aab313acaabc06f0ac5555604080d901754e0e95992e32705554e3dd87b9259a4acc9c155518d12187c3d8886527051a26344868f2a9f1c2c967835ca5bb50249a2853b024e4b72aa6c2530415552e171833d05fd55260d181372a7603b43a98761023d4da601f9368aa8f205c37555458d761adc60f55438da21b3c64e554181da0472a9fc0c9018e4602a9ec14f062a0d62a9dc07f014954e606a80cb2049426e0198037006a426aa9bc4591ecd54d60a78324aa670a9c1eb47478ee61d1aa98c07700f20d5aa92c0712a4954be038806f06b154b65a783851a5154ae6f595298d72308a9a2d4090a7d20ee3698821268a20eaa93c103005954960378356aa4701dc1ab485988be2162a90c6d310425134a8fc81710c554760f581feaa370a9c06d82d6aa33009404b5517871e0fc2a3ec37d28fa0de2a8ac151022d544e333863caa23020c0b3550f8112059aa86c0d90139542e0d7902aaa131e5c18055078d820e5417686ff2a0b18a41be55038f021eeaa7bc3ad29ed5406120935ea9ff01bc16e54fd84d60dfaa7dc661177953e6365870ca9ef046c36e94eea9eb0d448c654f3a8160ddaa78c0f9025553be19e94ed85c60cd2a75c63106fd53a636386b2a677198499d54e78cce1b8c21e85d6a9cb11c430554e383fa1aec2d554e187864d02a6fc2e31085))) (q (q (ReplayFast.packedGroup 6 0x5d963689764af1b00f4035803b00d20d5c18e5535aa6a0c7a3d6c4e10f595e2eae586cb07ca5e22adad77d2b695e262f895472c79572e32986412c7a17c4ae557878ca60e3416892b6a7ff0e34162826127fd5e1619e83ab24915e0e2bc815f0e1e1c3430b86150d164e52bc0c465087d4dd61659374aeff1aec2f89772aefb008c0138166aef7198416592d70e1d57c616382612be20a0aafdd5fb0cf15de6a8f963caeef15e452f57758bc61eaa6e8c5f11ba15dce19f86d10dd55d661c39758ad9f165cb6755a181c25682a63c6f7298d53ce37b94f2ae670964b9947cb88aa1f2aaabc1a92aad07fe11f81fead9b112cb66434d82720d32089c14f0225001e0248006a95b1b2ca56555b88ca556aa05c6f728154b7e36b92dea7070e149c1570f8afe5c3aaf0c57f2bc1048e0348122abbb03c4a5d55a38d8a5772ac8c25b2b211a2623895a28c27184c34447b58af21ed2427c657109d5da61739768aecf1994bb3561d8ca65872b9cc45d2e715af606596bcad7f032cb5f557f81c255faa26c6cd28995d3e0a6974eae7b0954b9e55b188de56c2b91c4652e455c561ca97148b6b09542da430984a60c22ab3c1512acd55ae12a956aad8311acb6056f7849e5bdabb8c6e129a5547611a951cab9f1904ae748498cb62122bb7c251041554fe065953eaa73035ca9c54bf8b0252fa41fc135107d207601d881caedb095c40a574581b25d12b51c0db2d4558ce22f9632ad170364b4555ab8dbe56aabb5c64b2561519e22f9466895b1184256532188be4c8298ac03d26294cde33780b705814b7e1dc92df266d5da613183b906b95d9e36f9624aec30e0c1659760ae3f068c0d3904e85e30bc4b8f5765868a1baabb1cdc90c862c52bb0c3a52bce4b2abafc1df07e15d760ef918aaeb70d1464357598752057496f8360aeaf1834308954eaeab11c42b2416b84ae05aaba9c25105bd5d461288208ae9f14d40964319829e045c18c96d6ae0b107cb828422ae9b038404e574b8d861702ba4c46d0ac15d1e32592c88a03140428486b2ae8b0204aaa866f01715d0e013812cae83011409d8748a98b0824a62820a814f003405342b384da0acca0a573f8c4e1302b9ec5b704195ceeb7c8110ae73051c373854cae6f037ca0c47e18fc21332b9ac6310c761312b99d5a925a2182ab98d4630c015cbe1f590f6ae5b07dc139572b82a21592b94c0dd01794b9e12c92e6ae4f0244047863cae4b024424257238b9e12c422056ff81c25bfab90d2c104595c7e177802cae3b038c273556d83da55b2272c0dd09c91f2e3e5840ca8ff1bdca3f55e9870a57a2b8dc2ef05e24d9a155c2ab01b6215ab8cc5a10b3e1ab4350853b2e2f11842204d999b3229c42b78a589b3315cc2bb8d98aaaf031c3a983b301510afe0399556856f0afc31882b68533195c14c56418c8e5902b8ad31d0d825c4e31492c8ae23218496694a0ae1f57843b5970d90d24ba2b85c57f29c15c262d0859d08455386a7095e10ed2219a423c265108d5bc604b8496a3a307f48e856cb822258640874765897a2164b7893130cce13021a6c34d0eca0472ab8c43f2d96110a080c1012ae15c1e30092d18c924b42b82c6490b795bae25096eaae0707ac10d570188c601eab5ec07f2d795beeb7d80f3227744ec2b5921cadff123c04c434f82a60d3ab7dd6fb21415bf6290854aadf706248bc56f98042025a3e5c7cb0a951f4e21887d3081d5bde2e9822cadeb11ac21156f382a611c42b056f187fa117c20f56ef88d21572b76c6e12d5d5bae226842c8f53096c03d47658f521d92b74c62709895b9e03e80c501495b96231843eadc703e409656e181e204b2b6fd179031a3f0ab6ec66b0e4156260249588adb7005400e807aadb3004c00d807aadaf4c7c08856d5889a128426656d380de01cc2b184f30ac95b461ff8420ad9f210440f85ccad9b01241fd945a86130c24106411382260c2c18c86b2ad97199c2ec56c9862a511ab63c10102d95b1618a92faad870214043863cad8316dc21056bf894a06ac052562b849258aab5ec4a301495aee0e79452aacf03ccab356b98d7e1c02b5bc4f30a895ad625784b50c795ace236858509d95ac622583fb085a10343e9c7c70fa55abe3358722ad3712f423d84bb2b2e19bcb4d52cb87060e9496556ad879a08a29c1c3a904c64e0a95bc6d7075e0cf495b42ab85420aac31e428781c21224043809884ff09fc3088286aad711acab541ff83d61df43b981ff058a086aa80c0350276011422e9500ad57009405e56a9846a07ac10056a784b6094c2de56a580de01cc2b040078faa4d7c003842cad47022c15080bca5cf038c9734845908a3df40ba8f84ad435a841f383e11fbd5a867e983dd1fa95a66b4c818b02ea394ab4fc5211d59552604491daa79b031caa44e7d818e39f27aac6751dd137462f38dd09873178c6b84c358b3a167c61a8c390bce30da7a8cf511eaa114c7b34ef79dee4f3477f569d81b25a6e04080b8ad333aec0b98e5ead2f5a5c79583e91e255a5e1f383eb1e2d59fe0a480f1022130f6b3f8c3cad2b3b6476e83e51dad548e2cf859d04b6548c303553586a254d41ab4ef7848208ec77b4f5188b6115c7a85693aa3e2082b48c3172c995a3e0a7968d84ae0d5ab45c08101795a26afc86789e1b5a2479282371e195a26122823b1e05) (ReplayFast.packedGroup 6 0x1a7417092c907020d72349c7af2bf9184e309869310864e24afec8632bf9184e30d8612b1a30e4495c58cb87662dfa6d1d8cb0af215dc6d158cf83b6075c04480bcb19b41640d591a4b19729f42ba8a50b19311a42b258c7ad1607525e1c3a517854cc637a866d2661631636086fcb1870dc431e58c18dc20b6ac5fc3a706c162f616882cb154d62ee0ab9126b1730f34b57589d872a6272c5bc3a730b5520ea419864abab5c9caea58b583223e5ac59c34518a9520ea4194ccb1632ce42f28b40b15f62bca66589f868e627a40dd75508e2206ac57c84b2bd71b44af558ad8cca175ac55c2cb2fe162a637098988dd319442f386cd0dd1629e35e98a58c8e170ac51c2cb31455d861a39760b147195c33e58a1807e00f42e1589f871a1a32c4ec3c92f3d626e370853a97cf0d1c5f358998cda0f3439154cd8da25332c4bc6e7234531861a28c60b12b165c32d84750c3d52661d59498b1270144a04963102056246b61809a89bf126426f849ab11f135c2c4468f8d1e0d8ac46c15730c91f8e3e387e286f70dfc1bd82ed073d622e0ef81c2aff7135cbfd588984d60f1c1bd588785da5ec2c42c6630c3d620e3368722b103098c16894872f1e5f12c3fc04f00a2177a10dc21b0ef71dec3b158118ca26042c3ec9f5058a281ac3dc3ab107161e6362947e9073086441c587782aa097c1bf45cb8ca2179c36685caac9f0cd419b82e9008e593c10e58758fca1f2420758738bce1b3437545bf8c9216fac38c3a12b5561b60ae838730d959d60379674b0df4c7c08a53db805200ac9ed586db0ca331ac35c15d30d30e941328360aa37546c0ea45a98c8a16a2c33d3d529065d92c32c3a32941105601584152f711ba6374932ab0c718741b05861810605b23c3c5f10f0d617e1f283eb23455756080816ca7af01dc40dc0750c151e1e32185ab10361f3c3c388370502185c33c468d8c8607f42f895d50b561a349eb585dab9e204433b585b84c60e14a4382d10f624b8c3c287b92f8a06341f95859831a0fda30cc6191085615e0bb83f0b0ab0f34ad5584f8cae4c9c4148839309e4caac29c6510bce57e23c6c2950f1a172ab44c6410be25a24bbf5851a64e20a414a8679309f084ca5755e784ca0b2caf3835c80231dcc008584d87460e945b9584b8cca1b7c2ec58498cd6603ac23c1ab243956560ab9594a6ff579c9bf580f88f6603ac22c2d12c7d610e23a9394b0830b44af45595870e0e9c0ef83452b2960fe0ef9595ab2a5282c1ed7932b9a573ac1dd5ab0c0160e610985d8b0630094c18583788d2162226fc4df084560d626b983388f61262c18c02902dd60be51d838513f11a3e347861eb05b1654b0a54df8da2537ac15c3b13053077c1f95827ab7a0762c12d185224606cc86a582384ae0b5ac10cfff037a41aac0fd02921b206f48d0581d87d2403a1ffc3ff0909606e54782cb141141561f3900fa0aa44240d5900ea0ab069c0d19054ae3f40348ca90d7037a409a806d71f21fe06ac8065819a24a46540d990d6b02f41ac84981bd1ffd60567d98f77037a3e4a9ecc5e727b1604e23a856ca8af0864a2b5809b01245dac08c5e70cf15f0ebe18c49067a330abe1c3452f85603e26b84c0b01b0e444fc580b879209ac1bd5809a272068490652d38d8a4b4ac03c38d068e4802c02c2d920ed600e35287229c5f391471785e51c7560062f88e3e892706347e2448b8916124c31e54fda45215ac89e5149879253f27ebd1491fae05cc8c855d58c825752bffd24924060fa48c657fd8c8217c4ae788110cf15fee23d8c28aff3037c04e57f78c4218bc24a57f5a15606248c555e38c96578abf9c46b0c155c4eb89837caf9b0e441c78ac2a0ef41dc0c497ccafe3195c33c52d38c9216ec96985bc880f009420357ef878e5e7abf6c05d0fd21332be6d07702fa448a9fad3f5031206347c35077a0ee05dc84347bb8bc207ec2de47958f2a1eea5eccbd92f9a2d32bf5d7d518960cf466257e997be0eac66351d1871a4742bf3c0790ac15f9632182610bce201abf1c0e128315f8698a82b905825f7e12896ceac0319042f196011022538abeec7eb10655f6e15c82b70cde50c291cc14d0255411e82384a724715f5e12c82de97b30b441628bd8a4df5f5c1ef83e1230549a693790fd0a4a49a2715c5e71c555f66048808309315f5e90583e323255f561a3834517e15f4e026804b03b55f4607182deaf9f36dc2b78e08af9b0b2c558531ba6364ec42a257cb809e4e7abe4d6230c1216eabe3d7c707560eb450454578d9a19442f385cb28ae1baabe3ca2b07622dcabe2c643050557e699595f92ec95f0e1a38beea5834b04be0c5bd258a170abdfc5e72bf51ba6afc86e8af7b0d5c19157bb85825b3e06d82de8e9f1b742cb842b2d9e1d3c19887f10a554b4e10292d2af73170cb118208af6f208c2e657b58d961b546e04c298cde30a2bd9c3af2c395ec613583c706fd5ebe1da85790e195eb61da85790e1d5eae041809a900f4cac4038832af530bb4bd480f325b6553419057a985da575c105807504a6044419057a784ca0b9c10c97a586660a54bd1d3270f45577e34a95deaf43178433c579f84d64c72bcec2cb2b955e6e05784bcaf33510c060808b06f95e5e078812aaf2b1b5c95992e30e16185c9bf57938be25d92bc8c645058a0a0cbc7c17307e5)) (q (ReplayFast.packedGroup 6 0xa14ae646778a3e14842b686150b910a161c386190d6e5e0c342834505f20e8c00282e70da264f40ae87b10f5e1ecc971878510521e8440b873f0f72656419a833307e20fbc09b81e7046e520c33b82633082273c71888c90bc21bbc2a4851f0e8a15b43b7860f031a5aa414248c9a85235e233bc8c9169a2cfcca186ef0a92147c02e856d0fd2183c30a8475099a19daca1c5e128522c0aa41c005290661047028e3109e6568c6bc548396562cfc27995a3160518661a2983f07460b9c368993d02ba1ebc3d992e329061e8440b873f0f72656419a83332eca0fc409b845d0476079cca184f10a3e1862ca1d3bb000658eabc1c0052f06610471896411c915e0e5a99641167d1db61de9782846b08d43b6590d8b3a6432c7cc6af31f110563248414af3b0eccbce412380c2048ac9dc6d5327561e62ce9878b2071b4cc8154e38dc21c7a184c64529c507c60f88308893b011c24e54558d6e5152ca0c07109d9648e038860aab9b0014c918de6a89b19142f294e32b9a5132c91d841164150f6279854f287964862f28e30b1ab633c06d81da9f1b3e3484981931f654e9e9f293a7323162b6173992327c9210e31085428c371b7cc5643639006202442193890c360d8ac33c4690ac1615e370938ca917131c24c538d8e364bf438f469380ee1a4a6d4c64731413696039948a92d702dc972469380de139a327d5bf02510d76132835c8c271b8cca1400587721b44c2b870b0c9e6354410938d2c7a1a4c6d280051bb65ddc4b58bad12d215c405b8dbf0dc610f4a7385df097a1314237824f044e1374241807b0aaa4b72002cda50d266504c2b938d07721b44385864f31aa58f400282e7256218a41a285710af2184c28c8bb5164a29ac9ea95e9016e1ebc16199210575184ec2b938d32820014b2083b92c7a208436882e71682389c1c286b70c2536961dc98572c7a372400299410e0e657a349d941000a59041dc86d130ae1c2c32f938d2c7a36942b886b70d260e14c3385e11b51657e35f98e4b283615c1dc963d32be65046f2595fb0ae0ee4b1e8e1c8c27159c309593d870e64f2c2bc86925aa218496683b9068a0e1cc2b94a0b2bb0ff421054dda59a2404a6e53bb82764eeacadc4cb0951004601a80112d51656602380450671655e3ec842eb28f143c289855708415376a6e856cb2830ee4368938d1042651cca059558c5e126abb9c6b92ee5654e13186430c3d654610999371649653eae796070816151c285594d832e063c7d656078d6e581aca5c4690a2565262058512af0750749679782b28f15c470184f30a9e582471d5945868a0cd2c9fd38910d21ecc39f84f10ae21c4430a856caed314fc3719320859b153c2c54005800a0e041dc82cd2ed22cc4b1e815d31ad5da61dc83452f2a1ee41f881df07721b44173976910c24b34c9f5769aa9e58f44fa8aab2ff62bf2166c3b9068a0e04bca87b907e21b4400282cd0d255d5e2f388488d2758f4385865f16190b3643092cd02ee5282002c3812ed24b8c3dc87b10f0a098c96f8659000a1ae435b83b905ce1b4434987a12eae553c1a295e907e20ccc166876d031a0a123b6c1eb0eda080228cc4f3328900161c086d107720b9c3098693102e1e84aa78519068a5e54a669765066a0ccc3dc845d0476011428d813b07de0fc4069854b2c761fec00288bb0efa61cc10e59458a9e582228cc3812ed24e2497188690f724e341c086d107720b9c3098693102e1e841a294cd2eca0fc419a845d0a3204dc0d380ef277536a61a283b905ce1b4434987a10666084caa7984104c64b7c32c865f1b52364cc9b8ba0b28710f42a25941ac7a1c2c32f8db2b27f0ee4c9ec15d294164ee32f857b0e2164d63309934b27342dc84b81750316420caaf8f90b26f1b8c33485d8ae93162cba4858cb26b197c5d2592184266482423c661108d64ce371853ea9db0cfca7647438e865f12427c5e70432213aafac6692be964c62f38a74b0bb17c4c2e58398cca1b7cc1c592f824a1592c96c6212b2e126c23384eab25718d431886f731821b84080955c864b0bb419280f32bad64a6329865f1b39649e2b28540b1ab0f04c6a592584c64b7ac91c2190f5e64863d083328e9f196c3a757b7ab7e04c23f7d7b70fdd20c62f38831274e1eaac8fc2b7049e5122c8ed2ef0571646e1ca931d0c52535ac8cc2190b95645e2f385c88e7b1b2c39e591589d24f8aa68c6c1072a5342c89c65327c56446b93816c8d1f0e2c13186430d1d643e967963cb21b167c3008f70aa9f0eec33082652a9d0bee2d582fb0dd5642e3218af6b21302dc3378c290c760af2c83c09f0581186630c856cb10b11d4c425905816e076ac81c6590b9964062b88a669c1b17c470658ff8e621c72c7ec6410c3d63ee041816eb1f31a642ce9315063d63de0ef8a7cb1eb4a4494b86e724ad63ce37086b2b1e34e0c3bf58d3868e1b2cc6958efa4de4972c76c30d0d6563ae398871ea973098416294b8b1bb0b44c6e57fd8cae5ff2bcbc1492f2d589621e86e30cce5892c74c3b331a9639e1c88b34b007600c1bf54c78dc6531a3c5c5970cba08643c558e58e5e1c02c71c3ab18cd63863608700b1bf62f459898dd858a2ef2c6dc3871a1963661c38bf4b1af4b3cc32583f870e0e8c0ab983eb1ab19843855517868e545ac69c38d2571631632598c4abfb) (q (ReplayFast.packedGroup 6 0x388e5998bbf058a5d748a292f91c4619846538e21072a47a2a64d6c328354e460c68282a5f34514a648c3106a2329c6e583cb16662efc162882d067a0b649015145977e5d7459982c51b96357c4168ca7228a0f2c1bc921305da53fc9b8978518614516653975d16660b147118661228a47a695b8c30a28b38846af82ed06f21ad471186611b96329c36b975d16660b14130882d32f64ae4432886906761e1499392d5063e524414a83f303f60cb413f817332da59fc8644dcbaeba357c97c9601301645146e5833b194e0cf461886b5063e55b4a488b33177e0b1416c96fb297647a26e5d6011abe45141be827116664be4c058bbf058a29e49c89525304602e4bae96fb1b9645e2baec391166545165998d5f25f25804c058bbf058a329c53c82f505da30c41a8838d067a4514900918b29fe066c09490f6ac03329ca649601186153261ca8e20a5f329e441692f92eba30c41ca872b03be0564a64575d994e0be4b00c351067a4e4653c8d5f03be056489252f9994e357c599947d05da30c41a8838d067a5d726e5cdcb025253fcc23903c9b9741546e59525304643b40d1903c9b9741240d190f69abf357c7118b330722372c1b583cb079229e45df81df058a37ce16c91789b97329c710882d16665c5470d8c3106a20b4419e92032e6e4ab47ea92ff032642b23c5c261058a1e2a6cfc4170a250c060c483009abf1c1c4ccce211b96357c4cac72f2c5120b665383af1c4666745df882d18626274710482d9332329c1d68a79132a0ebc711999d177e62a4ccf826b07422ccc17c833d06a20e7c9c8914902c2058c8ed95ab2b32385c37d8e1b266258047088d9f266e4d4c41682df01c64be4bcd4d9f9c2e37cc6cf92af0ade10ac93553478cb64d1a9c8c999132a0ebc711999d177e667c35286af264a1bec99893911abd667ecce8bbf194e0ebc9ac8e22b33b0eac653533d8df64cf433c597b878e65eabaed75d14f1666e041802cb2e319841d98710b2db0e54bb58d5eaf7b075c04481daacd71ad401e803b0645561626c966a9c671ad4035803d007601a4bde4dd7840a348698a85df32da176268fc2d113c12c7eac283f28d8f36cc2e58dac8d8b1cc4a3846c19a4215b235ac6c10d8e323c36386c1163e2ec4cb88dd70d8a1ad43688de51c660d1432082cb0cae57ea58fc6c10d8e1a5458f8d1f313265c46478cf33333565453159978d2215b2ccac6cf0856196caff4d2190121dac0e44d1f8d8e1b046f299711bae1b0436386b50c8217c468f98ab1a4220da68fcb1f0d821b1c5d883c91a3d2c7e3638b1f0d8237b2232c4650881660e2ca998284eb16ac13a8678b32707bc139560f8d9a583acc8c63b09294f2e1a293cab31f1a6c34a8555024a14facc6c667087a184c0e584c4aef31b2cbbc5333a66630a2cc5c3bb14115de6bbc9606abff1794aff5693875e5a4cbb2598981f26442cc0cceb000a321a58fcb1f0d821b1c6e65461a8c2177a58fd98132e22c7c6eb86c10d8e15d42bc8d8b14c65fec5d8979d1bc9661e8e18585239566160028c70b307191442d5611974a2edca3a8bd2963f65c436286c10d8e2c7c6f28e330e7a194cb088864b3031b043638d46b2ff1b2c39e951f2c0d65f61d79340a9b30ecca6c597b977e1cec65353818e1e1c3430b9380b2f318ec25b82c0b2ef0b0c15e588584ca6212cbac69b0d2a15123f7c7ef0a5565ce2f18a88b2e31b043638de8b2df05542b6596d88ca09543055903884e084cc81596b8cbe15d43844dd78d821b143638dd6b07b0f2c38f55478d96551c39e4dd59ba6378c2f28dda9ba337446ea4e339bca37a42f88dd69a3f1b043638d1f1bc9348640b9765191d347e36086c71bd21b146eb85f10c821a54b578d8b0caa1ad4ad587231bbe19b43668bb1059657ec1a28c8e99db179c2f18e32946b28d46764d1d8cd612ea68dc4bb1a0f118c2214bf7868e2e0a51aca351a0d2e0e1da93e729f12b9e044816e946b2fdc5c18a351a36347c3928d211a3a1b2c57395f98ca60b441c895d89a230d1c1f74bf797ee347a67dc6c3083a125cb1187ac99a30284165906510be49123d4c46f0f51316683281a3223d2fdeb148cd09707346c5fb8cfb1706348432993e310ca20a4c1e8cd09707347c6838d1b0e4a56649d68b8318b234746888ae70cae17c435b95f8b07b346cc1e932b15cd65a61a386b90dd560f668e8ced1a3617842f8983caef70eccbbd583da85234425fbd83d17ed659e3658708b07b347c6838ced18b2153c27986bf0a16346c2058d1d0d6e60f2cb2c2cb07e5658616582612f89580e36b960297ef34746888d1f2c820e045fb8d211a36658443492d518b20ebc1a283ef05a22b9acb0cbf71a421b2ccb0870b075e316227dc4fb02d9658e39293dead130e04bb54bf79a36341c66898a917060b2c62c99611a3e1c9468e98c5275a2fdcb448d10b2c3346c32986571a4262a45c147618fb612aa007c7610ef2003a03ec07d0145552e234803f0096036c0b547bb8d721e5c40b954b0f765dcabafc3ad2ebd657e1d68a18b2b30f8c931594381360274bd597f9004201bc0879076af0714c425e56159f52064c84455db871a5852ae6d72702cd521604d97ab04e20df2a41c02100de043a4e7c26b29092326968841d2bb518662f0935c850b0a141c3835b072e5e0c35b8618850b) (ReplayFast.packedGroup 6 0x3d9c7b68e85094a36bc5898db70d6e1ba298dc4692e114ba6b2b8ef0a54338ac8b7c5f10bc63902715c59d0b3e38ac71a5145ad2e5a52830c59d0b465dba7aacef11eaa3b5a7d2c1fd1699391e394990c9c8b03e4aa44e399e5e3c6c1f58ee09c43369470dc46d09d5385e27993649c23380489b81811f6d38060bb818d1f4935d66ba9097031a3e426bac1891ae9378e236939c9b6345bc7db8279231135d60c98fb69a470e7c1bc4cbd8c425cfa621c2c505a223825eac9e717aa15dc56e4bd58af215cc5778ae1282e1c945764b498d2a1a6c19a4b1f8c425ba2546c4d70979272683084a72541271e95492a509464192413c66b08f613123ecd6290ac91d2632f99668e83018403285628e67199436f987e8d83118c23684ba8c2f30a4653896a8c2b0b2c58f98a28b9b118cab28533005210fa1e1c5711be10d7e130938486731b5c1d793d0866b0134028854486071a9498d42eb865a087a174c0512e010b2633182e707461b7410c8bbf103e209c96687410f4e4f949a8934c853b4de4bd1829c85370734ac542938426641a10accbd038b386c54682930af207146d894bf08ea218448082151c0213c40ac856c842b085462182e31bc639144168b490d7e13cc2a7850f020a0a4c70d8a8d038a36c4a5f88611202218c3cb84750af205641c9856d0d0a35d4181943d1c4108566f18e450d7e13cc416854f0a1e142c10a8d230dee071470d82ed02165864a5d93210a7908561498e1b151a07146d894bf10c24b340af835e838b0854700882d038a4f1c71c41c58526196470d8a8d05260f0c708829b0cde15e497488670ed220b470d8a8d052615e40ef81c5013e603c6ba429b842a380414986d7105a386c546857917aa1984a6d8869278e451410c8e38842b386c54681591c362a3408d84f105260f0c2bc821503921b043b586152e19085670d8a8d09e20a4c1e18579013e08542b6873f10ce4d02053c05d0e921f643a980a7085d085610a8bd50cde386c546811b105a13c414986d70af211cc30a92e91aea218c26b87ed2781085670d8a8d023613c424f82930dae0f0c2bc89c9138e1984a6d886310c2219c3f689010ed25294295844f0536086410a8e112e1e15b40e480c7028a11dccab805c85370a4c70d8a8d1392271c70883c302361b5c2bc94db10c61e8419c82eb05d213c43f68337272e14aca52844f10ce1da443089010cc25c3c2b681c9018e187423b847926761ccc12187368527391c9b58d2305262f544168e17105d0a4e2e68e47197a386c54683b11c0215cc27889c9138e52f408d934718860d44171833d066a1e8c3cf87a5264e24043b487f1294a14ac2278427271a570c0e381e103c615343fc935f042a0b2414d86170525570e70d8a8d1c0215cc0ce9194a71b386c546857309e215b40e4847308ea027c6d8866b09894d1e35a93471059384670d8e108b9b391c41686e10b9a36c470b92e08b9b17349b58d231c8e378c70d8a8d105a5dc45ea80a10aee11d41d886e110ba04643efc1590d81173670d8a8d105a4dac6918e472ee22f541d886e109de1a2c3488de30a9e217408c85cd1b6215dc3ef45cdb136109cb048e39197a086432e95c30b991f7e277882d1c8e378c2a7989b084e1b8442e81191c362a349b58d232ee22f541d880a1299e1f7c3b5815903914dae7238e451c3620b41ad8725271a1a549ef8d749c4719747114e1b9c3620b2716c6d5327d386e70d8d2302ba38b41d4936b0f664e2439f8869132e38046ba8821268238e42ba94751b614dae1d49487169138b67168e46a68f35d4cb18e449c5b35d472287252c52378a710c1fd1c59386e70d8e211c8e385cacc4e219c8a386c1e38e21072a5e7a710ccbd075e310c1a8833d1aea5fec6d8857524bd386e70d8e4517aa32f41e086610e762194993936b1c024d1c2ba8db11aea51d471c82191c414dae2b8934797aa19845a482d9058a4dac1c08395256e310a70dce47079656ac70d86e1268e38029e3c5191bc50d7e17383b9070e0d7a9d0c1851fbd4e060ce905aa6834d0465e43658ae213c4c9f94dd06ca218430b8710a68f32f471c86c917aa19741d58219228a209c2e68b4905b20b1491491eb0a4a147411890ef244e009cba7514587561d04710d3c71691386e723871f1c2f1c947224e1182b22a32685c4f13025329e2308442977f1b649a349998db662b2416c82d13312cce2cf86e3087a199c30986b30bbe56fcb1c4a79890602cc2624997875215c436a84f1070e05742b6993f30c5264e2ca98fc905b2ccc53c860f0c2a11d48a2882d1a16265c4c98e1b194e0b441c2826327aa58fc3d892e30f0a20a43dc95f705064cac33e83ef019a090422d84cd06864e8253cc82d1a16388453c8bbf0f624e025dfc8290f0a20b4685838504c6386c32199532bee4cac2ca81fb0bc24d747084a79905a342c1c282631c360b445df8a79228a4aec97187b930512efe32b8651177e615470b48078c86201ab0ec59f0b3a181ab00c96b32064cda9e7c3b92c394e069ea8ca6a5f31cfc433880927120ea49c051e98bbe17642019780a28b20b4b228d0a9c470edc9f28219279e0a526e5c2550415357e179826f06fd20b68a2882d1b96388c1e38d5f2f620bb41a88ca718620cf40bb9146a28b20b46e58e23078e357cbd882ed06a2329c618833d2319))))) (q (q (q (ReplayFast.packedGroup 6 0x34c42638467084238e4c1a93212e323bac77384a70a3a363c6c88d930c821944c2e8d949c734d042cf8e3926423b042538ee69c73119c2ce85a108424d04021809f007e1a8431586330d5a18d42cf84c509b2014442c85170a7e0524b1b807b04663bac72a8031018a065c76e96c506363b640a3963b08ba3bc49738e391dae4e1415d8ed5051a2a9a760d7191b1b1a842cf85a31b1a4ecc6cd857301622944c4c8b9d046231dc10c8ed49a6318cc5b29341013e18ac311859f098212649908e971a661ab4350859f16ca4c8429d8d309d2f12942538f589a6316845b2859d084a188c6988d3b0ae257940584bff88c64d1a5b2cee516ca2ffa737c6a10d5a013402885409cc3012ca614b6596ca3a5c0c7818d1e7e3984b9b96c51e3a0fac7984e3daa0259ea544c15108da158a52aca8914da10ac52a4dcb8b3a167cb3b4cbb81e2476a653c2f92c6d2ffe760856b1ea52d1e0258b4697e3167c2d08ca6979b168c2d0803933352dd612582a504552d960c48ee493870a9cb5d491d82965a3248dc04704761d12483c2a705b1232e040941a8cf74b5c41046458bca178c10a43d196ca066c0ce8e6e816302c43948efa838b0eb41d18a3c816319141e883a1038a1abc2ce859f1236247433d966b072a28d468c8aef075a0eac51e8b8b1196241c83080b0920f18d42cf89071c7a3c0c99b8f371e664c84b2a49078c5618d45e682bc9197246c48e867b072a19141a28d2a8cf7232c32283d1075619ea465c91b0c8a0f440e286af1196241c5ff89c532bd232e2d1859d041e246c5ba86350d5e0f441d0837f0c8a07141d68bf1138623344fd88cb27812fc62ce89b3138a2a125bac645038a167468c89c315dd247632283d10742071431a86af0b3a168c1bb8d1915de0eac5c5891d041e270c5ff491d8c5618d4357869931f20c7c83082b892370f441d186458c8a3c0c77f859f197616747848cb48c8b167c65d859d196a0f440e286451e123cdc1ef8f248c8b0f441d0862b0c6a38e415c8b75123624741e883a10c6a1abcab983b106fe4f0451643d18c8a331c7898f051c72191448e859d196a071431586350d5e168c34c8ad91b963c0c7958f1b1df207f45f8839506460f4415d95bd168e4d940bb93849e57191456c82d119813c4e32286230d324b246634f058b3e191465d859d196a3c14784c5e519893c163228eff92362474b248ef08c8b191477dc59d0b3e1804a1e4e3d8b3e168c620c24b045927164e2804f188123b64768ed8988318ac31a83c7273e2712322c6450e512f36ade9350938b1abc4e24907acd6241a5b2cea1035e39d2058c6350c56500435686af0b3e168c2d092ef06360aec15c83d3016207440e79526968f00ec2d185a1011203cc0164ae786d62b9a374c36b073519ee558859d179a07142d1820f13862d92322cefb18822d1c1ca86e90c5618cc2ce859f0c0238f41a28f4f17ba38d46958b511c82085432293d50db6194416887b11e4a208c41482a70b9219ec74284270946131c25f8db69df70714b338e3d1e6d2d1e77f8f050b3a2cfc2cf8b47038a168c1078efb1f4a178c3008f369e0b3bfc2ce81c50b46083c77d8fa505a23c4c78181c522de3cda781d2a12fad3bfe19e8efe9c73167c2d1824f045931060e28e391e561a640e286af18825faa77fc345189538e671c97cc9c87018c1054e398d5e1a640e28c41863e41848a248edacbe3b52374c59f0b460a2411888ed07a23c240e28f2f068a1ba24e1c33d03fa3bea476c8ed05120b62476c289038a167c77f88ed0432270c62093c107ae38e2620c59f0432071431a86af06fa3c0c789833d18820e547214f038b3e08641628b469dff167c2d1828904623c0c2cf85a3051208c40e28f05068a0b145a84e2bac8e017ca0c43b78db619741db97a68dd33904662821917b90716a91943d0e5252247ab81c51c56548c31586350b3a0d44997959f1c7a3bfc7928bd9057656f47358279167e2d343748b20a65f167431185a10d324cbc9ef8424a91354c40e294890e5e598a785cf0b1eb14f1e9e38ee6a913548c395943d9ee238f68b7859d0b3e0854c908e3ca7a34f4422e845b1ec54f46a9b8f6a9e173d9c2e38f0aa78f3b542e38ef09b5f36bc7b84f57ad22094c0e286ad0d32563c1ab80770a1e5c22787c3132c9938ae2cf85a32c5d37860a9835700f215926d7cf0f0b8e3d824e2d3c12f6125d667a8c91050a37aa476c91d138a086447641c58b461674aa681c522de071471595231eae167c6f086510b3a3764320897312ea0cec6d796492b0d3d5e1c88b209c57188c34c8f5725921ca47154f578d5a1a642898e47862a0d420e2c59d1c62167c71e81c50bca08520e2ccc10c461a641a881c51c8e0a14a448d269e033dc47ab85a71e014cee99d8ef09c57548c2ce8f711eae3c042d38e2b1c614f060b0816323b53e967188fa5188d4e7612c961ca71b16742cf825b08d6181a9c2ce551dae09e4769536b9d3e39c40d18eaea6cb3acc75a82791ca50b5e035806705ad4d467898efb04f2396a799cf050b8e3cca9a6c48f08414d1e2cf85a10a66110a9a0c50526354ceeb398ed28dd3188c95886330d5a16742d08699062a143cca385470b0a1264ade86e8a54316742cf80732ac511962cf85a108c945be2cf92a09b5f0b4459046e98c5618cc260859f22de) (ReplayFast.packedGroup 6 0x4d044168dcb1d3907fe073875b16ca01049a08e8f01a6109431986231d321dc424c8e9b089a21ac26987e50a82063c5e68e951d0e04dc1f58e91271a3a7412295891e1e07fa435c75b16ca01049a08e8f0b3a167c33a86011d391ff61f58e908ee32d9402093411c723944073475d889a4d7a3adcb6500824d040738e512e6e15022a6c18901cd15065b2804126820424073449d8b3a168c786976f1ded048606d89c28083039c0c686ad0d322d9409084672e12143c02080e71cce05140bb818f1ca6397c5a396c51c9e396c02180c7093a4e741f58e58893b396c733859d0b3e39ac22e86e7048e4e944dd864513590836227963a824301040738121031a399a090c0e7024203545b2859d0b42188c02086330932108422f846b089201dc212820d031a05dc0c78e631ca6397c02492ff063630d2106c0e702422d942ce85a10c46010431984990842117c235844900f201dc0328425007e592410682470482063472b96911cb5083628b854d0b3a168c24e80310a825a44106831b1cb60f9c72f454dadc259ba24ec14501aa4d7c3fc854d093a5a64a9e8d90893b2d1c24e818d1cc51276311863309321474319862b097e16247408d8d1a65048602080e7031a3992020c0e716ca38e402080d501a612744658f2080832d9435686990082143cb84807301ce5064084c17703123a22020d66716ca38e4073862b0c6604245a38bcd2c8e014473784bf00823a140908759129901060288bcd0ee24f443ad875d00821fa43fe84d31ec63d64b7e8ea6808301042ce886b0bca17bc436805c90d701042ce859f134a21bc2fb805c8ebb16742cf85f10bce26923adc051179a1dc49e8875b0fd21ff42a68f631cfe3d6c25184cc8eb718cc3158051097e013c0208bcd0ee24f442cf97371e1a0174435887110de1d74785410982120d4408480e7062a05dc722474b809a32ea084c0e702ee38f4073875b2cce2d9471c93d11d9e3b1c7618eb70212063c12382151d7619d418d8eb51d66506c01a80811ce2010c3a597389c7b039c3ad966716ca38e49e8859d0b4658dc1078e3c9c8b063c75d4e3d81ce2d9401f96591b2205dc7638eb31c7a3a7a6c8c1770211329e22c84cd2746152a61ec0632c3930d62a08e6b1cce395c0a282412c751dc60a281371d511d7633a8e7909463c7a3adc14502863cd22a0c0350062395a115c23304563bda24ec0d51cf907fe01980351d1904867b5969f1ebd04267638ecf0dce3ada083c59f186a30f432285f11875039e0908b650d5a16742d086991cea150423596f502124e749c680e71b22143a073cb65024239d4084854108d6587476c8ed704863ba406b8e8b027e00cc2d0859d08d61084025803f0c66188c2d1824f04aa3b547698f69008e12747758499010200b407381070eb61d749af81ff261a0cb49a38ea0893b151c74b41098b3a16842a0846b08425bd4025803f0c66188c2d193411dd61dc4774849908b20364040802d01ce03c4084810b1d424da4b32813b0466096c12782591da63b6476a8ed7006a0cb40f580d70939150678185408ee338e477f8e548a833bc47828ed3048200d4025803f0b3e168c774845b1c8a4d0477585411dae3d5478480d71dc21dc4ba08ea101e2476c04093852c5e3b54653951c9dc3035c3f284d28a8339149a08eeb1de2150476c86e70b1220b22a0ce45009616842d1803f1dd23b840688e55010200b40788ea126823bac5ba80db0d421ab42cf8257262e117c77393c70a8214842c48dee9dc33c147698b751daa07ac06d8e4526823bac5a38ef11dd2116c1208035009600fc2d185a11df63954040802d01ce03c4750813b093a0cb4b478ed89c8b3bc4774845b1d1656f472a80d11e26391409f81411db2552c7754e459e0a3b4c5ba8ed503d63bc41208035007e4fa45ba8ed501b6012c2d185a1011239140168ea101ce127419889c31dc13c4eade8ef11e0a16742cf8f55270a2ce43228b409e0b18cc3118f031e0a1094ade84989e133b6477886e71e113c167828ed91de23c0c9a08eeb0dce4184784cf5504293c16b26969106263b740ca8e8a9e07364423397091c72395435686990a1e3bfe5a38efb83023aba772c25b262d36469a08d911d153b062599320987b167c61e8c349d4b372c41647638c8261723accf6709463d7a3abc77d0ead1096356859d0b421a642128763084104865b281211d5e3b0471c8ee91d4a3b9c3ac8eec9d4b027c31586330b3e3a92760ceaf03023952755c13b0a4258ea752c4c126411d660db80cb2d7a1d643f496d49c7316742d08467269936367b284a31eb934c67558d310a3a147c7524d319eb6149475441219a62027c5b2862b0c663bb47458d9109823ba406584a50b3e4c847738e8b1b223bb40c98e552e6e36345e68ea10a4a60dc2cf9321261a3b9c74586ad0d325c24287854f02412f360268bcc9b1b1a843568d8d129e15145e6c0f9179936462ce85a108ce10842478e388ec711a428744cf8c023d52090c59f1b2216746c780e9026a365426785e50eb61d8c778810702424e3419f8ed8899f3ba42ce859f0fae001c26782330c0e3d5274bc6ad0b3a168434c850f2de938e60c98e549a633bb40798b650d4218ac31986ad1a62591c041805127e60cd4b7f816d09763a5c16d894d0ae202c2698cb6526821674311859f0b42)) (q (ReplayFast.packedGroup 6 0x220c16582c51179220e443886f10f601ac036860b112a274444185e528e226e2441c03b0072220a44ac5f1248d221e437887b0026019c01d803900d601b439288eb1366276c4e882dd0c160b2c2f888839f9e064c853487b910e21bc43d88990d96229c432886110d21e1496692d5076622544d488a311062494bc68265117a0e04bc894869147225444c888710f622f4c6988a311f5225644c888710de21ecbce8895124622d4c6988a311ed225643d88992f3a0ecc36588a710d24b5443092cd10ca1e14443886f2ec223dcbc688951169229ec74887a913321ec44c873b122d2266443886f135e21ec4328785113224a446193ff11fe228e1ca978c9133085443d886510d24b5443092cd0f0a0ecc96588ff2f1a230c44ac3813101224632083b30cc24dd49b1882091071b2c43d892511f60e244414887939621ec1658886911b05e48a1488793aa231c36589cb10f61984bce98d331d226c448288650d6a20a401e803f3142170431f97a091070b94aa7487b90f6220c00988e911c2194c44e888d072a221a446c01310f62274470865311061ad401d803d25b6221e468992511a5220e35a8013007600f41c092db11a2234c00288e490f7004c4708013119e004c474889d002621bc46f86bb313e23922dfc03d007e16fa438c2e304f51f9e463886f11691d361d782d127365eca197c6530cf10066329932a802700644b7832f0e9a1f9c450886f116a004c19788bc80270d1c35c80130d964facbc447e78e9a0cbc009978d072a220c453432f865e1d3600c8970865f0cbc3f3806b00d21d3417c835903fa00ec01c803d068e42640c98fb88fcf00644b7474d803225bc3a6978d10e11d363a687e710e3004c35b86cb11de2fc41d7978911f51f9e35b80130d960e544848345075e5e24492474d8032004c0028910865f21bc00c8964805f23dc2f888fa803321ec009803b007200f401f806b00da00644a092d10e9a26ba00cc87b00260cbc00c893510de251a00cc70700d2019c01d8039005e006401e803f00d601b4968850d092e21c4263858509ae182c4d48979087e23b47fb99872556430494e92a5027a03342fd96cc865f21ec009803b007200f401f806b00da1694197874d8a1a125c438858509ae182c3a691e525551d3638388ca865f1adc2ca80130d96221c2a3854f065e212cb03893c865f24c400992b30fce252c2788b610e1a1d34197890a90f721ec49942ff85c60bfa445c2ed1c65221e01d803f0a19220e00288a290ff0ebc1a283ee90f7004c383887b0e5621ec01e92d100d200fc035887f105a26c448c8357279521fe01e806b00da4b44305887b10ee1ad44a8806900d60d5493a401390fe004c4a4887b13b921de034803b007e01b443b487b80d200ec01c803f00da1afcb14850d0a26125c27985850ac521de28695d10a2521d64af849a84f716549d44129875a622a00ac27b23a9004e009887710f6220cc5c8895007600fc286887710f6220cc5c801300d2005403685470ac613cc09488750c2615143688899111a109c437888b11221adc32895fe910701a401d803f00da1a5461a487b90ee004c6c689c325c21c9444c48778026221c6c6887b16ca21c444184750ade13c44b9856d10124e2443b4d8d9386626265dc39d2f19221e009888700d200ec01f806d3152158c2864c358d461b842b18510979b06dc0d790e2968f40cc0d9900892432fc447f833d122d004e3368069007600fc036850d13861c6c5a3806b00d20d5c5e68199002a04a44e1866d0e3600ec01f850d16ca00e4009854f0e4a161424b816f12420e6c1c3894117e2462c92981a721ed2fc61a2834711dd2f3601d803f0d6a59ac5bac6b10a252d964e194d2968f158c27985130d7e1cc24e1c03b007e262e34a86a30a25248600a8069033204ac01d80391242262c48449b5a252542c86d498b83be046ca06487790ee21d41c3986492e705740ac887692bf11ec275495d870a611243fc87f12e524b67c2908b02e641ea48fc0b72e6a4cda43fc95d10fe0054009816c90ff25744c5891f122201a400a942d2b3204b44af887f02365812491c92310de24b24c5c9610e4a25c24aec9730cda0f24135806900ce01ac03695ab25da0ae4033806b05bd254648c8905067e27524a5c571126123b64da857b12a1232e46585710ade2572465c98b0aea252a438c03b007e153c286486f8d7a36a2436c04f009618ec31782c090d715e42ba887c8ffb117ccae477b82c20bd4bd8477181ba118425996ab08811d6e01880432cf9161e1da83a71715153635a8350843f545435a96d6823b1bcc37b839a81db13fc28386b280ab151c263858680a7079c750821f0186506410f81e700a60154061859d0b463abc076854d084a39d41e880c91dae5dbc769976d05b20b7c144824b1daa23b408e877b2e05153610f80c32df1109601c85a30b42398210fc21f019e031406881e70082102c31986230b3e10942a68bf11d4239d476b8ee71dda086c5ba8525278e126c6a7454d81a2079c77444259dd21a843568e75084a15122a0c6330c46126a10fc1e71ca9015e0f5805700aa1df43b9880f043e5aa419f85fc884b12cc2cf85a12e2d086e237939c83ff0fec21640e784360472020c54d0eb62d94020934101ce3a3c0ff938d0ff907fe5b280412636167c0ff88590a9e) (ReplayFast.packedGroup 6 0x2746b8893ce939f0eb417184f1023621043cf94ee9397061c7db49c585ea05841bc49c381e6059a2d5c6b70f9e205c2d586eb03f60cec18f49c1a11a062c7c3433f867e1b4437647038e021c0c34e9504937b01dca4949bb84aa096c19149b7b296143a4d6c54f1059268e32c86532981100623584010845263618f82ef04511a3e1d793e732f9039e16882c51725003e402880927121a3a005c237001e1d4c05180090016039a4bdc1510a0a5bba4b6c251063d139623084b309c9259e0ae948692a7326444e8a26927f098c32982d131e25f1249cc7252bca188438d45118d7e144247cc5d125dd22e616397f088fb11f42044799821e009c104478388ce139a2d7c3a52bcd16b618289d312da085446082d10ca21afc0188035072209fc49f87830efe658c3e792b313b216b49f189ad286a26022d6c641006a00dc2f185ac860b259c4de83052ed624e2182c9bd060a23e41ca8a351172057449c898d2c521c944e089b70752616a182c9c3070200d401985af060a0d1c4dd45af8f324f142d789a3137a4eb449c898d28521c94a1a94330bc227044dd89b712f6254c1a3856f2a8d16be2d78641136d16be01a80370d7616ba4e1c6b913751d2e117823100f200ac220401380261d2a4dfc0131bc526e600989c49367004c9e042e980260ba24d8c01319f526be00994c69353004ca6849a18026624a4cfc01325a51eb600987ac9333004cb8d42f180260bc20b5c01302d525e600992e692e7004cb244971802651e24b7c01325b925a600994f292cb004ca0449618026502a4afc013280d0a5e009829692a3004c9b3479180261e423c7c0130f1d253e00991da9297004c980494980264c1a016c013005901ee009807a928f486490b84a320792506356994900812386bb988e1109524f637a98f2926b0afcb5949338b2a1aec171884092631ab435186a90d365eda494c01308da4e2a492d377037606a487341eb8cae07aa074c04901d1087e0a8821e86cb1b541b243038d620c0a491c6b73329248636899448023011c00848ef8c8223ba445c6a91115246637b89ce838b0ebc0e249178c5e47a2489c47b2b092446337997891ab1adc46a41ff889607fa036c48300d901ae35a806a802f118c00b407d818a01f2485c6b52921242635a947e863f1ad418f43218d6a0c822dac6b50b6924161c5988091ff1ad4a2a48fb8d7262ba47bc6b52f5107ae32195f0802307ac00848f38c5e64b2346c6b90d191e1e35b878691df19449ba48edae124c0a475c65532b50c9635a832491d31ae4c4f48e58c8657da470c6b92bd5237e35c94de91b71adcbc548d58d965e22469c6b72f2523461d7979488df11bcb9948cf806e5b32465c6b52bad1d761d1993c81d303543ae400d837a04d40748525001a5a1a463c8c7235e472c0e09036918f231c94c81a920c9231e0d681ab20b9230e8d283e124ad21ae0258051097a21aa45ec73d27de573a458c06100a2013403286950d361afcc934889872a5902435c9a110d622244a78475116222f49a4886310c2205c48088c300a201340d1911709464462461c88900a2013c025804d2076404c0cd856d0d0a1a2c27889770a7a151c41694a9122522f6025804d116b06a40d290129163014402591c32066128c8de460588d618123eac4d7285e12f4ba295968f530e741cf836f06471ad4191475580261ea2076c15101da087a006c7550faa0294006842c915b14140a898c882cb03e40e68164914f1bdc1769618914301ccabc489d802619bc371843d0bbe25ac53c822726ce502409385449117054427f821e9107205c3d086d1067e5dcc19985e1307121ee044885090ef13dc0b3486f8c86098416382808fcf0b8c19f88a28bb342dc0c28fe68b9f0094014816c8b7f0d648d783df23310d661f59958823f0374abd40b58276047a036c26d016a024a035c39525b501a61f49049051a47c2033d02722e20a348bb403d887e55c422185cf098100e6009804d277d00be06584a30151005e29995650052110a009c017002600bc65d40179116004e0178013002e01ac03380390bc2272c4a385bf1362178c2ec89be807301a401c802f007a251c46393d313624b444b84069802600bc474406790f600bc4ee403b835206ec86a4039920a00be01d886f002601a4033806b00da5e3430582dd06b200bc46187e7113a228445e8347059617c4907402f90de00ecbc6803d0026019c03582dd188600bc4d791d111fd00be01d806b00da21bc305801300ce0b74bc68c43007201a41ac9807005d00e601c803d23ae3f3c13e921e8077220c01d86b510ee258244cc3a31331181e31086fc8bb308a4c2542d7868e49d201fc2651c4500ee03580691132220c4378013002e01b401d86f90c1621dc2b282293096229c6e88968807701a400982d700d60d644378039007a00fc03685d90c0e248493a803b22ee45ac7d4918f04f2169c3f3403b80d601a41ac801305ae220c4908039007a00ec4588fdd04f2477a01dc03b0072427c0c28fc08bb301ac009801704522264437806d0cca1b7c30585d8914f00ec01f850d0026236c4b288f327a622b2451c6bb29a9226643d8883133d2256843888783263e9a441c86f110624d4441886f110e58a44b24883910e004c44188d52c52236a441c88312de221cb1489409107004c033806b05ba))) (q (q (ReplayFast.packedGroup 6 0x3f3684f83e721413cfe09e8f3e9ea73f347a981ab21e5417e85183e1213d4176848817d225d415637a871506ce1aca781c0d71e053fb67f786751fd93de67bc845308b648c281ec23f048e475a81dd0870cea4252813d09f0cea42ba80cd1770cea465a2d3c3e707d64862201c403087d104601a85a708ae1042809c7fd07fa544a7ddc0451f754036027824b00f5402e80590af04824262805c23f048e4272801d05520193f3e8c4819b21e900ee01d8fcd9ea6402a492c92520ba46bc0d191129f7b18a413494c49f77010c8044fb99c1a20b209ac13f027a04d486b4f8b82a63e1e12683569b23012c6c84f79a47e115c9174e7f9cfa39fc0d481a5200d034606880cd01aa3f22068cfa701a246027b4cf691ef203440658f769ef33ec4062902e9ed3033406a80c71ef13d8e10183229ebb48241f092249eb71ca438a81d69eb31e3c28981031ce106be89b9037035e439a782cbcd1e093d5e86f81bd23853d4e0d181a720893d3e90783e124553cfe0a1813720d93cde1e681da9e6b082c1914f338096036403d4e3d979a38f2798d53f2a724102706c5e71c193a5649e8e949dcf075477381d89e5f094412b83229e5b409486a81bd230900ee01d81a321dd1a0684f90a307c2421a33fc4710ac51836340860d0cfd3cae851818922f521d643a84ec9e430b2c5564f1f8c425f2278ec2d105962a8278dc6b513764bd43044f1385962a7a787d09120e2068c8014f09aad60c8c78786011e124b12787c66908d53c2e1618f0b28093c368b191c70336446a785c3e907ca46626ebc6a30e66375c3c74f0980c6105c178446b8d4a11acc3f82f107fa105ca304f059ffa41d40d1906884db09b4a0a82ba9e0703248174eff8c121ccc03d4efb891e5b02775c02102593ba649e862b0e453b9e37a812d0e2a56fa770c6751db306347c54ed7831242f276ac1532dc53b4e29894e8968717c42f18b429d8f0ab41e74ec3a8ce10fc20285129d77626405e4eab808a3aaa75bc14b2dc5275616889d49d6b06ac0d1911c9d6706ac0d19072913f0b44165889e8b47168c31186af298a0c8a754c3db23151d8e168837d0bc61d8c5a14ea789fa26fa750ca9b068a2ab274fc0e109d93a760a6812c9d37118c299814d0ac53a6625096b09d2f1bd474ac6f30e553a460e695dc82ff3ecc899817f23413a3e282967e9d1b1ad418886b29d173a2c7468245046e47da746ce8b23ce08ec9074e8b8472091c12191ec9d13025c32496c2889b010c251844d014d35c6a58802c972b15e452d483995fe35c4637883917292116496818b10893a1e2f388e09d03105c016417b82f605fc7bf492da7c224b273fd0cb2252068c80e4e7d9cfa06d40cf81b1201139f64da819d03364042005c28d00152f365a38bcd033606848094b479cfa2f345a34e7da02e43140de9132801b129c0064e79938e1294250905e911b22347e84e75868a1d32738c41300590a7610c857d08560a72737d76704e6009421f4e67882e1702732c30b25f5398e0cb8fb69cc305f484b4aa385a22a8a72fc9b9123126fe35a98ec8ec303cca88429d8142198c9bc829d0f4618743b0496f809626fa006c0c5001907de279896f03ee1aca0f7c1ef0411396e34e86b10a1505060a08145028e422272ac6330c5612fa729c089011e0af20f8c5b703e21acc2798400899b114cc3a84cc8eab037402581530ea939462db93149c9f4be44cb498daada093c4c64e45a72e0fc409b81450a512f360ce8bcc9c7b406489181a3218d38e6013802104e538ce0fc802c86cb05741b242f780460bda711d02f22e60a348c04df78c461bf26f1c15d1479372e013810e9b530b1c01f4d9181b601ea5b2c10116c93636bde816c99f705640ae8a3284ef09dc53e85731bed0bde01082f699774d2c0f99624986b013c127807a9787194c3308aaa973f04043598b65a8de05b259fc6570caa19445cf4b3d8ae22c8a4e0c4dd09b601ea13ec6270c42012c02884c484ef15e4c804015a3c2005413b827d1f99005600a8fbc916722cc7d6919b03224232459c8b3030e270240cc8a310324b1a59dc27d0b4e0df259ccab307822a6258bd14322c619d48b44af98c521884be54ae5806e00d40188fba95a32b445e18d0e95a3632c1dd83b916d92aeeb6c96db02d92aa686781a3203d22de15794030c790df659e80ef81de22dc5728aa915760df41b586b515f12aa61c780ef116e2b941d089d5167e2ce459d83472c7a21a496a83f107de077c1658c3486fb0df458b49f38d6a0bb41ca971286fb2b4459e88b715ca03bc4ea8b3f1672194c5b289f3078e2aa41658c4315760bb41ca837d0c524ac2621c38f256d2d960cc8b3d13aa2d9459f4c3595520f1c4f948b793aa2cfc59d800515a122ce9d090b290835a2c0e945fb8d7e142a2fcc2ef041503be59c8b3b167a275459f8ad10dae0ebc9ab8863102e00145728c352eca17e42fd94cd068a21a496a87a110c222cc45b971515760d4417194ef1e5a210409d80ef0a3658ec9dd81e305aa0fd261ac6b9167a5c5455d4229875647ca060c0c1017e008c038822897e353743cf4b8384ca0eec1b04b6593e615e435f81df15a22cec1a28b8307022be6ba38af896c3635cbd94b2d8d6a0e54c7249dda642626a4edc2452c752766359850b081601024eacb3d162e2cb457c87252c51) (ReplayFast.packedGroup 6 0x40a8fac2f10641429e87291c9036644d2711ce231e9e429c8c351f3a122156a64bc6cf0da21b3464b4fab9f563e9c1f28fa8a3db0cb40054fc39f860f9c7e051e992e63bc288ec1512ac14276745911d213a029a897c079225d469e03280610ac1467633687170cd6633a8b2c2ef06453f1e01b80311f8d454e2388609225f01d42b0509982a65f9cac750918e4a351a836d0ad212224b278bd099168d24b683681a7033644fa422cf17092d05ee422892d02f662d483a50f19f36061483c5003a0062d1a855c143119d429630091daa07740ec0764e578b4218cc72b50718c024c64067860120e2583284ec67521a1410637a859f0dbe4bd481dc30f231d3f367e683eb07d242aa813c85913153f5e12c8d909ab335642d34fd39f72409a7d8d03b223a225433a81931f613b761f58fd29d5f5a6476e81831d5d3de60a996830ac53d5e0c696a08b4f169c84e445188a246448d383d9233935668a9909494030c8c6ac408d810621da006c497090a3de40468f57140200327e4cf7903aa41dc7eb83eb19f644ba7bcd0770cea4592006cf79247a42948208fc9246a00348784d599a460e6a208c05312e63564b2a81430821479e080836b32214796361859d0a0a477c2e151e1821e58dc01080bd03a9477e0a8931f2ade03b2539c08314cf03cc0b64a5194ea29cc5338a51124620b28edcced1f69475e7f28f9d831a05dc7ce4fe59f5606048934fb59f6a06340c78fe49f6b3ed40cb91a2a3ab07548e8d197213229fc2ea51c7ade202628e1c60119da17528ddc98b0e4546de84a903b032a46d285ac60119da425684a818f031242d28dad1790cea467284ad1a3032a4252840c02b2d5a101a7c2cf85210206540cb8f7e9f0b063c0c4818d1f0942067d5819321153cfe1e581da9acb17c42f38d648bab17540c48177210117562ea903a8807519420141359e7e04d28b2cf8f212a3ed40bc9134865319d41949165145146062318444a1bf033c86f9180a367140c24b5197968e29fc89a856b2391463e0a89440a2e71c9415f80bf1c361a249ae91712132290a8b8cb4714fe409a8b7c14d0ac658d44db51658bce28928b1d5ab0cda64728afc33d18fd452e53f92e89e9f431c7a750279f6a060489a44118082063420846f18a0612522eac17d2269100e37a984b0c36100c2ea46ef87d60f8c92d46838dde1a0c3784f8f831206347c74f75831206347ba4fa383be29fa770c6751f453b5e8af8ee11dae41dc1f5902702e2452a770d07703123b828afd05d223a454e33a90769e0b3c140c48b46a2a35b8c0ed512b9f6a064c84a4887a0be40ecb06911d0cea221a88ed03b03263ed2488c0b71221286e50d83df07d646aa50dd22907c24612488c66f097a1304028848112a224441138442838b071450d83a91459417e0c4905ea2235c941ff91109e430b44790511ba27a44e41f091229b3f1b0c6cf51198cda0af288bc0230116594288ac2d1157e0d14559476385a20b2c54c46718ce21d8a740ce812871444627a8512a19b13f48668420a0a34a2c8a9928920a206dc53f50f5a41a15ac89c50398d7e144a817c02d0f1e1022711d60d08a343d492d83dd249d08260a6856300f25d0c10440a7a07240ec8e28e23232246ec81791011e0645cc019813f08a2171c0535047a08e490a74cd1b723923a648df510d829a5b8a832cf4f230d417e832905ea203470c81784a7237533b667698011c5140e60248047008640e287dc2512f760b625f6c47117d943dea1b8471214103462c28934819f034406750f587c20f9c93b50f3826e050c8804135826a41ac09c9088a1bf43cc8d891bb2366464486f83fb048604e4a2d50f38092011488a50c787c60fac9305063a55a431a75aceb520c643a60d681a722213fb620580412da251a272bc4431a3910462088e569f8f3fb47e344cf8b3e133a068c0d301a1033e06880d7019e3ec286ac46d0a265b4c43a50d1a2f646140df90d4a18f0afc9be8562a177125c3008fb9148642b6856819b03424472856d0d1034e459284ccbcd1c7a431c848c67521213c5e23688749df312f423190989cb34cec9c2837c9677010472c8f171e4a2cec77c503581121302754c399206a42b41f183df1d5142b61cc90ad07c20f74900503587325f0cbff4f2ba06a3caa85cd5ab0d865d2c2e186890c42523281acf53206a19d40c490b8a06b062485d4f53a35a19d48d34f2d949639fe7a98f2c95072f9c4164331a06a0cc48724a7fa1e62a0c2f38a7e866306ec8d6432b8d322502194c32924b6443419691fc86530cac87d832921d10cae195833123e926d673f89b4a1e717c4cb94b758d3a2dd27abcf0f03123d5c81750ef8c526642081c103129d43362d093daa18f3ad481050bda2a215ac93e50b381b2020475d9554a12342440cd81a1223141c6987901920e2435433a90e4a0e3011409c9071006e5fb2857c0d90102555405e8f5b313128061658a00a15b5f0c8bb50a78cea617c80c50078356401a2d3c5a7249e0fa49044d1f8596347a850c6090c020954c52509da30246441f2919ca13319ac26084bd0902110a848d15f034e4332839c4a724cd41c68da856b22553cc60698f309cfb56ac3369448936b26d473e90170376431281dd03b21213c0e7818f30a0db431c0d090f2a0d3066c0d281a722b541961f583e32159)) (q (ReplayFast.packedGroup 6 0x1c9477f839d01ca0f24060429784121b7c3329465001a1ad476185df0c3607d4ad5949f0e661bd439886fb072a167c1e7822705620ab431e846b052e0d52235c59f0d6a144c359846b2e4e0d567828a4284133e14104855906aa5a341aa82090e4a0e7424c86a329a656440688403137e28049fa449981a20d54ac882090e4a0e7400686b5065641547958403912a0f8c7d84355801a0824392839d05da03441918bed06aa262ca6982d9110e28044df4355801a0824392839d05da0c8c5f686b50656034437a84fd0a06415438992ef110e0b6413590fa84130824ad2800d16ea0d54ac7832086ab5694ac781f5041200345ba8689057e034419197530e620e540b48ed684570ca433a81891e1d0826234856302a656940068731041259042fc4209a0c61cc4234856302a600340fa949f0d120afc068839504121084012983101763f22104c73108d24c4437a83550e2a08220fac1f5045608d62829145092d08ae0fa822b28ca3ad411a8585092d08d60fa822b28ca3ad415f8e1b092d08ae0fa800d045615642c285570e4a3e148c08497083a5cc4ad7839d05da0f2c1bd97d302c2058cb718e711e7e08d41898f8b03f108d619197df110d08ae0fa800d0d1250a415f8e1b2b4a1ad437a87310c96125c47995af093211a4209847f0ac6563c030814d05e2390c19187152fc2633a0fac00d0d6a0be437a85b909fe08ac2ab872503ea100c2cf85c50dbe199482092f53132477c16d830b05de263473789170c7a19342d28f8105b2363475083eb059647c411a91d89d4306347e1440383ea08ac392800d0b7213fc0a896e10aae042c28280d10d6a4604ac8860917da180497980630466093cbe486270c52102420195df313261e45728d6b1d423e061c3839115d93a860678d8d03ca3a841f58f1d24a612849264ea1a42a233c90b4d8da2da3eac8bc918b04f20b2c7504d6ba1be063c0c68fe088070c3c1ce81f907965ef401641f5801a16e411587251ad6155c27f86b50dea167c36f984b25ea2424c4c8e6703ea193473784029ad716e411587251ad600342ab81512dc2476c08585050d6a1bd4be48e670c521c547ad931d1b1935ae1158725001a16e427f85050d6a151c18d90410b82248e69d8d7b1aaa35cc4918d6a9dab33b46cf422b8b7208ac7194ea7a0c2477a733c5050b3a477cba54e3382a20afcad282e90cfe186c00685050d6a1cc487b8fb91f6908ae00686b50b72054433f85050636170418a82bf061e158c03295a505d2042c27f80d10dea418c7198715079a04b4359822b1eaa59bc2084e33a0c6003435a85b902a219fc282831b0b822b9418a82bf2b4a0ba430d80d12dc23ee46cfcf4f235a437c80c83df230d0c7618e83212ad62dd22dccf851d4e1c942ab800d0d6a1bd41ce82ed079656acbe985b9062656444b88d9f0e26262ca928fed06e23baa6cfcea70e4a0e741e585b905b618c41bd8ed52a4a467244ac895031a06247c04971879616f4733862906f63e2c0b081631c6516e67538725073a0f2cad5800d05da1ad42ab80d10dea0c8c5f685b912e21a8c389898b328e3fb401483712e9e075a4b8c39d0796626416c88868b733a9c392839d079656ac00682ed06462fb4be986b50aae0cac2ac86f5040e08144b886a30e26262c6cf85b923ee3b9c2af8d91137f503c83b4971873a0bb41918971137e058c3c74ea7a14a0034ad287312c823a9a852d5a52b1e569400686b5214a11c43448ec30dbe1994ad585df31325ab4ab69164a14b1cc4195800d072a1bec83180d10d6a1bd485287170e2a575476b50a581a2418c4434ea7ab1e17e21aac6b521ee3a9c9ae400d8dea00340a8810f01ea594c076871506a200342829145092e0d543928557222e13fc2838151021e03d497a80212c6e4bfc852860925e62284300962301761884c8f89b530363cb2852c3550e4a00340a8810f01ea14148a2911709fe141c97a839f092e05440878021004e58dc97f8fb5214a17043cc962b2ea201c405d89b506523cb21aac00d02a256941aa800d2c6e13fc2838151021e03d497a867f0a0a451424b911700420afc05d95a50f325d2c97f91710dea478438a918f20c63ee4b2b51e1936a290a8a2c5851511445e006850702a258dc97f86f5222e1c940eb839f1eb60f348c782d906a2451288bc00d2c6e054497f82bf03ae0f348f05111ac56245a85cc0bf1ef3445c05d4eb5a8ce1074a31400d801a3ad435f87252ed6192c15f90631ef20cac1cb88451c3613f42349467083a4154b988886801b00343928eb5873e3e12006c00d1f090cc675a8330807700ec86842099e563e347d881ad1485003619595a501a21bd439890631ef20e5c35f86fb0412527c85c87170e2a0da41b3836b20aa0f2431e850309ea5b94242800d00465ee4a7250b9a0c60344832d5ab0d12221a104c2bf20c61cc437d86bf072e3de419586f5079656ac3448eeb06e20dbc0b19111266218f4c6787130412140c85c8fb9317a4192775c3cb0abe07640eb80bd029a3baa8fbc3712e4a18f28dac6230c6612528d1c3df22f117e62fc8320a05f46d48d145d5a0ee19d42ea4e718f2239c48174e43928246ca6b8d627138a35c22fcc5f9063928061b5839c92e30e744b8863506f525c61ce839f05da357c1bd89090a06280431489712872390a081c6af0d5a) (q (ReplayFast.packedGroup 6 0x101cb72861b23020d2401e800d04125a94a0c912f05be161484c82a30e4a029c73f8e7d066208bc115909c85470a8c44a4349807a003410496a528321c9414bc1db014f28047c2403d801a0824b52912f05be161414b803d0e261b7c38a91532302426485c9449045e417c74585d5014d00f614b800d04125a94392803d215e02fc2af8329873a05ea01ec00d2d4a44bc37a832908e2454c305961d0cca00f4744809c807b003410485850e4a0ca423896f322a644bcb0e817b0cca56ac1cf839d069224242ef8917080a00f21a4c39f073a0bb41e4956d06450ca614b800d04125a9489782df0b0a3c5c00696a5225e0b7c83b82a385a227b214bc00d04125a943928eeb03aa0e74857817a84db04e48f64209801a156a0bfd31b2369030675d81d4812758343778f5c810b11fc049400d801a56f40bf81512dc2021404180f302ce3cfc0b6408582fe054427f96e10a0e0034ade80c10dea02140ea82090b3e519436f92f50ac6477c8c7830b0e4a0bb414b92d128c65b940128097283601c4a728f17305e09b42d3867522750a5e0bf81510a0e13fc10492f52dc20034ade81d52b561bd42cf86df231e0bb4a328563079e0a24392830b0b8a021428280c1013a026cbfc80c3004a5b9414b9003305e07942d390bd227600dc1f582d3249a11348244297968e60bc8bc82d113d108260bf81512dc20034ade81d5010a08241a79429232e3e8c0c7826da52615ac8ab4209a30202140bf81512dc20034ade80c1013a026cbfc82bf114200840ea8f170e4a043c11a982f04da414453f913b04120b444f5426d914240bc78b81d50a0a141c37a8e672e96549438a92ef1e9e0ca489d408582fe054427f96e10a0a141c00695bd01821bd42a39041010a43bc8da834f207650a4352871506fe07744da8a510e4a0e72042c17f09fe141c82081512dc2141400695bd0182027404d97f9057e2284010808503aa3c5c39296c9021e0e7418d837b2e96452c82a4209a0ae128c942417f801a03040bf8557041209b4151941900e20d2436f95ab052e0de4a72946330964204b72434984da0d3ca14817f04121c9485a42a384da08240bf8557001a030415186df052e0d241bc94e528c601c4a8c96e486f34b44888873886930a8c104800d0182186cb728025012e506ca928d5885470a8c136820902fe1c9400695bd01820d3ca1483492836008491c91971f4642521a7cbed2e0d0d26a1491c2854705fc19587250ab20034ade80c101a207647738029004e00841e686c32dca506cbb391c284db08240bf8725001a56f406097ab0136009401096e501a248e4136861b052e0d3c8018a4a84db0274bfc97ab2b7a228478b8a4a846b0bb4a42420982fe0cac392800d01821bd41ce839f05da082411a8a0106e209b424591ba84db1bd4310862f0e261bc211ac20902fe155c392839f0d6a3b0c1ce82ed0656156400695bd01823b9c2af949f05b208d436f86650bbe518cab692d0846b08d44dd8608846b50a48e8420982fe1c941ce800d2f565fe40fac55f137d05fe00680c1057e025c01296e5057e027404b847f00425064ade80d12b4a1ce4a72861b2b4a5394a4f906323a9034674e81d4801b0034060c5852ab1003606095af046a034438a86a50d46003435a89b71e361b7c38993f502fe567c201417f86464bbc87d888681a303040fa800d1f0a1ad437a80d10b0a1c9472182ed0739034619586b50dea0afcad288f31c361c8c24b95af1c8611a420982ef05da1cc48318eb5045a0f3c325940104da0bc2060c20903ea0304bcb800d0216141427f80d10d6a1bd4719872502fe0c5c18592f52b22170432682a3082203b43898715069257341bc4411882205a47574411a6b25e64acf8b3b303a3d520bfc0c1041207d400684ff02fe167c36f8909069305a4156c31d1fca060c0cb8f9682ff03041048e330e4a155c28281f5001a05fc16c92f30cda0ab438a95df25de09447de90fa855b0b64336855725e65e5c08586b50dea3a9c7338723063e193415182a70d5e5734801417fa30203041048e330e4a07d4bcb800d0a0a13fc06882ad17da180457295df30f205a46b5817f063b063c7ce417f9fca05fc69d8183094244b2156d1810182082471987250aae07d4bcb850501a20034156871523b63f1c39286b52f9218a498e8169149641b418e42ad818208247198725001a1ad437a8e6723b50a8e53f8fb48413030427f800d0d6a41048c0850506360c540fa979701a208242ab8725073a0a8c3898715055a0b64979855f0b824dec7b4834919da0cc21a4ca7f082243cc0c68fef1fe23f6c52a8349119d10468e291c921ca46fc2928e98855b1c9415686091142180412796230c520dec15c943114960d56a07803a855b2b942e082ad063a3e8c874818d1fe90c7686f901921a20f7c7a942ad94fe367a151c2090e4a0e7406084ff001a1ad4820854730f2248a104c0c109fe003435a904123020c5418d81f52f2e054428280d10dea0afcad286890ac61cc483185c100ca0e540b491730cda082481d87151ef239f2104cf552cde59a477b841081830304104800d052f199436f94650d6a3b0c30d85df063a54944a440c18412199436f9465001a1ad4ad58ec30182177c15182d88183082400681f52b56199436f946501a21ad4761861b28c6177c2ff82970ab2) (ReplayFast.packedGroup 6 0xa5e8b48ff902e64732134c507207508ae7e88ff90cea3fca0d7c1af215107d658b817701a106be8618675217d040e0068d7481ef03dc82e40fd835e03f481181a321a503fe23684ec81fb06740cd901481f73f3c8a140f7831205dc83e40f586f60e72068d2f72311033e0fc8e7081830cac8d940bb8312063c0bb907a80db0c34a35400d80da054406082af018201b40a89561001a0304036815106925a9405d811702225cec35a802101ee03d497a8ef90172157c07e40c180da4514036800d09fe141c06880c10aae03ec38a80cf0dea1abc81d8403055903ee03680d101821c942ab800d0a0e14140a880bb0cd656ac3918e5701f61044300944b17da0e74be495df0c4e043c25d80291a0d03ee006806d01a20304201872501fa0034335806d01a203042ab95ab1cae1c9428284030176141cbcb849f0abe600c16c822b0c5216eca07907102ee446a068c00d09fe141c0a880bb0cd603cc97f816927e65df4203816705da254404492f51a0e12fa060c06d02a219fc28280bb2f2e003420187310ac650dca3290bb001a01b40a885630e6219fca328505286e100c7e940a79212463a036c0bb00da05a405385850ab6029c2c2806d001a19ac37a832b018224d423d976b0c96630a060c297014f01b405d8169014e5a9405d806d225e0b7c1a490990182514c1e4837926b1030600680a706924fdc6a340a7817601b4006840301821c94053806d001a02ec06080d10112059c07f88770cd605a4bbe84070e4a155c20195ab0e46341c34a942f0976651c313863b2e420ddc1cf8f1b0b7a43ec189888681a3003403680bb01821c9420182a31df103063989063057e1afc06086df0e2a0ca2067c6f50d664bd472b40c18cd61bd419581012efa4fcc045c16712a240d2036c06d01161614068408b80da003433586f5011601b48f9408b880603ea036c0bb001a19ac37a81f50e4a1afc15f95a500da11b449a856308f65dac3258061029a0cac31e94770936107420994e501820e5c04588271a0e56ac763984a81170cac42b808b04d20bc47ac40c186da09c41378f5880db07d439290632b4a02ec006844d018211c4344867f0c16054c32384030d7e19acb2080cf072e0f3c0368f090205033e2af80ce8183003420181f50e4a0302226c00d03ea1c9483180bb057e56ac194cef90d1219ac39186a10d4656ac35f86f5131626dc42c84bb2d36189c31d96d110ae458c9ae41f5801a07d414b82d90abe0e74201817a83eb00343988585080607d419444118abe19ac37a95ab30063be4450862910ad08ae33586f52a4a3e2cc258ef910ae02e431380251a3503461a48730819f62f483b40bb801a034405d83490cd61bd43988585045502ee067914501751016b6f818f032e3e9a05dc0cf0b0a11b400680d1017619ac37a832b080a24d42b195a508f65dac325806102a6126c31e9727082610741b8839702da0bc40138f34880b033c14bc5850e61033e00680bb221a0a5c0a880f325fe0974bde80cf2e2a05b212ec66b039e0f2c260848302d9033e00680bb221a0344335829702a2141428387310aae101402892ff01e656ac39181db2f7a244468386a5015e05b401583f905d208c406782532d8a3b944b891da819f0b64067849f04ba18042d28093281e1044266922307c24812208c0cf099a45f212ec25d0636081c6768e22880b4bfc079866b2f3629e425e84bb02da012c0e780b70c4e18ec4a8931d00f656ac16c82032d8a588c57286011da90a5e05d800d052e11ec2024297801a19ac05d910d0dea0cac202862709020a5c95886bf082212dc68381db0dbe479a208c00d0176101414b87252b4a563c83180d1097a073c83244058cd612ec26081cf2b56409c3914297801a02ec39885590aae03448868405096e0a5a202c4810c76189c335979b097a012c0e780b700f61c8c34a86a50d46651cb538405040e0c8a202c2d9073e0ddc75440bb81760034068d5bd080603840684403ab7a19ac26093f70906026a157c46d0b0a157205dc0bb06920abc2c2855a86931c942ad42af8dea003433580bb0457351c07dc4972b5e11ec23488ed07fa12ea05dc0bb0ab21c9407d96e103ae0f2c07ec39d055903ee00680bb0b0a1c942ac822b025a00a407e80fb02f619ac1cf839d0d6a0f2cc0192f50c76346a115c0bb0e4a075c1e583288177003433586f50e621afc05d81512dc2158c0eb86c10e2a189c319903b259102ee39886bf001a19ac37a80bb126a5dac23d864b128245bc86a863d03aa075c27e8369055e1c5401e40bb8e621afc8b780ba841311ec9db40bb8e621afc4a095a5001a19ac37a81d503ae02cc38a83cb018211c4344860b2c82191c1cb80bb0207144c6eb85c281835694ac790631dad02ee0ea80b7009613f42818999007b075402580b302061accb96863c801b00341048585234e44bcb52803d02a201ec23880c12ac20b7cbcb87250222008405d8f1714c5030601e8151001a0824b5287252ac20444b3f8f5b0042030201ec03d069256f4115803da93e00f21a4c00d2d4a08ac068d419012e0084068422b807a0534b718209001a5a943928eeb073a3e1201ec03d001a0824b52912f05be1c94a0c834904560224a1880bd039e42647c28379873a1ea413591628693003410496a528321c948a982a3814e56aa115c03d0692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c640bb818d1f411c6689981811f6519d6b1681d48c9b0b2c1688aa48c173b847cc448b8916060c0c79132891746840bb91548177182c24580bb030641d2305c48b0176422a2fcc5f9226605f484945f982ee062483f45e39d963bb22ead1b52076189431b84948b83063c0bb8ebc8b7b03ccb1082ed02d913f6b9b8f8489c31be439344bf831a3e2224cc32b2e6e0404bec95751c85113624c844d1f2e064c83a444d830205f47bf42a3912a2b9433a8fb103123b6207bc5d501ed0a5e320864306f9040e2fc8210817f182c16385e2801b00340818151017e5d242ad40fb81f644dc87381b32395094e06e945281f721dc0cd81a1223d02fe0068103017e5b7414b80fb2d72523cb1481510cd64b8434a86fd0c4e1b042b1858d2e9a384207dc297017e040c282800d0cd65b74b16947101f62ee44e4890708da2a2426b82a32e9a1c64ba582512fa103ee14b80bf02060034335947101f611c427e88a10546294470840fb852e02fc0818505001a4b84350866b2dba58b40a894710dea03ec2368a8909ae137452882a3089a50e4ba5827d1382081c129898c889b19344dd8718854721ec4e14297801a566416c800d017e5b741e581030a0a4b8434a9471052e11c4ac890a112e10a5e00680bf2dba0f2c081866b2c5a51c407d846d1512135c15181cf2a1a346cb5c839706360a5a198cc391ad10a5e9d6829701de38046d842a390a2299c0ea40fb817e040c00692e10d2a19ac0a8858d0ac61b04313847b0dfa24d205fc00d020602fc2ad81512e9102fe08182a3001a58b405f80fb06621d84a388bb9285255542264331801a02fc4df906281f72cec53980fa8547040c282800d28e202fc5dc81512dc20cc44df84110e361c84151885f28521634b46871925fe523c9f995df04a21eb2198d063017d0a8eacc82d881f75664c6340bf8206054405f855b001a5d2205fc0fb017e040c3b082a3017e040c006947109fa03ecaaa9797066111362ae80fd14fd0cc607e85bc8547003405f8b43013903ee05f8103001a5664b45962d03aa3cfc53940bf82061134282800d28e203ec27e8411092e12fc270872128525e5c05f8169291e20bc4a840bfa85258a4a388719017e20bc68d40fb82061134bcb8507001a51c42e08331275a5ae437e86210e42523c07d89410e3103ee07d82a28b8311c434488a115690cc600683310c42040c390844d2f2e141c282815128e224d4236894109ce54942e0898b0e31170649a84e700e217043cc831b06510cc6081844d0a0e141400694711ad650e4115894128e25e5c38c8169105e0cc4a478950866327ac1988a4a8e3338048b8444d801a1c6431087212b3251c4496844d09fa192ca148a0112a33ed42028f210be22752226c00d2b3251c438c86210e420f2c496810301e605b40118231230205541d085070a0a356423684e7114254944a893ad1b1a03bc168985b089a28d24a8c32928e258b44a88ced1b1b47340c68ff89ab30034a38858d0d1208aa496c00d0e32188439083cb125a192c68dc39d055d24b6081800d2c5a07544a0858d1ac251c49d6860108d51c660818d9f0c56003428384ff0dea363449683cb0e32346c3598e65065124b60818505001a58b4acc81db319e35644964d8d9b3e18ac08184ff0a0e1bd46eb87191b1a1acc185918e9baf040c282800d28e2141c6b5962d2b3207746ac846a9b3f0034acc81030a0a51c438d86a51b3e0d44a92958f2846042c18b807900c656946eb849b0c7607e43c84dd7801a2ad26cfc00d0e4236361e58d1b001a0ca26b5c4712f92180268dc103001a346a6acc0dd128202f423f849a928311b44a04d1b8a0e1bf41ce4bed891e1e0a5dcc47125e52d960d581a720292946ade88510131040e00681031686506424149c9a8e22944b6e49c79cf227244e34b3bab320f2c59d8f3e8d0356f40ea467f8cfe1a0484b467f831219fa5a1c2bf01c2163259dd6dd2d152c5e315850308212b967c7912a956b139c2c64a55a1ce472c0de903694a3241c77c485f869250ac42f49eb918e29fa4dfc58d0aae5c72077cb4301dd26ee45b8856933342b4853498d873e0ca24c5d48f065125c61ce8328922f245c38f45d98bb246924a8d59928e22804c67872100e63c7a4a0c0dd09cd24d62c68d60925b163415f4923879660f448bc7210d4a53aa488c4751b5923b60e79442910f062c0c38f9090ef434c0d391668e7343c40b981711f051c4e1b986f516c91bc649698248bc70df42f18b2e8ddf07bc31e41af86a20ca2068c0d1031206ba115c22b031a0342340c18f216d19fe0ca91a48c172eec2f18bb88bff0f8491642f382c60bcc01643bf97220efc1658fc522f6061434043bf999e0e945c8429d877e0a722e3c50530cd170e8b09021094645722ded4290b7329fc2aed16902ee473227ec47122a6182412a97068917065405d817d224d120e245848302ee420a226c44d248d13368c483e1242112fe5448505092d11ae58b846b01a10f461e8936a893306240bb818d1ef9122e0c484839cc244da240d1cd25360f8493a446b82e608aa226d1ef0b8e48ea208c62132a9100e7988f02879f018c7384379870e0e3c1c88ab480170324005436db26220b21a4c2a710bd0ca6785940523120f9c90842af863a398c8d240fb81a22c5c0cd8f0d01f619d489042a394fe) (ReplayFast.packedGroup 6 0x40ec11580f68547042439786f50dc2087c6d282a3283203da4dac64f1369042601e89bd02112dd635580ec937b13cc39786970dea1b8449e903b04562dd4b2e844c821338842368565137a05446d28dcd0de6192c37c872f0cd61b84b7691e702112f364b2822a9393403cc0f46ab8d3a1aaa179c16105e5164e1258592934305545e648b98c8622e249ac2432079222e351888a91e7195cc28478b8d7a4cf233bc4f10ced161e01389a08a5b4f7c273406987d601a2244c3ab0f150f3e1e781a1035a3afa1e7cf4d033e3b3213cd16b04f23ea2115cc3902d102061d88586807b00f4723808081b34704b5891b8810308ac01e808109e60cac06c84f3007a0344abe93ad1ac908ae01e808109e608acb2e854d0a2508ae01e808109e60cac6ba80d98d2e1cbc49e830706a102066f0803c80db076cbe980f9005900f61e780d9045601b4040803d2b7a122201ec3cf01b2141c282803d0baa3584257c6f31b1a40ea244c53503a902062a880e11d3e1224ad384af0102025a257c50703aa14d429996370d5623cc262862b29d111ae95396b1253d04fe8bb813f210d0f3e11580d91b4a097206cc03d00da120a01ec731045601b437986f9007a13cc2a8872f0dc2626406c85052076410485098bd1d4a3c9206cc6f90df61bccade832b0e5e1b8427985130a060cd40ec871707965b0c1cb989108260bc201ec22b00da00f412e967f01b2075201ec3cf0df21bec379822b00da1cbc370989908d65434859847b1a3a584c33585330a5a00f2235c06d079e0754092975501ed0f3e115806d08da569c74f83cf08da64bc115806d0d0109760a8973a845724d46b0806d045612bc4e4825d0a0a141c2a886f31b1a40ec37190a108d5097639886fb0de61414283855104ba479481d859f099e42843054d9f831a39aa4e4c9351ac212bc4e4822b00da054468dd75508d5272611581512eaa12bc036825d1392346a6c6c6991bed346e379821e9393182c7aa4935895e08ac0a8849708d214142b244af845601b425780ff09c6017c06e81d50a6a03c4299895f2cfe141c81d88f38c5a18dc26244af845623cc28284af0e62145c49a83bf0966127c05b98bd24665ac491d493591e601b411584af0a0a150427981d50a6a2724b1b48f3845611b4b9544af88da1bccb9585070a0a58a42a0825d20750f3e1e784b30e5e1b84b5781d12d6d0f3e0ea8533104e1cba115c44d00db08acade822b00da02240258d1b02a203ccab392ff223a141c2de816d063613cc2a88371072a229c59e85311b6203741df84b5095e4d1405b92d1079e62f46769246845723cc036822b126a58a4bd549358456020cabb88f30aa6363449a80f325fe05b4bf186f7097a356476949359b1a08ac479855100da367c74f89349b3f01b447984f30c4a11eccc686012fc603426c6c8f30aa208acad3806d1b1a14cc4ddc9c71b4108ae479806d1b3e1bcc35f9629275a1bf431086230c4e26ec262822a937713cc29887fd2076144a115c06d1b3e23cc35f86fd0c464eb4b1486f309c626ec81d86e30c0208aa4ddc8f30aa201b46cf93ad2c521afc279851308421bf431089bb0b9e0dac99698bc8123141cab38091082214c42624db1892e35826cfc8f31a36141c2798d8d009a14d459e80911ac1363650081da9acb18946b04d1b80da35d240dc81b01a123ce6d2941900da44746ba44e1905a66046e744cd8b7e133491641018ba61d2a036c06d039e072c04481010aa21cbc37a86e12d5e6264ad5872321665adc1df80bd0c56110445085cf06de03b415143bf81ba386a080c06d0112073c39786e12d5e62646d280bc81cb12f46ac93dc80db01b40a892ff223a1ad418784f301ca054497f911d14020dac2a8831b0d6a559c079867102da167c2ce8e2b2142006c72c8ea512e5039658b8ee90e5d01b60368101065619c49de84bd0d2e04041958671162e13cc28980e52aee3a5428140e5820213cc1958671162e30e403680e50e5e626439188f3077d0406080825d8dc21cba080c4e10d2e01b474b8d1b1ab2040412e872e9ab318cc31584c09a37138474b81cd06d61cbc39887170df6173c8f3859f0d5a1514231844089c3138458bc53503b5138627086978df21cc2270c06d03b6013409280f90a5e2cf4baa816d01060a8a036c06d065619c427096ed0e5d19c639787310dea1b8438b86f90df6479a270c4e308da569c03681db0a6a19c434b869d162e1c8c2704671ab1a01b427984e30c4a539423695a7098e144c205872f2b5622543388ae498731bdca654b439f26064c835406d88da01b47104b3d8dee2cf2036c5651b4a1cbc3988075137a1be437d8827086e14b4aad806d2fc621d2036d7092e0a01b449e4b3d86de26cc3594b3b9eee064c7ff4b379d1658ac81e4ab588f65fdc25d4109889a51dcad081092d0929468e5818d1fed2756b618096939324241ce49bfa552564c92246ab8d561abc81d49bb9fa2064c85443cfa5a230d4a7281f9079d263694c927307be49124c5cb3d166d189636195c6812303cc282854102da40ec0488625093512fe0c484be92e30624805495195de0a1456c4941a32a0f948d0492d9436483492f83e323290cc66b2833090f75f3c2ba85711b290cbe9ab9363065d21de6b185711a95217eade87188c1705dc0c6860b1f3d1e6680c91908e33)) (q (ReplayFast.packedGroup 6 0x1afc00980910c960efc24c94c908990a8601280c107021cbcb1489ad18ce2bdc73a8d6281b71904afd40c18556004a012c0131b9a154c2a880251b22094402580db02d602442128013004a0a9c16c82a101e9009615380251b9a1cc400980c1093e024428b84bd0a6614c421e8bb905523dcc15182692e6e35d2154c4bd087a231c1b642a7804a1cc4a0b8013018254cc0128dcd0e62004c060849f0122145c15484bd0a6610f45dc82a706075fe4708422b886e00b2060c0250122004c21083030455009600980c1004a0d24b51937b01e9009606080130e620094b9b82a929c6368c52842a986d64bf42a183d2804b0304398802529c6368c07fd1cb02ee459a012cd610182004c6e687310aa6154404885171c22037ca0d881505b240341cf802504b250b4c9b86b508820aa44e382a68183004c6e685530aa20244060804b01b636440b5825101fe1096b9b87a90a0a36c207fc01301825a8c48380f4818302446e6873100261094b9b80c108d61ad46ba80ff207614c44e38d3288d7154c97f8d7481835cdc27980c10d6a280458b8c39073903062a9811d07364bfc374836f162e0302212c1d90843004c1ce83c705b10efe33682d885574ab46d2937d0ac90aa629a83bf0c9d0a7e01f8dac817f1294250902c8123004c23696432b5211ec048864b017e5bb4956872f08da1f6205fc6f305b202ae14f82a90c790246210801308da590c04896ed0e5a02acad4847b01c6109425984b508d62ee495685652d6e50a434f8ced0556473424680be884b11b4b2196ed0e5a56a423d84251b9a2ee4a1489eb27e24732235c6e32696177415282dc884b10f433384c48843004c2369643012202ac0ed8303816e0b62048c01301221cb438a82d929a60e72048c01308da590c0718593269602ac24f95a90a2e02444838dcd177250a4a478ced05450a9ea1480d914fe523c151d121239a0a8c8b44091802611b4b2180ab2b523734483801308f60754b9b836b012235d2055c01308da56a4b21852f0a6a053429980ab0de60a9c35995bf060611ec2998420854f1afc2b240ab80260534026897908da590c15396ed0e5a10942b280ab2b163842212c01308da590c29995a908f610864b582d8854f14cc009846d2b52590c23d82d9054e4b92208c1b720550f4644690a8877f368c7b7435986b20efa1e7c1851fb90efe2ff9210869f26845a38aa9034e401a193c3271dde3ac40db8e76864f0c9c76681ab1ce50c9e0ce81a11d05097612082471d160c9c8e7424f88f63472115d3bd0979047e1e78eef1d6206e4771403d859600fa009c03d00263a94c8640ff9cda063477a40d981fe2952055ce9b0aa2145c055965d2b4e3a7c24f94e72852036406885b92b7a33b4a094109abba35d207fcb6518b102ae27993ad2c521afc05587fd0a6212bc28940d181f2544205fc49f0a2e50a4a738fa308d502aeb1486bf09c602fc07f403d8212358406880ab007a004c379811f0aa21afc28282690dfa1b8429886e30c42189c25d90a11b4626fa08fc1511b4a558412e8d1a8213034405580130212047c2828507092e175429895bd138e2ad46d0411f9b9a0426b1498c52a2903460688d6101a202ac00993ad1036154427986bf0a261084012809b1ae9034608f84f30c4a004c055822b01a2539408486008457047c2798625002600f4055822b02d20dac068957d3076368c4c6422b8026120a08fc013015637349d69629103502ae01e801301563584115846d02a21594282888b007a004c127977d080e05a4b10948f27e61d84079802d2b46229c20880891ca6047c46389eb1a3e491a127c22b08da05442b285070a0a00f400980ab049e13647088491069e16eca738ced0ab90d3e6b58c3526950a8e9e69066849f11b400995a71c2108ae009848302a75f8c6ba411f8c025394ac68109849e4d2a055c46d0de602ac0a885652c5209a435f84e301fe14c405fc6fd01ba2c7a055c46d01564eb42368da509da192c241840708465f8c42240abac523a7c6ba401382121a84315872f0e46042405f832b0aa21cbc01e859f0b3a1804350862b0c661ab4a4783350456004c04284cf097614cc83640858d421ab419a832b0aa61544042810b129e047cb598e9f0156257a08fc0410816150421283d117fe209a042c6a1072e58dc08783c92d6e0f44010811e80271a8435683350b3e167430086350b4211042a28013010a133c7dc8972810b0efcad3808509c502fe084872f0b3e16743008da5017e5bb4710817f099e027407bcfb91b3d02fe084872f007a1a8435683350456523c020840b0b3e1674300862b0c6602fc07b86c10aca01d40a881530b4503de6d2859f0b3a1804710817f099e027430540bf8b3e1674300862b0c6654541cb83c901ee1b042b2814d0de202fc4cc40f78b3e16743008e2101ed08ae2cf859d0c0229fc8f44109807a1cbc37089bd09e6042434b822a82131cbc01e82a3137a0d3c37a86e104d2154c08480f7089a60ecade86c313690d3e37a86e104d2154c3388697089a193cade8f04854700f4151872f137a13cc37086f50d2e1cc481d822b0df6113452186f5069e189433294e500e227524dec72f054611c401e975500ea018430486650dea1b8410f8da50d2e1cc437d89d5089a5df4b938bcc85471cbc37086f5054613cc01e81090d2e) (ReplayFast.packedGroup 6 0x21a496a8861120221943c28b3109e2264437b815513660dc42b6861d0c1e11cc23a863d1b3a19bc5de98df07661a621a0c34118322c54bc38c86868307bc1a08995180d0d060f7899515ee5e1c63343098be20c220f7cdcd1bea387436a822903de01b43298341078e5e7c6b084cf0e12218c40b88c91c2632a4469882c899f0f1c13593b526a611ec99b8c2904965f421a0c06d0daa639c39682d931be49044cd899d19522f049d78b35075e1d34bbd8643065e0d141a0834303ce11749d241ef83de0aae6f88c2516465e1c64941ef84521cec70e8d610ca60f1c2678ca918664ebc38484f110c224cc4808e130d86107496894290b660aacb118d5f03de0554c098da08e77133c6b08e1d195230cc5e08b350e760f0416384f10c86218419789330bc250a47094689a522442c28f929484531a241148cea8e7322e4393c835107a4b343c092d512091a669c883f28d1308a41508995199d158e0bb856c845308a441680051926592c567836382ba252a172c2e50d720d8a2adcbb3173a11a60ae8d0a87774b3c3ae436d8d421a62199cb9d27ca31da114c36d105903fe1dd990f170501b607f806d04520f2c15fc1d703b258b4136d5bd089908a603680ff001a37c41e582bf2b4a20b4ad582df221a3294ac78345125a08a42b799051b3908a66528e15177a08bc11441798e7205e2036c0ff001a3424036815d057e5694416826d079a0b7c652958f31be0d1489c426d81fe00342ad898b1be21afc15f95a5105a075c0ec95ab05be0534ade896f0d1238542b1871908d215bc87b8d9d2cf26424c6f914080db055407f800d105a151c6f88d090d9e01b41d083cd194a2ef413694a105ce0d143d788990f42205c1998e1480db03fc0068d091be220b413695ad0b9e26846ce866b2b5601b470a8ca50e4e2ef24d0c4f11a12055423a856f0ada20249c4875d1949266639896dc932f15bc6d0498d8ade337a4c5c0ff001a38724bdcc5507562dfa461d86519450cce1998213309617843414727868a2262312c4751001188e3bd810e80db02dc03699051d3629e207fc6230ab603fc15f872f2c520274708462381fe0afc2ad872f2c52557c43b8a5081ff639c15f87272b4a188c07f93b51c22120c544897b02a20ba44c584bc8c471c9cad286252396188c461818927f654f48604625857e1c9cad2862505be50648c4818d1fa1262e55a950c92d706444e549679a1209b40ae8265074a4e524a0d8691281029e37b80a692bf0e6c05d494f8ca653ea387c3a92cb61c3a4a5ce2d12cd2506c328b6c8bff17fc7f34935a8523412461c72d2e6e29422f1c8c324f50f960d483e482f342247d48179224909a624585f90bc609a207fc72d01fd18964c582d10c49241e8ac8177234922368a881d889d313a44cb426d870e3422064c0c904d91bfe35f86fe90eb2b4493d425d926a09748ee823d241d1d9689381b321b106c60d88765235506a60d4925307d64872423c51f0a3a4372422c7d9225206fc862425d848a097240ac14f255a0f9a357c347067a28a234cc6990d5e1ab44ec43dd80f201d440a43d987ba467c8d483d92325210e485983123e9206e40d83e307c244e240dd13d07d6451a40ac94b2ae106c63b281b087d31434233949c87cf63bc93791a907d6489a0d4c3e907ce48320cfc1a9033e4e020d4d15b0352407a3b2c76520d2433c0d690ca8fb306cc0dc90da87b70f6c8cd91a323151e3e7e183e91db91d960cf819b221d0f761ee927907c249421eec3dd07ce4972378d299034a447a360ceb320091a5eb1680ba8ce31e3ca4a802c8c9f416c88781a3235518d698487648c4b0f0c70f46238e4e4a52305d1a1031a3f8a150c2a1105917fe0c691a48bbb333c6b1800518cd051e09d81468b7703842dd974c828f051c86b45458a8a460c818919321c209b48ba45d5828604dc87e45bba8ee56020d8d1330362438a2dcc4f10b4711d4b0b41efac5607bc99b45938d46142a2b2c18f1cc51576070955e8aa701ccc9145519fb23e541968fbe8a8b151406980c7208515168c180c9206104e609c90e0878b66146bd43bd877a28ec1e28b88877b0ef4cc542bb8c520aea2a0c6cb2b921baa271cd2917b6211c66144d98d6e1baa267c6d50dae324a262c653322a15b2257c38f17ed12660c6919a89235c2c56343e5928246121edc3e507b60f648bb43e5affe0f948bd446b8b2a190441542a1854234320ddd0330376438a21ec0051bcd021eade809b2e9a021c26044259f1a50642fc4421868a1a3a1e7c2151a4e0a146604185a1823fdc0c291ca877f0bbc7b1436d9a1e0a1465542a1854238921a4c3b327ce63a2072d78301c90aae32497b88553010422b844b1ebd0a9e1a2834717c50a8e7258d2d050a331a150c0051951086e0258051097903de1e594e2810b076c1b581d4804b0cf43474013802600942cf859d0082102c0428bb9236a5fe407b83311de103de2ce859f01ed0216012804108161674311859f002611b4071821b2c860a84a0b96ed05b20aac43a977131525cdc0428a7f19f63b3a150c01308da56a401282a1255a1cbc3ec42a1843616742cf872d1f723dc2060cdaf134902461e790b0804b0a84370801305b2620c04880132ff2009437980c105421b8413486bf054619c422642a390861bf2048c0250de6030415086e104d2))) (q (q (ReplayFast.packedGroup 6 0x16bc28886052eae207c480827a8c0b0aac65c45af9b6a3204c208b108a23274c1338e3e89b30574418446988d2381c5db83870fc23272234c19909b211a45d288e704ce2f4a234c3a508d11366ad583a108d22dcc5d282ab85561d72234c38704ca13643f08469190113666da846989e2057444143ff801a162a164cc8b175a0b246ed42678856196c36c859709e215bc23a827b100a200c3ed88230fda12ac25488eb1092149c2958673099217acba09885312a1d4c13380a287274a0c940851f22090b961728e0b2732365c32f8d01193a0ee436b83bb0e210b961728db91a5a09ec404938930d90bee6db828519050b961728ce51a4a34a42bd873d10c2240427884750ac615b40c1842118bd0b961c393991c9d0aae9c7827b8ade11a2138c4f102ba15bc172846883df205c35c86410be20bec13d41ebac6e2102036c1ef055613641e5806d03d6584cad586a304e24d4c2af92ad2dc66412138c82d31be0b641c98395263a2714b13862904e20ffc6e48dc717522c5464384cf8756213a1ffd8df2ed635742678781321619e4419878915ee2e44633987b1ab50e4e416835117ce483490183ff07262ea41d58c8687ff324c1d58bb28727482c28f851d21d6481cb1688590a2107ae41681ef055613641e581eb32361c74acc98df07fe58a46dd8dc91b8e5d8c60c86cf099e0e4a1ffcd5d099e185a0f5c82d03de0aac26c860f03d662741ff8b151b7637246c08dc72ec6306416886cf0caa0e4a1ffc1ef09b20aac416860f03d662749ac89b90df64cc41e592af06a22f9c1ff8df11b3a38546528c2f09e215bc21586b905c61d3c92c43ff83de13640f582ab105a183cc4e83ff1bde324c6128b230a2b1ae4c2943ff905a07bc15584d903d66274307877b26b226e437d933107961afc5f38351255e19b403682db0abe1a8cacd81630a1658b408783ff24d201d4956841d0c0a24b44238e0d218e483a0f5c60f105a16bc307882d03de0aac26c83cb2e2a637c16c8be706a23c4490185152ed60e040f583ab177a2ecc5dd8b5d09e23a1a30bcb911a66356c57b84750b2e5f92307c1ef09b20f2cad541eb994a31dc5b68acf08ea190c42d81eb0f7e616228ad8e31721136641684d91be233dc3078c9289b307bc1558515105a19ac26c86f50c2e342451a8c5511860f34c5c80b70d422b8cc2986b71a0a64140ec86473311230e2f38c55316625ec5bf8699a96e19de34394568c2f0aac41684d900da230c2cb8617194a3724173875d09e21ebc46f94b51aba30bc35b976b1192383a30bc4d90a2a20b44618597192e19442f3869902ba185c17383a3068a1d743d887af0f66208c3d088170e7e19da30bc1ef31721a8c34a806d190e2b3c131880718ce11cca4a86168d33179c32883870d3205743d887af0f66208c41487a1102e1cfc9958acf05ce0e8c1a28677924219dc34148c39c2a328cc208b2e8a2b14546f88cf7192620b4307d8411645145626c85151a1228d466f8651105a179cbab934f106e4cac571451589b213c40ae882d070e230c3078ca51b3a14543ae460f82ba13c43078c7730822c22461c4f11b36230c28ac56f08ea1452307c56f08ea183a441c56f3085183e2b693b92ead16be6dd8dc92ec636046e38ba92eae179c9a7855b906e62aa26cc4d91be233dc0f7838719260b9cad583cd176616bc41644d983de0aac36f84d92b5662e441683a10ab634245bf98b319d60b2c30783ef07022412307cb7f1a121b7c33287bf309e2b8a2adc82d070e1a643d892e30f72156c652834531be0fba2adc82d0dbe19942ad85b396da6104553455b905a0b2cc2783ef068a2b3a26cc1ef05561b7c332806d0ab60f3441684d90dbe19942d983870d3215bc3d888831739156ead581ee89b324cc278855b19d62dfcc5984d88ab71a6430787b30e7e156a499c381070e33ac482d76b199d183e0ae83a504ca61ac9ca87b10c1e11d46ce82cb11e5136627884d90f621efc402986b1a12337c16584751133158c1fb44d98d9e22644018809102e4e24c358d09199e1364bb5489989e21b3c441847512ce15b42b182cb02ba0fdc66787bd2ed6205c26cc89932d213645fa88c91a0922662f085f11269220e66f8d9d074a613c5844877870e1f8617385af868a16ba39dc2e311051a660ae894086670ccc66f42ab9c3a20b40f7869907961cec70c87e105da2cd432189990ca2165c6fa8da108ea5d5c40f890106a661dc15547e1905a179c2cb8df509e230cc4708ca88f0320b42f085e71f72263c740473b83de1a641e598fe8453192411446c58dba08641d59387177d1a660f78d0d1952636c34c8bc1079a26640ae82ab10124e243ae4699905a38749d386c51c3118763d8866511e50aae15589971be916ce4c68cf6899f195c3288bba83df07bc2d984cf132a373a2d9c1ef1c490bfe1a2838f0d720bfa267c1ef1ac50d06432886110d21e1448092d507e6158c3079390855737d46858da08453107436197b883df08a40f782ab072a1ad41a0872f283d0f0e06587e12a750d0611482ab03de0e54bf798df05b22bdc1c8887724390aae1a082aa87270d1c35c97be86830d046e48229068207bc6178d5d0c960f0c1c9976a878764a44a7847b1cbd0e4e598839307861b5438488630f42133c65283af188653bcc6e8119078e075a267c6d50e12) (ReplayFast.packedGroup 6 0x984162834089d33274180c475067a0b8ccbe802510c621843cb89010ac61a1418044d989e215bc3128748899707ec9688e36883319a415e42c9ac6e4bfc03798ce854701bc446403f80da0a8c007803f00aa1c94335871b0d2a658c2c5800d19a50156151806d001e00fc1648cf500aa3362164c2a300da003c01f84cb05921062265c2a300da00fc00780550833334c66a8adb072209ea1b0c38f1a2102c6a8f92bc807f01b400782a301621c94335871b0d2a658c39083a128e256641c383610832132c57e8b931ade039c01f44cbb0821f8454f441998da2d9c6358ac70bce1ce21b0c15d0c0608541b087b1264e20e2058c419016201b400782a30de6132c325847b2bc660d4ade8a8d301e4c241fe86312a25132e03682a3001e1064265838716a2085413182d11afa5fec32598350b5e02543a144cb850a31ca20cc06d0546003c20c828508d6132c32595e3306a56f4546980f0cce2162265cc990d96194cbac826315e9106620c800e88d70e1c2b88e4e8833127c10a865309d22c9c4c18981070e0ea4131864305a224fc39380192aa60fbc1f9867d019a091c22d834d82865fb2164c64b08f6135caf198352b7a18d4546426987166492133d6a50b11056e6ba96211c210156379864b2866578cc1a840b08320104ade8a8d301e18c4809400f854601b4007815b0e4a5664a388a3504ce338467e8b8518b6196c21584750ade1b642788219177e20943ee87f1095201542934267801a1c942c5415b801e056c677815b001e33d4007815b19d213c42b8865327c621844808cdb08ea15b42b18cf103061084629415b801e0a8c0ad8ce11a4e33f432f86d50af6085438488611202334cbb5838108ea13c42b1842118b5056e151800f04ce11d432a82c92ed60e040ad8d2b1a0615bc278826915de0b449958835107a240496a856318c20fda134c5e10be250a468c415b8caa003c2ba86410e122194414815b19fe09a400c8ae084d317842f8942919f1056e00786410aea195438488611202219441493c505465dac1c084750de60664278856d0ac605540ad8181069a0e5c1348421158a09d462b4269ab462324351826884eb190c35b85f104ea11aa1a6c6410caa1c2443492d510c61fb443288290f0a5dac1c0892b124e0e5c57582f90c860b4400c827f07e60fdc33e845b04820ebc1a6939709964e9429444138f7a200c44c42c999b211d432a85750c821c244308901199a13c416481830ad90b2632085750caa1c24430890108ea13c42b18cd50842313a13dcadb189e1d341a28c4e84cf339c66e865319c64f8c43492d519925dac1c08add05a221fc628400f854601b400787252b3209ec133841328e20b246df44139b0e099e39294712b320664209815d04ce13646ee98411631099e4878c8504ce322226cc4d910622e9c46c826689b316b41338dc088271c94a3895991732362463a84d91b0909ee39294712b325794b1496b90c4218fc1c087210742162c0068d3702ba0e241b087b10f66625439f827b1bf90e26131826515550d8e57f8005158d0bee32f860e84e30e24138400f801e0f3c1c382fb0cbe104a17dcd93161a0ea41b1400f8a060bec3a782850caa057423a8951001e09ec64f474f8caa38245a8815d08ea003c13d4677985a23a46fd45038ca619dc281860f82ba11d42ba860e8d2f554433e809508e6522a281cb071b2a098c28146778ca613a627493e28c0b1b2c36b8c9a81ff03fc0bb9964882711d42ba815d0c090b96393932a84e31b3c13842a380da0b94151867719e6104c66b467785460b9403686772ff6335a33bc2a31a5a2e24151806d05ca33cc6808677146a335ca198d171122349233bc5710cc21b5433383b332e221949938cd7301e027c1af8aec85470b9403682a30cee5fec6a39599079a56acbfd80b70d2e137426d858510811a5ec4c86a30d2a0f34ad580b7097a3be442c850a8cef19dc1c3874e8cef0a8c172806d082661346bb800d0cee0e1c3c084dd09b62104059950d073a1a5c0e791d6908319ac42880990cea173cb63816d01e60fa23c0c2a305ca1e040364697a3363f7c459817314ce453a33bc4130e661e0434b84b32a1a186c33b940f073a101234bc39d10821a5c0ea48418aba503c16c84048f03104c6bb800d0b111d3e6f48bb1191e1f846f246758cea1132387d93912d6176233bd4ff12f10a8e03682a305c911a6acb849710b250ba1e2cced1c5d005e25e801703a90a8e23497fb078a0a8a339c1db2c5a4fd2271c571193911a6151846904ca057433084e32a865d62281c6cb2eb1104e33586f509ae6124489942f043602ccb78840b0826216402086df2b56073c2c485030a0a0bc44af46418d961b5467f46178ca2179c2e585c90426109c48f460f870e181697c99970e1d07ae23a84f132762184480856d0ac605540be8181211a07ac7d64291977e0a44a6745afb0d62f72234cb73000a2f6a172c2e508d234046728d250caa13c42b784750b5e2e241e698992b561b2451a8d2903bb10acbab881f104a24043ee87f10ada12ac2958155013e04640ee45af9a4a34a462f83450b5e28d433b86c48b5f0d141d582cb0b5e3e041f745af8dbe19941d587bf309e2bb2234c4691b66380c13d880927121d7465f4511870e61aa234c469079a56ac2888e07193a610459445118332)) (q (ReplayFast.packedGroup 6 0x61c10b84cb08f215c4254915b03023faa265c2d906a20d2440d856b1259111e14986670dee033c04384470353061c0d484c988f215c4b2084c9071e0e4459c84aa89930b6490e80e7153d06a610b82d906a20eccb2084ab069206a42028571058a0b2c59244ab871e0e4455f8abd0913236c1be44478526199c37b80cf010e167c1c086f90df618f42398187042e111c23c857109e21224254c3af16cd1226386886110d2240496a8563153e039c1f94479954a2ed45b5978716b5111e10b859f0dee19841d998e910ca218c9e29327102e11dc025809f015e5ad4223835f0b12155c2ac807b0852588427f85050e32588c2b8837d164a653c5934349b1d221a496a83b306920fcc28182cb042a0d1c55e4477810a19cc0e68674888f1bdc2cf96b50b125454214c44d06d64fd20c3c2d906a22f64bf580699f8206348bb406780ce01a47e681872401104eade974d2f56005c2c7424f8c96135caf1983310b256f454640cf8cce192c26b980f260a56f4ad74011807e01b406783410796584cad586c906f60a4c16c940f00222f6c5eb8b7317a62ec455798530d6e2f2ca198b968023104c008824f197e0d141d582192406508c8f5424f8cba179c0758ad7117220dc638934f09ae4f0c12740eb8bce0d141d5869880230be46ff8e3b168a32e400686570722190c13083450756077490192131e32489c91487bf0f7a0c4ca1183150a3e187c3d0881723a647ac851892108f211dc46980eb0021104e6618b4f042a38fc1d58643091215a491441dd868a07721bdc341019e00fc1a897c306f60e7c149940f05b22d8c1c7920086f70f2cbe1835105120e7ca0782d9240648041d5838f17dd0d0601f80cf05221ca414982d9281e49141a085ad2fd20ebc27143418e520a4ca0782d9248a0d041bd8b7317ae2abc5ed83d1872239d21bdc21731d221a496a85711c0e3274594839110fd0d06a0782d90e52331c7248bdf16a6392c1a283912932484491087bf062a0dac3c283d1012a6582149c3c7016e4d4c956888c852300fc1488351042e1ca4be182931c0e30ac64e86b9071e0b8c1d7925724c60dac1e3914d176e63a41a4886302e25422149c3512f8615c49394291989a0e3c1a88e4b189a0d1c394839f24ad085e36a860483bb0eac1f740f584320eac171833d2f49033e01f80f503ba0f2cad5837b019e26244c38d971bfe380c59486550d9a179c1c882d10c864cac41b934f102e172c2e48c9d042e10a41a295870d06079c0f2963a819f0f2cad586b509e2033c6d98e3b08ea15bc215865b1bca0a44336826b0abe0a4c1a0429185b2503c91b823ba3020a42067c3cb2b560dec27886cf05da00342098651088e19b4135877b0abe05540b1823b0bce19444ad8b112656362c41b934f0d8e172410984271a760ae487d80ce888f179c1e595ab05b2503c223856f0856490cace9236888f179c5d28b11117220dc9a799191901104e3678dad12222d142b7865507220b443218ddf1ae6104c9ac8cb911920d1471483c50d6e57ea209cb4505a20b645e9921d1e46098446483c5100d0dee35a8e07042a36d471f8b4f001a15bc21583911bd235ec1489283119218041e292a285234e4c22341dd81ea00fc1bd81dc847711d42b78293100a15b20eec0f5007e0f2cad581dd176e381c6ff8e0318564f6464e41dd879656ac278823b03ba36cc6228bd71c7611d42b78347052215b40aa8d2305c21b1465f42918856198c2b78475100a20243ed882325aa12ac1488bbf051a0d820eec6cf09e20f2cad58b3f095211d42b781dd08ea2f4c61f8ddf05960d1c1c784130f9e205c0f799691c521784a148d72895330545d28dad27b2320211dc4f12b56312410a8db517b6274c4eb8e3f071e2cfc23a856f047615b40aa8d2305c2330cbe186c4847710ac36c856f08ea13c4402880310121f6c41187ed25aa0a4425488eb177e21242938e45099208ec9d2437b873e4d6207ac03f01ea13a41bd82ed2f62055470584f11b7215bc23a856d1006205c402882916a6392432a8d7f198e392c469932b099638da1bdcc4d1c1636e42b7847509e2277c1e3826b1afe0e7c1bd944502aa331c34e82f30ada1b7420a880310e238da274c03f01ea1ca427485a31c062ca42948865105200642f08d551b8650a46fc85f11c0d168e17697b102aa4e6427885a3078e4e6494c83af190113a69cc86031b2e13a461546038e5213c49cc860308ea23f443089010ac60d44be191988c071b542788c151b1634ec6d9991310ca218c9e288171b6a65a40f785e12852369a07ac72901e9132e2f094291bd903d607a8e0b17be37b42658b5286832014cb740f5a73203d46cb8bb71c0611d41d982cb193a1b5c59482d90c86180a07ac4f1068211d4a0782d90c1e2f5c5578643072223f49108f2710c221a4415890125aa097c2b6856302aa0fcc1d080f48c1f13c436a8341281e11d41d9997110c221a448092d50ada158c0c183f28c073c9c96144e9871e13a21a0c341162116be1d5865d29710a4621582908b5b0b64916429388561f6c41184ab05262efa265c3911b7211d46bf84cb100a1e14cc18e3725a207ec4378e48899713c46dc856f1afe0b141c884750ada158c0c08cc707560fcc3df87853306132c13f4529a73265f464e450387664dba1a0c39109e264d45d293e30766) (q (ReplayFast.packedGroup 6 0xade28982a3002630ba151c6bf2ed65904866429190ba1cc2111c3471059024e27989dd0a19005e1bd8223002e024c01f4279868a2f9213ad28f0a424422133c2a7182509561a8918a842f076485982168447005c036872506f505d6af682550c921bba049c3cb307a1c8434a860680e70cf41a38c8c802f0a44039809308725ae46a4806d00aa005c039809302ea1c0a07ac6db0cba03d20e9c46b19a906be6948b4f042a2f6c6618da91c7d06a635c833e802301b401f801107961c94b6e413f89d2120a067c51d0a4a441a049c03f002201cc0678381275a04fcb148093035206bc0f58d3703a630220d7c2d1328606bc23a85750446354c6a688e91809088e101817d03023e442658fd0835f06bc36a84f1322621944318d351a7230049e281ee83532bc42ba81a8840713c426240939606024c2788d6d0b2a080c10a8c471f4a1b3c35c94271981080e6be88e91819074e1808c6c83532bc455b8301158d04fe0088073007e0e0406781a9027d06be6ca8c1111d2363a0d4c1a9275a5ed40d784750cbe15d4cb5886510c621849e288291202074c9ef869d0406307c60d8c1d04ea305a101d7b5040613c4a518dc1061236f2101c56d0ac605541a497b1175a2ebc0f78baa83a75ed4cb5886510524f1432f84751a7a351469f82751a8506be6c38d89181e360c1a3868c83534eb41be9545160a2c7455c865f0aea0d1c2a085f1163504fe008807307024eb409f8b20830f128c1e1413faa5637ac6118dc51bb2324436784f13059024e70286771c1101ce036803f0022033c0398093027e05d61a88175078e511434e97472f563e142658f5707b505d60ba976b2d023e14bf18267283105d616c81552f56101426e831c827f0044039806d019e00fc0498187078e511434e86b12e8e4b24bd58d490c4e2be47c282f325fe58849c9840900de1e0c2c44093b1120b64111848b06a207ac0d78203059648048bb8175227101ce13c803f019e01cc13583c70352074c15195bd2e6e5f8ca0c8419080601bca9788a125fe10fc049905f027e11e2151c03f019e09e403981a903a60f1c15196c5099601a40d7892c854722549b98447035e3e320e9c3c70ef60a8cade81d32c6e04b495690768547113426584c8835300fc067827900e60f1c0d482b72b7a0a8ca0c42b7807e033c13c807303520f1c15b96c50586055423b81eb125911de1688477075e12ac19e911488ef2b2456684d915a90ade21483df08ed07ae2ba85711b2506a616183c70ef609ac6af8351035256f415e82b703a64c8c03a812c83530da41f583df225206047d6407380221bec01f82d9035207ac1b584db2b7a5eacbf1941900e601bca9792ff087e024c82f902522f645fc1d984a317460d1c5ac44db807e0dac16c82c9112907ae0d482d9007e132483b95bd0a0506a601f84db02aa0dac26e81a907660b145868b250aea07aa0d4c203035216e45d044dd85963c743268f21040611d43a484f11001136e01f838109b6085427195bd06a213742498503ac6e0212274c09b2906027226ec6cb09b9138e365835106d213761f58347068a0d245aa44db8ec60b441658f1d04060c0454d41af835e21ea039d467092a11fc9898073012d132e16c92ad0c451326264818d02ee3e62264d12303023e9a1b4c369031a05dc7cd436986d24492249c493031205dc83c4493a24a05f48444479966e40948439187008600cc22d97ed094a24b221fd1770312427a209c3eb07c2124a13cc03f0022033c37c8413030e0dc41b5816302c25fac1a886fb08f209e4ade97372fc6506420c82b700de2284b1592c125fe417c3cc8fa522d509e6bf58351088e58dcb4092ff2c4201dc03a8061255a2054338802b2b6e10fc3049429042224b4255827907c606347e04279a2ee211c13c8b2a89573f540c6918c88f301b401f80cf08265eac23c92ff2c4201dc03784e70b1112a660688e91ad911e6bf5847786a2111eb0a8189031a3e0a0c3d7eb06a20b645ec8187283245dc037818925fe427a209c223078e609c10b436983023ea2111d7eb06a20b645ec90f4840715c42ba8b9a835f15d415340cf802200fc03680170d6a0e5417697472fde521416c80cf3236541ca6b96b9039e32f419284dd0652207438740cf80da00fc0088017019e0bb41ca86b52e8e52144f9816102c606bcb8a961b1f0a073c1ba827d197a2c7c08684db0b0a4e4c4e0802d0886088c10181f8835f00fc00883952fde0b6417686b52e8e521419281af080a0d7c1658293858a2c6a0d7c3e5103a3e32067c3952fde2f6416c82ed0d6a5d1ca428404802f01b4008803f002e033c14982d9035d0d7e2b881a8819f01b401f8011002e033a18ec0e715f9033e036803f00220a4c16c831d019d093e1628b24819f1bdc0678e11010e199c20940cf819e093a18ec36b06a2133210bc1d72c6e11320d4c64d1769005e18e824f0dee1b9400b81a92b7a5d34bd5809d290a35640ea806f0d3a57020d4c01705260c7412781a8802f0a4c18e824f042e56f4ba697ab002e162210bc187042e2a7c5ab8b672f0e2e4a10bc9a3042e0b641a883b331d2219423b9327013e0d7c57a8571125a0dac38c431d8cce1bdc06780870526111c3148369030e132410b83b32c824ac42558349063a5a047c24369888e0a4c33386f7019e021c1c0836906e2) (ReplayFast.packedGroup 6 0x85a07bc2b5039e0734033801703320644c54947101ee0b641cb8379067d064615a82792d02073c0e6806709c202140c84279856a073408b8067002e13ccb1497ab02fe061628b962125fe14f429f807702661b8c220932115060fe493887cb24c9049e033811704f23842048c185024e024210bc06715060c220c8c2170652049c0c84217950649ca08bc39f022d05fe5418090822f085c08b8067002e0f0c166817e842f019c33f419186125cdc048c0912331045e0c881170dd2019c2664117802e019c1e181910736120c08b96210b15045eb1b82170d4a5ec4b1b8117056e07521e1c39f1582019c5419256867f442c82c925724424a54064826723f6129c3a5928686134fe48cc42b580ce2a0c8cc817722990646033832882ff5a04b1b92d9022d048e0c885d8822f58dc08b817f2a2a048caf982b50a7906464438fb70322425a180c57519c10bce117823100ea372a164d0a90312462215bc54f10ba14f42c782b58dc61dc2153c69b0d521a8c35684f330dd09e62749629022b045c08a806f2df10976179896884570e3cc6c417fac6e5a040ea41359e42085208ec21b045612f205fc4972fee56f4c0740938d2a1a6c29f407380e609e460f40678126047403382ad017658dc3404067817e161400b811d00ce04d4b1b82172cda075c0ea853d0d3e1b8c06e846109661ca476084ad0ee2139c37d849b056a275209ac0bf0b0a0474033844d01c217e4226835109265fac2ba8267311e027208ec0670e5e02fc03380170b0a047409a96372d024bfc29e84f3331e1ca428596412e8e1ff209ac0bf023a5f8c7c2411d817e161400b8067023a04d4b1b968125fe03cc10b966d0a7a13cc03b998f0dc64e4c394850b1d82110437d80850962644209ac017026a3e3405f858500ce0e7c70b8351088e5fac2ba8267311e0ada09ad7e3017d039632597aa817f024c03380170b12153ca8a8555017e3e142268f8d026a4dc422387290df204741cb82d906de049c05b80e4826b005c2c480bf0a9e545409a844d06923e1209ac0170b12153c05f83512a2a0c22081c53127b902fe00b85890a9e545403380bf2e6e02ecbfc941b0e520b6408e817f0c9656f423f80ab03b102fe00b85890a9e545408180bf06a2124a05fc0bf002e16242a7951502060fac83b410386a209740e78403039a02fc18082a7002e16242a795150592590409a851703325eaca0c81032e8e154ccba909512e258cc84d80450b4e3f3422d943b107d0a9e1a4825d802e16242a7951520be02fe19f825d06a2005c2c4854f2a2a17e424980bf0d01049e13385752fd502fe09381d12aca12f405f826784ce0a9c8af425d867e0c041e18351002e07340e78fbb0806097215bc073180509762c4854f2a2a04d4b2097ab2832040cba38553056e0974cba90952c664c2c02e87e90b4e46dc26943c3867e0d261b58396867f609c19f835107b50cfe18086f9002e5f4c2c4833f2b7a076a19fc1272e9e14bc59e98608603019c39442c9831e062483742b7806600d484240bf817e4402107c083012e5eacbb58da48207040c10780710046025a151c5d31141088e118822f004601c405e421790ba048a0a3c145028d0506b1e8cb0815f02bc90d40b3875e1b5c9d59602815f49448839053019247e2049c72f00cf019c0a087251832050400b80930dc21bd427986bf015e58dc29f9621231e0754ade9652815f005c37a86e12c2613cc35f8903136e144c1cb82a280cf005c37080932c265bb4c5481410e4a02bc09180b3039a073cad69625072e56b411886e102460d447c28083067e52ac039934300ce2ea2059c35100e6124a057c1410e4a005c37080932c265bb437a84f30d7e0cd405781cd173e14fc19596472ca502be35f801709e61b8437a82172c6e5adc29f81d5231e22b405780b30966471cb29421789e60d4448180bb0926004c1a382148283005c37080932c2619acb76839b0e62050409180bb039e603c6a34141802e024c370961307365bb41489637039a02ea083c5e70be22f12049c1410126041c3928c18820f024c0a08c208127050400b86e10dea13cc04986bf042e58dcb5b853f231e041c2329670842f024c35f8725002e13cc0a086e10dea085c1e5850f136e0ada10bc0930d7e005c37084f30e46085c31583008127005c27986e1052258dc398854f3136024c2c4850d2b5610ec1f481cd091e11320a0c223002e1b84164812302821c94c54835100e6111cb9b98df087d088e00b86e10592048c0a083510e4a088a164c141002e1b8437a84f30d7e0b24b1b853f2c42463c0ea90b32ca50b260a086bf002e13cc39286e1065624f4164871306031b8419a86f50e4618845cf8b3d25910b261a882238446124a10bc0170dc2085a0a0c39f002e1b841648349039a1c8c31881cb2c6e0134398830106ee0bcc1fc83c3028216141a8838f08a201cc9299049094a362a0a0c3c31f0a145c2c4855d091e05021e1c54f26b505061a8838f07b201cc0a087cb24950c0616483492c6e005c093830086930b24b1b83490796257a1bdd00102e2406a1a4c0170dc20764859844c8593005c370829105920f2c1cd838f02460d4403997f4867f1b8427d853e8247045c08a951502450b261a8801731521b840eb82c903b663548598309912a4fd41ef844686030e6c0b680831f09))))) (q (q (q (ReplayFast.packedGroup 6 0x644c4328863278a11941ca8a9906fa07bc5564465970222f45c343d5a78a214c46943bda866135c23d87d5098232f4984862d0c6216b4bfb4107820e19145e785f117a10206040835b036e00fa1c5c15d13a1041e5e48107178d06de2a7988e810350cc26b847b093e06dc1318081179628245eb83bd071661245ed8d1d2d3a109c24b840b2b9e204c3f592e308ca4aecc388bd2810306dc1ad84d7041258a4bb580950e4a0e0416c83d5091a282c5ec808102be05a489e448d8eda0cd450343bd86b628245eb8bdf02be194c1de838b283a1ed471686d32c2106de0db8067155d06deb4e984913c22ac455796890ed906760ce90931ffe06dc83a419d891a40140ce907e891b06ac0d08ffc890f123424384da8a43148428f926a8c6b0934bed42a98af20aa20dcc5790ae229aa0dad299235e069c88941b1836206d40dc46339b3215d42b88579149d18ae35a95348663165435d83308c4734a45c4862318bd0a6612f86310c764cfc14c46258da253b2311c0eb1469187e6a2828518c50d8e1b18ada8c27039c789831c8c1f0a14569460985962a8a257c1df095d181e0ef8387317518169cd963c8c074bac47b9506872705640ae8a2e84eb0224b9440cf8726033c13a45ff86da45522f2cdb305962e922eec4f33135176668c8285196905d6bcb834e808301040ba41038082040a048c0410121175602094408b93010474645bb808216ea2e0c04116e902ae02080aa8b7301044ea45ad8082404a2d3c0412b81168e02091e68b430104aea459f8082463a2cec041116d07c602081f083ef01040fb4587808224622b4c04112791506020888a81db0104076421f8082087a29fc041299114c6020986e8a5b01042c3452980825c9a293c04126610ace02082b28a030104280431980820c62292c0411211144e02096c28a070104b5a41138082044a27ec0412c6113ee02094e889db0104adf44e38082544a270c0412b011376020885689b7010431e44d980821aca269cafd2f662b1a265c451144d131610a874914a5048e35a82ed02450fee1fd843089873cbcb6744bf947a0a1451642a98ae638120c9c691055105ee0bd950d032503deb1380f689731bac4ed86ec81175df404544b798da001466944b199ca2e9443b8c80895754c4a25449d875a2482232c6cd08c911fe0ac8de288db1b04c0b41c3875a070a21ecc8b087a33ba232c651322d11461a2821488234bbc87d916286db1d940d081a7219106e60d8836d108a41a486541b5835a21120cfc411033e06e40d681c1202d067e208819f226606d4819441188a21194208912888cb06840d5901c88a3067c8d5440daa1a0d3c0979675026102fe26b80be840715c410143dd84b60f721efc3ab2971079e2c281e686db06843ec404f8cae013a19ac385127d0cc636e89ce865724544a942a98db21fba0f3c46d0a59030632489b080a713f405d404f874a4ca2020c04f008211fa027c04f2cce014c778404f809e014e0208ea4809f599c4b940418d421ab4198804f00a20f7c20680410b0a0cd48d3832b1de612740f3969101810106353836d07be0144027804d093a11941548053008200dc7b58ead1d563d7a206c3310082102c8da840d0b3a167c4a2893b0bca24da206c04b00a23954020840b236a0f7c7428759125d0cc6353859d0b3e10346c686010662161425543318082102c8da83310b3e167430091e8881b12c42068585096d079e0f380411ec242ac79c440d8962167c2d0840d1a0e153c228440dacce010420591b5081a3bc4198c59f0b3a0cc46b386451add1036b3384b108a2153c0f386330c5612ec020840b1ea246d42ce859f081a3d9c7b283311aa215bc69b440d808216742cf84b906623d7c7b683fb2daa1f8c20644b7896e643225cc0410b3a167c2698d671ade1f9432287c909863d7a228c0410816114225bc59d0b3e0f12258c59f0b3a180435384ab86da11948f4447f80a2013435086ad066a1d04698897680f301e4ca0447981c611b40b544778bca23fa232c59d0b3e37442ce859f1ba90306020840b0b3a167c78080c088a346d46a3444180ca017c276443b81ca4b2221bc0f931f5106600e8061022110262e08eb103063b7a201d75b10590fa63c78faa87bf019461e43dbabba0c8a1ecc95116a10f0e2ee882c86f7347cc3e433fb326459413943099da205dc77a411589d25dac08a42f38d4a1aaa15bc7610cfd0ad61b482a78d5e28341a28a1684f30b64194426f8aca17fa10bd77d045908467ba8b3a83270dec8144147897e423c0c98fae8273051c2ea81392325083e07998fa8323004c006418593ce27ec4f2800513ed05fe10a8a271522001451b412789d202ea091c96106fd03de6b881630059029e36595ef0dd9024628380a6802f0d4400b40678c9660d200bc0f700ce005c04882cd2d0235d408bd7e30b1903de0338127090502460338091056a03dcb40811702fe5cdcbf199091506637c9084117822e019c00b81cd0692048cbd5820f0126507a07bc2b500ce005c04881172c525eac0bf84f30de658dcb1092ff01e6184c29e853f00ea018421b86a50d4203dcbde81db320a05b401684b9096e0bcc137863d03f2191c10840f780de01dcb1481cf06921bfc2768cbc8123019c00b80f729c606440c280912e6e13320c2d637054e06120c8c1d72c6e) (ReplayFast.packedGroup 6 0x37340588a5b01eb0f2c00b817500d902c60c38ceb1b9a06dc5d48b15058a0e440ef8df301620e5460c40b1990e01ac6e781df162a0e440db8ba9058a09841d8833d01ea0fb46e3882d01621ef20dcc38d27fe4fb4451406b8372296c00b818719d60bb435a806b0372296c0db8ba90cc2258c0368dcd190e0e5436b83c10e22218448081c7135e1b8c0aa83250a4a55b4277934b0ada11d46c041c780d606dc5d48c870782198436b871110ca4c9c6e383df162901ae0c38ceb0372296c03680171b9a0bb41ca85751b022c540db8ba90cc20b141c881c711960c7c192806b138a03c4b7d82572a35071e0db8ba9058a0984643976303f655b4140934b0efe371c3c483de837337242bc81b71752077cbbd8391162906de0db81c7190e005c52d81df0372373c1c0882d172a10820e3c1b7002e296c60c8c87067a0e3c0ef8254837306dc00b8a5b03be061c67583c9036e3064643833d075a53d20dbcdcd030e33acc4e8b2c830f061c6e78c871b920eecbd94187990e061c52d8403307d061e6438dc9105a01b4c548877175105d637089a8827f0e5400b412b8c860b44016c785105200b207ed887002d027e16882cb153e03f4581809f025604fc0adc7252b3104fe1688af682570b44580409f85a2027c07e8b0305962a7ca1682d101fa2c0c57b87251601027e04e82d113d215cc2788ac702360eb457f809f15b60b9c087c15f17e2127204fc2d101fa2c0c57f8af3158e0d1404e89e90ae613c436e811b075a0b2c54f866d0dea0b5416982c304d60f2499682b9013e543410983370f461e943d388230ed21fc442a85cb038e072429588d315f6078421388cf06fa1b7c30d81731fd216c420b96af0a4e0acc24240fd85a203f456d83a9070e0e2c56340fd85a22c041688ac709a621a496a80fd10c6205c57f88d311120df207ec017156e27a41c7833d2ebd039e168810f09e2039c578857b11fa218448084750ada055428b870701fa0ef41a0410f85a2039c28b8adb021e003c4f4410f85a2039c57888fd10c20e1c1d492cd02ae528456340fd85a227a40738af111fa219c3b488630f421c1c0ef8ac729ee578455b815505da51f41ca8b0081cf0b441658a9f058611ac56d935313d205640ef849081cb0d1c88a40bf870a0cd4168978f290d027604e8d571aa61b2c6a880bf148257e457a40bf9aaa35446a9809d1aae005c01f83952fde2e3cbce96411a9902766aa8d4b013a1c945208c65075a2bd405f8b8f28e2354c6a7884f1aa102fe6a58d550e4a02fc6668af518ca62741e48c050e3a354c6a786b930a6354205fcc6515ea354cc208d5081630eb439d409d9aa635546a88017016233341e5989d072a02745c7864d05b2484c1d58c6481633544632984115e902761c88af481371d5c03e408d83720aa4548408b875e2792013c6bf004e1c0404583950dfa58a40ad80e5027d022e2a7803f004e58a4a12855902d2022cba695bd2ff2026c04e80210aa604ac0fa80fd148d022e2a7803f02d2009c7084055868e029a016c8e503f61e2a013c7250b0a1bcc2a7802d004e01541de80b10c9602fc31987190bf2217c28297f70a7e022c5488a95011a27cc4fd847f05a244fa045c54f0aae1614392802d004e01541de80b10c9602fc31985f90a0a1254989847310be022c10a808d08d627cc51b40b18a8e29342b887190bf2122c28284e913e60c6cc538a4703a665fc522408d8a9e1c94016802700aa0ef436784f10b0a1bcc2ab85590a8e192c05f976b0c6617e428282f3021e43bc24a802909c611cc0468a59143209c495e8a3d109a21541bf890125aa0e842b19516811b1b3c2a3808b098a02c450a408b8b0a080c0bb9987206646f48d8818680ab009c39286bf0a9e01540b4808b2e6e039421d97ab2832586ca4780bf2a5e18cc496408b8a9e1614392802700aa00b42ac808b036e18cc2b880bf1499022e9f981691112586c1ca97150c42192c7c283a101e6022c3198a4d0c16291c52488db1489015600b80551112586c1ca97150c960394bf783a105b210145ec81350ae2182c18e80e70911009e01687250d7e153c0f580270876023400b839500a902360728a6d14d605a404687612c3640e4bd589ef142210744748a68804f00b439285590a9e0ef45368a6b14e205d4527863305f617e42458a310a0a1bec01341758a9e05d20f5c02d0e4a16142ac854f041207ac2268505092e0ef452040278d7e27cc4f78a11021e23a401397b914d10ef600b89f300a908262a38f8d036e141424b8d531aa229046ab997f00aa22246a641eb8e4a16142a78209002e0154b0d83952e2a0f1c3108627039e0b6426084050c9a07ac5ec4209805a1c942a7863302eb02fc520402d8e4a15642a78199005a18cc2bc8573017e355a016c1990d7e00b4ade817502d25cdc3b080e508760dac212961b2a5e24b20bac19902ea17e2016c1990e323e340db8169080e4fccbbe94f102160e54016860b011207be0cb818f302906de38c92ff1f1902fe2a784d7041256f41de4081a87e06dc0f7808117ae50cc5e58bdb017e1adc2f8840b0b520f545b94081810250ccaf18725081612345c284651715123632584d70412586cade8017077907be0f78725155d07be04094330e525dacaf1840b15562ac4552857103dd11965be857108c907be55286d509e2)) (q (ReplayFast.packedGroup 6 0x1322139c19900960134139433f81da0c8218ec1a720550c1e030805f003a006c025804d00c601940b38f3f15750bde036820285b716140e342c390664d5214ac89f117e0b1447141e78b16017c01382950dfa09f40f3429987920a6214ac06100ca0a5214cc86d15f2149a14acb490ac10a4e16588dc80334e0c4198018850325fc2f3898482df01340258051097a21f41a7801d00360d6c0b7407980a2012c03c923684f3153c0e34273a7e60d3a0fbd59b292e143429d86c30ff905e6c66929482eb1c94a384079a08a128c91e401183ee061c228804f04e609e4206807908f6192c33589130dea136ca3b839700221afc33586f52dda1b840ba85a3060e0c3c0bc427980f2013c13c866b285e1c9414095e284f307dc6e44273884a01e6008807903ee061c33586f52dda62a437098c1074208541a28279071209cc9bf427983ee19acc608cd284e70d14af4838315562c6c55e83b716821ad427d84f304f101e60fb80792b320c7203cc04f058607dc3928079063902de1498bac80f30f3405b8e7d00f26422127c24f176907de0278011282e1c94c5482d90cd61b84b7681f70dea637c03586bf010e101426486fb0b45086e444801683ef013c0fb86e10d2a658c03641f7830e07dc335804f0c961bd423d84db05b64b84b5798b90e4a0e8413982950722086a14ad84116fd09ceb5783a1009e4b8439298b90cd60b6c0fb86f5030e2a9c325847b09b6086c1c38ae2843703ac1658657068a097c3f083ef146a1efc993882905320a542638213295e18320fbc04f0cd6244c32586f508f6136ca3b80671059061e20b821b009e061c3928c66830f013c00b82f70d6a07dc325866b122611ec37a81872a62512c96486b50c9616e41ca8313062a126cb8285cf0899061e0278017030e0bdc35a81f70cd6192c37a847b09b6244ca3b8425072a56bc24d8e3909aa216453c999304e60cfc0158111084601d4be04425809e192cac180168783135c23442f7809e192caf2818700d907de0c3804f28e21c9403641878cd6013c32586f508f6136c65d804f0cd6244c37a81870c9616e20c3c04f282e1c9433598c103ee061c62a41f7809e505c39281af2dda0e8433598c10dc2192c37a847b09b6097cbb584f302ea1afc24d841d03ee004c62d8215196e32bcafe86b70c8a0f0432e8b7083ef07dc9ad830f05ed013e20b804f081a349465f82151696503caf4421ba82e0042027c04f002107d65d880eb1bbd06be02580510436209c220404f8cd6150cc548425081a503c16c96ed07420e1c1ce8731009e171432881af0bce487c2559201068a0b9456b404f83ea013c5e98519176107d665c8519191d013e9f287e103ea1ec4993804e83c31b6c16587ab03c24d3c308855a884f5dd4bee88ee884b103468684170c4633cc28c8010882f62a400843538c2e4d3c41b80b706a6604412f997686a7165c32885e70c2e207c9a78353106e11cc999440d8cd6630400844019892088495f87050df90886200822117f510066058c49183e5dac1c0840118961c9461844018eda005c50b43ed8ca6190c168826327060e1419a88330d2d0f7e29e809309e65da4a2f43d5952227ec1688a19152a0d1c1ea98f70e5e46249b9919887ab2a444fd83d5150a0b443218a19068e1ae45268a65286a50cca148a7114b2178436786552bf50f5650c88e915290f063d887af1046205cb0743bda33245340d092728777090c1238678876328a450b978713ed0d9e639828519b1070e1c381df02ae62343b381c285df0b64138427996664d2ca7382ef28b90986130812a845744240cd91a0833b0d3caee819c82f756f41a740b184f233ec0b483592266080c058817b04560d9c2b98cf7164662dc6f843678d7e1bcc0ba830f089a4d6cade81d3069d0d660ef820282f7080cbb583590bfe449c8aa95dd02f50d661c8860715c509e6115820301620e54c4e976b05b2637c11a84048457080c058822b04f24d64bb58a8306a20b64c6f980922ee4804bd5818b1f8109e613c86fb04561bcc1018a8306a20d64336855f29a614a4370816723fe03ccb8f95bd088d0d6610182d931be10fc0348761301109e61158203016258a44178a8306a209e41ac96dd29c6245c16c98df23fe510c01d435984060dac1b38175081a05e4aee81df3031074e0e98535293d05ee0d5817a845708ac67d816904060e5c8aa80bb2bba0db2101c9f114ee080c5198a21067b61044164203840629f44168a77072239d4510420394ee29ec1018a050792627441695ab1442284c28a8a7484070e4453b864305a20cf41d08a2106b229d433286df04060e2e41687bf03b90d6653b884f10590cf653b95ab14ea20b40758a20817f0ea405f43118b6e0c442e485010801044e078811302590cb634a8592855f56f415742b1856207b4a2e427184e24622179d5bb2a750b26aab8582858f0c3c26c42b3865a04dcaa042a983da5bda089c5350a5e044a140d3ad2c6509c616481772286063c91096c5031a3f441ac836b14e5095612a904f24da128c935425584aa412c250904c84ab129483942098a4249a2101c261058e23ca0fac21304324d2c71f41eb84320b1413097a481df0b4407741e18cba08643c641d389da4ec20e4d41707fd071e02693fc836f13b4098417589e61afc2b4406b92c6061c675806b1b9e) (q (ReplayFast.packedGroup 6 0x1a540f093250c120bba0f0c169072645320e3c1c302de192cb0d81c6839318c438b931c838f6314035872512e9055e0ef8157317e0e9c9e441c380d6194c0b781c7318a070c2008b1d05a207a20e1c16f038e4eb4c6281c305a21b2c00b95f9044623a452e41c382de071c21c8381318a194c0e481e1038507260b781c7275a63140e48bf311ea23c460d83a92b962354ae2977905aa0b4c1a5845903cf0becbf641c782de071c0e481e70442192c1f68bf30d6a5d1c1c08e7518a508860028ade83cf192c0f341c982de192c0e481e799e20fb458e41c983920be4b1e886925aa005c1b0951705a2077c4f641c985f20ea41da8017145d071e329864b2c3607240f382210d96005c1118c43071e071a111cc1b141e0ed4ae5422183ce192cb0d8653044207a600b838f14c20ed40ef95d907e619ecbda87b91bba51d495994731b11079e1688b1d03c3192cb0d82d1002e27b416883b503be58f443492d52a2e2ae20e4c64b2c3607241688ab9163a005c4f681d5876a077cb1e92b52a2d0726325961b2c82194c1c081c303921cd4bc38c8c8393194c3658e75002e071eaec8a1e83872c7400b86cb2bb227b20bac38104c105be6a181751a92351c0b78b8d0386332c5798d452f3a634c69f88891805070e0ba861e82df351c6a181751a92318c36b816f15e65e1c60183952fde57e451f416f98c605bc43092cd0eba332a0b7cd4302ea05bc6a4417582ea42440354175a8e2071c0e18175147e582c6a18d451a7a35042f38c63095650420e3cd451a8656645c68c6328e203ac6a041c380d635146318345038628fc6a181751a7a0034631811b220604bc3498590838707246a141759a8e071cc548b8d00d6350c0ba8d41038635120e3c1c7093e01ac6a18a3f1a8e1c94a168b8d0aee33420e3c06b1a5e4244a0b41c381d6318a0d7c573038505bebd98c628033194c00c40059596001458e416b8c6218a406e84dc81ef0b2c138400f801e03da091c00f08f1047600781228223003c12e40f5801e210a073c00f12510316007889c8183003c7724099801e0302042c00f135101ee007899e80f3003c3d64065801e0bc2031c00f02d50186007897880bf003c4b24051801e1e42026c00f262d008e007807a803f13cc6e6401b809a006c00f8017315200fcbf7800d009e008c6408db51622362cc2986b71b4e232469d4023809e36b200fc04d0036007c16c80170796013c17c8023174a013c1d58c8080473c745d28c811b5a109c10c81e123d617ac2f482232ada08c4a11822f207e474c01181e9240601c4021803504020d0c04b876f1f8a03143a2401f809a006c027801f146a31445bc80eb19c5007e00d804f003e01345d285e5053e3202026c01b009e56ac1e583cd096236d200fc38719c9006e392801b2b560e841e583cd0cca1b7c008801f00a201343d8833280a32b24550804b15b90136c278b69067a2de200fc38707222b7200dc725009a1c9400f801b030e00743288c7f16d2314456485e7074a0b9200dc01d009a004400d833d16f2133c671404db1520bda025c3870fc220b200fc725003a28d40088b0b1b560b44af48c7a803b003c07a401b95922a840758b0e801f09cc00d801d001e007c39282f6803f003c00d809904e60bdc00f8893001a163a007c04d04e6006c44280170096014404c84bd129a25fc00e805f00c6003c1ca97ef05ba0a4c4a38391115d013600e804b00a2026425e801b04e60134032887d002e02140078061072a033c1c888aa803f005c00e804b00a2026425e801b003e003c1ca96b90c0501960328017003a012c0288099097a006c0268079010a003c0308395019e0e444664079803609cc03c82f7002e00740258051013212f400d804d001e01841ca80cf072222fa03cc04b00a202642bd80170d6a007425e801b00be018c00783952e8e5fbc16e80e700f1021600d827305ed019604c886b01321624030c01d0036018403280270ac1007600d8273003a0d0444d401d803609cc0258051013212f4030805f00c601943998085003a22144be800f05323bfc14082dd052a411a042c733003609cc4e6804b00a2026425e887d12aa003c486829912b203ac46b401d84e6226c00d804b00a2026425e805f00c6003c14c82dd052a15bc03c401b84e6007400d827911010076025801b009a075413c841900c2017c031806506ae2aec00b804b009a0214485401b813209cc030805f00a2007400d804b009a018c03281110e663bfc08e816d03aa224c44b888f10f2179c0ae85c302dd0476088804b009a3cfc139820282231cbc04c8051003a006c00f804b022204740e38013138e255a088c1110132014402584bd0132014402589ba822322c43804099835e079c220864b0222026445882732fa6071c44980132591079e08881af05b6079a088c111013206bc00b9715007d06be0d780992fa506be139889a8133018402f806300ca0b7c04c84eb035e2aec1b5827d0e5a017ca0c826e84fb017c031809900ca13ac16f811100c22aec13e81af002e1cbca6b4111a7e60b7a04cc2df27e60b7c030805f00c6019400b86b515760c1c1b5809909ce5d1c1a0827905b6106433f40998036017c028804b151a026413e80170d6a018400e92c91f0a0d0413c811085bf012c02681d504e6224c02f801b00c6025c43982df05a2) (ReplayFast.packedGroup 6 0x3a4c01780dd01c239ec72e81a300fa5b9c144828d093e0404783402f80023a8c2cd859702a2030461a8f2905d63c1a015c02308ae3d242298f4308aa3d1476d806102a20a7a011cedb0f8a1d7c3db803700023a8c0118f45008600bc74981510056030c06980d5022600d478a8f431e0e3ae409182b31e5100ae0178e93006e1edc0118f4500023a8c022805900ba00ac78a8243046e091411e8f291e0e3d2477e8949062e54ba015c0011d46011402c87b7006e017411980231e8a00bc74981510f8e039c7a1802b1cf636442388f49123609047838efd054a55b2015c0231e8a00bc74981511db61f143e88037008e3d0401580df031a3972023c5990b2e128c217404380023a8c02280590336068c0d28eb91cf63cec0908f1501a6017411b8245047a3c1c7a482b11df900d606694191cb900ce0c68eda80571edc3e680011d46011402c85970b2a118c174823300ba032c06b8e7b1e2a3f5c806806304a23d247838f2900ae3bf2011cf470f8e1fd40008ea300b2147c2a540018046000475c81cd1e763d1c0178e932c5a00d428b802b1e8100be0c48eda80033b6c07180011e7a00bc7a28455004616642cb85952c5a145c0198e7b03a23cec01a87d31e8100d6b1680231db6393400b86b509fa0c2c1f08f28806758b428b8f4700023cf40178f4508aa008c0cc8edb006e0164726859b0b32165402180c7002e0be435a82651e8214e429b84fd0b920c2c77e8f29047e0a52017cedb029a00bcb1696e3040100be0008f3d0b32165c2ca85170a663d0422587d28057000479e844b0b2e0fec3e1880d0046066476d81cb039a39ec79d84a705910006000802b0539000601595dd1d2600cc1258f1500023d0c06b8059289e562c8ff8edb1e523d1428b824308b20b6c3fd87f90ee6203c074935f027a04cc7a080471dfa3d241548f068057092c78a802b039a00ba015c02b1e8d00be0518eda80573ae40008f4300563d1422c819904963c5406b80591db600bc0e88e7b02e2129403f8e93014a58b43a985170fee152a017c0a31e2900ae0178eb9006a00aa017c19900023d0c1258f150b3203e414d910d03963d1cab28f3b0a2e39ec7a0828f2dd656e4017403582e23b6a000cedb00023d140c4802b9d1e3a4a000c00100473b6caee829e800300047a4845d04963c54122825b1db6119c02c82e50a2e049401180e101ba397473d875b0ff20b6a000cedb04963c54726822100023c1c0f98f4100560124121823d1e523bf40a581ed0b6a23e40f885a6805739342cb8033006a0c141458e931dfa174401583112e79012602480d300b216642cb87370fa210c428e8f46851700d40188efd1df639720f9c3fd2e4656c40f94001846e0002110c24b1e2a3b6c726805b089e3d041fe97232b6207cc783828b0eee1dbc1f58189002e3ca41108e9283e75bdc2e981f3095a136a145c59b0b2e0a2a12dc24b1e2a3b6c17882f51e92096c179428b843a0a2c1468f3b03a239ea17ac23308ba0004783824d05e70fac79440018332034c02c80011cf60744051c3e31e750006023859b0b2e0a3410e87750ef21cdc3a9800101450bc603a9335053b577414e42e5ac5a0a7a16fc1cb23fd0b6e02c854a849724747948edb04960a7e0c48e92849705dc75c8e9104950a76749817d1d71092e1f08f3a84033ae4071c1711d2500e623380e3007104f62cd859505fa0802099c5970b2a1b9c123845d0bf9044e06a80d31e863c5412580e680b33b6c09b8ea3027a3a4c07881431e5205147a28059026639342cc85970b2a58b408995650a2e14147a087d31e79099625382f28443166c2ca82f9062e080477e4191812a653424c41878d4a0c3c2ea404b8dc263aa00fc08326725c7a00ed8a9003e2ef40258221003a2f02025c82d315216ca00fc04b003e342465298a91662637caf482148097012c0c3839131ce007457141878096061c62a801d1951061e025801f030e2b8c33283ab05961b84c27838a803f005c370801d003e14920c3ca3501d620b2025c29d070e144497187b90f62099432b8017074a0b2c1f784030096061c63b8c6708ea06444c98ca0853b012c6544191aed606444644299902e1f3c35a994f0d6216aa0c9c29d023615f42158192852b1d1c100429381aa128400342818d9e2caa0dbc273036d09f61f987b925665eb213cd077099258dcade8e3c84e7527caee959a84c313dc17a84d884bb27cc00b423183720e5435a974702dd06e603981b91bce307400b8a5f2eee12bc10a41b980e608c49d68215183a374c58d8347002e297c64582e3066206e46df942d175908c603987251b9108be23d858684470e5417685aa82631ff4bf9946c825f01b4058412990121dac0944029af2e527c098812f1262143c286802900ee526a110cb7f03d32e145c3822116fa1b3c01f89ff03d22e2cafc8a9c83d32e2439281e9153908865c4822117162dfc370893916f508865bf8b87170a1b2c5c4822110ca218c9e2881716f613cc35f994f170250d45bb422184422e1c365996a84432dfc5bc8b7b01022dda0f4c2d105dd0786214821103823e320e3c0272a29041642f85f9020a06720e1c46d032b06544e44073838605bc0e3801700e607846488c2314ca0e3cbaf87bd0f2e205c6f5952905fe5dfcbb281fb0c3237620f0c07306a2005c035872532c6)))) (q (q (ReplayFast.packedGroup 6 0xf2c1e487150e2e0e843928a09151e2a4c1658a2b068a03ac54580fd07ea063c0ee40fd8f7e613c4fc40438e4a298a014c3cb07921c5437a80290086087c52f8a0305966012021c3cb0792010c2a7800d05b2281c83b82c513e900a61e587150052010c2a7844d293e05ea014c7150e4a1bd410f844d2b7a0d3c0e980fd0d6a5f0c2494023abba008c014410f838e162a081c4612ad1040635a82c681fb15340e940e9818a19bc1a98a3481cf3354637826906c502166578085196a328407387251965039e6588ca1010a32d4a388cad0c02179c0738cb117d20d4416b40e78d6a32cc0428cb532c631a2042c101010a288c38380e6810b03f407487b9194232cc04283a106fa05041c882d1020621841f784c7259a0cec05f858918ae009c2aa82ed072a27ccab08320810b03a441980fd0ca632cc1be829705a24cac2f08cb1302232b437194e7010a31e417d8c568207194c07482c282032fa400b8a2303aa32c207ec0170d6a1c1c01f8341072a5d1c63440e9a566194cbd68a2302820ea462b83b316de1ffc0748c7908ea65ac2ba868b0ada055407e40e9a566644c64a86532f5a288c0a083a918ae0ecc5b7826b07421fac0628cad2c0211ec63440e7996232d43658caf2bf20df2071c20b0c55038686c972f21d9037e1268249063d036e12b896c81af17c406d40d3873a000a065c017149258a453040c9aba65162063c4f30ad1030eaee949681830f7c31940b58c420aea058c0710c6902be153857704cd02ae28684f52cc1002e09c8545015e062c2a88fcb1f2a3dec0058fbe815307bc4e440a5b02e3acc7fd81a708d9028ec4b919e813718cc049c13f007d024604885790ae62caa048c9fb0ae227ba041c30b0a01003e0e6800e808313c42b9810e805f11eca1492d10082199c017407f85965ff203ec0ab05b1018e0dc805980b263841ca8063318a334a031c059318a018c3838215050a31b2031c05931c20e54c6280631af2291c5139857035e0272031c0590d6a1bf431098e1072a00fc2a183ce80c305745b08ad480b363841c08395318a4eb402c806100c633540ae8b6118dd018e04f827b07520a14ae58c6880c30d9c6be405d84c6055a02cd8c5013e0bbc02c98c5013e63841ca815b02d20c0c138405b803a02c202cd8e1072a63141e186b50dfa18842a1812e80af1934127401b8332006a024c1190411011e2148f84808b1a740c340438a82024201cc07107b9007600e806c806b18e40b540338dee0982010c0210a59003e2a783de801312d42ce816b0a05001e0a885c6800719fc003910b234a4a540d38f4b0006002410180330a0a141c27f96b924fe241c036826f01e6020c28b8035250e35840b6847d001e5ac40e78048806b16f4081403380d600268d2817722b2045c13740038b16001c344910b234a4a540d3820300da14f404991a52522001c88581a7026e0114137817722b2020c01996ff08be4a3406a84590a961fcc3fc87510ebe02d4001800926be5afc119803520b2053c7994033a8be01aa003c007006619fcbcb858b00d900ce003910d120d001e02b803300d6001c023850c800f469402b92910a2e010c003803700724a3201bc145006d001e8d280572522051428b8043000e4a3401bc0d5194d001e003928708be0ff420f87fd0d86469402b9291028a00cc27280590fe600dc137405980664a548d28179040641640638007250e14e428b80430ea2202ca9d80a90b0645641448707039a044443a4007a34a015c94881450066145c021844f0a961fcc3e881ff24fe01649468039000e20b201cc48f04dd001e02c928d0a2e015c948844f008646940a2854b0fe61f4421683f903fe49fc21987f90072001c06680c71fce543482c4039846617bc01a8039252e09c4b60823d23c5016628b804300ae4a4422791a5028a4a542a587f30fa210cc2e281ff24fe1fe43eb80d50526134411985eb258a4a5a02bc53500663d2c02c8907002e19fc07681cd00ad01668d2929504060684ac591588067162c0a6854f234a00cc33f4049894e4162021c67f252a5774024804320b2072c2b59158809358dcb1695dd252a3d2c35a8049251a1284252928720b213f40e880578616178a024c58b2c5a59fc35a84f31e960124943853909fa1724185882d31ea11bc1944049abba4a54253905903960aba023d6370d6a517a021d295093e129c2e69286806b495c11f803523c500de94891a50a2e19fc0bb967f22b2517c041854b2dfe11649464035a4ae08e412391fb1ca24a5a019c1772ac24562017c6490d861074b11942925e24db2015c6e110b9008e27981f6800300040198e5c8003008c79e8001091e1574015400180563b6c14f80011e8a008cab38f3c80573ae40bb8eda80033b6c14f80011d4600bc2a3858900d6080c0118f3d0a12165c0368177002e063475c810b1cba618421d88a71c31008e2cc8595004600ac7a28455081d00ae76d829f004616642ca802b1e92115c207402b8b2a1664011840f00b6114c2258f431e823b6c0008ea3005600be0d38f46805705440308f15005639ec3aa82f2805705440308f1508e20004751802b018230d479480c91e0d00ae2cd859701c239741518f07051a026c10e402380023a8c3e687c50efa1d4476d80230892016c22a845308ae112c7a28f431e923d040158f150312) (ReplayFast.packedGroup 6 0x8c37a801b036e001c3928a3b1a02046c0ac801e8047001c3928cf30e4a323c01480230e4a6662014c7251bd1008e3928de9000e008cc54803e8047008c3928de503ea323a011c725000e33cc39280072b560f346f483871bca323c67987e11761007e2b98169219d006e061802a801755fc28940098a9e0032003c00700121c94005804f003e058c00d801705da008c79f95bd006a62a43708291318209d40144035800e1c9401a8589001a01ea01ac009000e002c00f80170e4a058c027801b05da008c79f827504d60374336858529a602b464783451bd1008ead5804f0396008cb71962d00ee01bc22280971f1a084425381468047005c35a833b0dea1b8409284fb0ad25584297805f0b120efc03c8d46803f1c94004800b03ae157c02781d92d160124226400b8e4a002401a800b0abe06c416c837b2f8e53f2005c0070e4a5f0c00495ab006a1c9400596ed003e022401c80232d3a0f04309816701e62252011c2ed000e0cec01180b08073022417689c30985007e33595ab309200e4135801e80730b643098f2c80170024ad5800b28864deca18826b0cda0ae4038821680170024ad5800b04d619b400fc2c1009a5df4620400b806a007c00486b52b56001c19d872505b2002c11d8039125a2a3c006858914de0f9cbf18413108d002e00482d9006a002a00fc0090e4a5dc4370829128860b64005c00b003d00d6003833b00121bd4aee8035266a02f48ff807500de50c4bb886e105ba023c17684fb121650640f08042811f02bc50d4035800e0024392803506fe0bb4be140358abe002437a86310e461a54370827303a6162401a819f008501ee10a8345197d006e03d8345003631f203dc01b04290136336932c809358b4b1b86e10239001e004800700f6023c024963703b50126003804d00f602dc04780b9001256ac39296372c425a0497f8407005601dc221804914dd02e6b1b971e811f02dc03d804d01720664047971e817b5bb48ff40b9816e002403d804d017219b49969737088d02e605b804d000e005c39284472e6e606c21f40b7809a124c00480070e4a1bd405b8d230d3a1a942cf85d50a625abc2c4806f17da396a05bc07b001207640cf804d000e0ad2047c0d1088d01ee047804d00f602dcb4e8368816f001c00b407b809a023c0038017011202e4b4e806f00f5023ebb8855f05be0024135866d2b56534c2af80892ee201340038725011e162408180dd015a370c024c04924d243fc28e90f8815b1bd4acd832d01e6121c3c1804f02cd023ea6986c9001256acbb887250a8e003410a8c4501524af4425879d1c06023ca7b8017150d02a600b8a26811f165c27888fa80f74bfc223404d800e0d4200fca5f016e00ea005c6090076010a003c0090016001cad5808f003e0134056807a809b0dec16c804d080a0c5444a404daa4a506200fc007011e0024ad5801f00160bb4392831f064602a41b880f32a1e1d84bbe804d017a19b462082c0817b01a488c837a811f0024ad5801f000e002c176808f011202b4058c9c3064502b6acf952528a609ac33682b92efa02c411640a985da0f6a047c01f000e002c17680090e4a023ca2783da811f5c7c01c807b84d619b4acf82bc809b0b6401c837b112a5b14034403985b20d5200fc0090016001c011801f06e2023caae80f301ea5494a0c8f84803f4c74189831b0072111cade801e80730b641bd843e80470024135866d2fc2081410395ab0cda458c11690fa800f0024ad5802304d619b4208802326b25dc4336826b0e4a002400582ed00721624886800d1e6e56f400387a909863e2c15c4007800e125c6bb40398046534cbb8866d04d6002c0b18725001256ac0b0804f05da1bd42c297e300720c8cb168f37015a013419684870f050136011977100161c94004804f2ac24ab46c5892d0ade370a01cd3592a4a54c418a84ab09ce01ec39283c515c9008e00581630e4a002417686b50046076c01c98c1018e15a4c9581250c4218bc0e4967f09f2017c29785892fc601343d48f8703f1013610284df1a8d00e6004802303b6002c0b0910d0b125f8c096962d0296111a011c725009e002c13a858902c602f4ade9525004663042a78029ab2e351a011c5892b7a0b642238007092e184c034400b85da00241bf86310016523415f400b801252cc176837f2292002c0cf803528f65bb42c4949f0361002e176914905b20dec83b831521e9002637a83a10796002439287170e2a00a407c83c906e60444203836b06ea0b64c0680a900165494a989419008e10140768319009a347c0158039019e29aa005c725301a0b6437a833f07ca038418f85892ada008c0058043080a147c015805681530b641a882a730364802014c37306d60dd41e583c907421bd408880f9015200a401180fd038503e6aee80f92a22011a014c029031e06240d5900f2bba4002088d69d04a6011c07ec0ed0b1100a601485890046011caee80a88053562c07681953041008e270855c80130f2c1e487170dea00a42c480fd020a04440ef811300120d3caee85bb089900268988589098e1c541d087250dea5a74a10800909660ab4c47863f225a0e0401186150a3a380a089c105036605f40c0819d2d3a1134aee8f928047351c011829082230f2438a872517b6077c5d88b73068a05642b99125176e0d44279852481fb)) (q (ReplayFast.packedGroup 6 0x145c56f84f31c2e2b1408083452f660ebc371860510c621a451a82d505a6205c96a85e710760fc434181e5041900e60038001050a2b4c0038285002a1becb0d8381000200e4024876d0309012617d8ac92ff62b1a01cc3a92c7a21a496a828501fe2a6a00ac0170df61be41c0800100720054010802d06f900e655e803913e900b6ae580e511a900861da808a802b00540108ab303aa2792010c3452f66218c43487bb25aa5d7c4f14015957a289c4fa84cb0f761ef4baf4001800e0084016800107021be437d8395002e289c2658015009a0ebc36587bb0f7a218c00f997d0e162084543808d0cbe294c28c8a5e802b012400a804d809e285200ac015150200e62bc84ae802b0ebc36585952bb651343f384ef0f261e5c3cd92b30f3a1ef442a997d0c4a007c0d4808d02322a1c2a39932800300b401080072c82000435a961b13e65d1c310803900860134bf782d9046a005420282c506bd005611a971507420f9400a8317008d01360468a472e2a0e84a7c886925aa289c1a2801e8087229c3718d21064900e601680012e2a0e84b2080210d9601340428e2700860d1432c88210d0e21a40f592d500722f1a026c02d00025c541d0961b0c7e0bb401086cb009a0d1465b84771041013601680012e2a0e8401095210d6a5d1c6b74043805a0004b8a83a12c8200840428e27068a5a4c410886510d24c9c96a85af020e00e6bf78a81003f0e44baf4001ac8200b401086cb06a200040218049007218040268347071a634c9249255020e0f1c05482e300a226ac4d38a811c4e196441085ed256e007c0598863059e04ec08d881709710146171838d068e008436595212bb62064277840b1bb6009c2fd404d97d630dc61d83452a41012635b86b9186d010e1d780a8807300840218049071a634c01c40498d962fac5af834531a1010e0109641000200b402186bf046100062ca8001071a30da021c02d0462008401680a92e8e001c01392c90c521884b2080430092396c285945f06ee13bc1e3808d29f2218c46f8c0880931ff409882250bbd010e1a286cb0d4a1b8c19683770ffa0f1c04694f910c61e8440b97650bc2176c1098339066e309c08d8a14805b008402186cb000e316c1a283af009216542d286b72a4228d4016804d06a22fe4a5395db071a634c0fe881909de07a48ec840b0cd2348421e8695004e142a026c021005a1ad4ba384b6805b010c0108c5b068a0ebc0249521146a1adc36580070de60e0437c86fb257207a40169765299a17842a3804d02fe013e0ef85790d1d0136334803f29ce1b8c18085a10b1216ec38c40498086008462d83af068a1b2c68986470d7a59041c092b903d201245fc87bb10c665f44108301146a15c4bd78cfd018a28da024c0430042344cb208007087a009c46484b6805b0ebc425885525664b54cbe88212ebe0c0451a8a37018a00fa010c3d100920e841da8021005a02144748050805b008402483b3076a013c135821b13f9008602b80490c86194c021800700422f841c688e9010a5904095805e8043015c024864305a2194c02180070d6a008431492c9009a2194414802d0cf217c404240218092001c02186430042017e432804c80af01241da83a10c86010c003825f00422194027808511d20134028d715002e2832027c02110ca214c02483b3076a0e8432180430d96001c0268889002e0a9c4fe8a0d0d7265a4c3985e1144a4d74b15804e809b1cf41d983b503d2071401f83a10d9615d40748c50804301241d983b50742190c16886530086001c37988290cf260442f085f1010a191c35e964126ba013451a81e9038a19a426d804f2c56089c18d830d007e313c37195f500a21684010404f8cd243ecad9404da6ba1af432386f3111258ac00b8a2513fa287433499370bb6106c20a84e28093190c16886cb2c7a572c197886510d202142f0878525aa59049ae838103f60fcc0c6827e8087001c14283a904c6010c32982d12c7a572c4328085005a5902021c263000e0a14513835b0d9600fc28b82fb2eb231f432c8661196e0cac5b8403996be0d1c00b8a07076a077c9f386cb31d253e42bc8a06805b190c1c0802c806b5fec040402b8e52001c39840099492002454a8a930056192cb0d83b0805728e45248a9300122a5432583ed13ed0026549800900560164200402b80120be406540299f02034a011c0230de2472a011c1bf035a439a00fc3af068a029a00dd58b0b15003e02b82708017379c003c725000e008c0078009042a002c5138345307e2a3a004c00f0046001c39280092a5a330c5a783a327aa098c4ae864305a21ec43c28283012a0e740ef840503222a4c1e682d88013002400d8ad72b2a27e200dd84104c60e14168815714550026004804f00362b5c7c087e1007e62a4557401bb082098c1c2864305a2005c01f86b50dc262a42ee80c728be2dcc1709321074a18741ae400f8046001c39286f51a4a00240078d2915da317c16883451f020e7400b803f0d6a1b84c54949728be0b640419200801f1c940038d2900461c940038d25001228ec62f83ad001e1ad400d400f800e1c9462f86d1068a349457682d106a20de41cc8bfd24a60fbc00086b905c6159c3e0400b807e153c02786f5002e00fc35a86e109e617742b4949728be4c849c9843500ca0404ad58665001e0ab400585888037) (q (ReplayFast.packedGroup 6 0x11fc0b49123226a154cbeb40158002002c0048007072e590401684a880170004003800b00e6379a005c00100160e5400b83810012001c00a8b4d188e2a440ef8159004238c46608347003e1e543f34015802a009c0058395002e1be400380250c66030c06040158002002400586f90df60e540138019002e001c1ea801505a20e04117806701020254c15950332c10096000800900161be437d8395004e006400b800707aa00541688025020a58dc1a492ff01e6059c95680890075009637980010012002c37c86fb072a009c00c8017000e0f5400a82d100723e32010c01900160e5400b80070de600bca1a82290136008200ac1df002e001c0ac8015286a08a40488021aefa44ca00acac30d720d1c14b837d002a08bc58984750aee0084205850d065a00cca239194804317c4ae780c910261a2c3ff856c8033000400583950df61be41c08009000e00840128ac3068e005c1ea80190f7a1eec56c40258002002c1ca8017000e00941ea81df00421bec37c838100120b44606834707ee1ef43dd8c72804b00040038d78804300040038d790002002c1ca8009000e12a4000800716050066baf8ad880170004003800b005a2c0c003800100125904005802d00325c541d0816f052e0e446b682d105da1bcc2f8878703f60c7c19d83ef0f7a088c36486cf09f6027200cc00b00e6000400b8007001600b4b2080090de6009c35f92b107aa18840ef80190d4a396c9ad85d52faa0d443fe8115255a4f5c0348fb50bae03ba00cc6bf2c825c4ca428f8525f64bfc95693d70032065c1f440198146462a005c001000e002cbb58d78802b1adc5a68bd9156201fc32b840b01ae517c1404009842a00840048007000237ac00a8b5105a2009c379802500321bec01a8039ab7a1624bf1828704f201f40cf4035800e00046f580150042009400c8d7d042a00240ef800716a20b4401a8279112a0d24aee90d0806b10040038b511bd64ab49b880991c6a4d840fe97eb22d500961ca8018804300040038deb0d7e005412e8017072a10ec01040158002001c6f5801500335dac6be40158002001c6958215002a00245a88005042900560498007000200546db83811a5637ac10a8519198a390401e80351af900560498475042a195424f8001000e37ac01383df1c2e03c40a48007000237ac6628e171a560854379875d008a5b2c3d88e4107b2165cca940018002085400c8015004a5ecc62e402580020854012865310ca20a49aa84c700e600c60138588802b00c40008215004a0b4400a8381027e00240ef83b525ae51ca018c0150002085401c813f006100e601c8001042a00646718043006300c4004404380020064bfd8cd48073000410a8025003200541c08031001204fc67181e9007215c467f8043146a146467840438766194c410889110ca05d468a403983d25364bbd88650f0a0634cb04031876a000410a802505a200541c0865303be09f2012c019002a1bec1c08001042a194c57583950802005c00481df004a2c3c0188135256e2b52018c22f15fd00962c0802515a900660008215002a00640188aff0002085400a83810eda002401c8135003200c4bfd82fb161d00e60008215002a006401883810ca600e496f8ad48073231446083a90ca6184401c87b910660fcc1f786790cfa050c1dd845b01aa079a01cc8d115a900c61d483810ca6098c09595530f6202fa00cc0150702000410a801905a2018200cc001042a00541c082970df6006456a838102ba2d8200cc3a90ca6098c19a801927060fb4aa99551006220cc4a18d6907e60fbc23a93550be617d4066834c802b005400082150ca600e400480170d6a5d1c9648621010e039c010c021002d00e600082150086100435a974700720e4457f4043800208541c7802d0073077c1da86532f5a21a496a809f07e500560008215002a00b6bb58072802b000410a802d002a001c66a95b5007201240218053255a4bfa024c1270559010ebd5809f080900e6b20961b13e65c5417680e307ae01c406d80df286202d2016c001042a005400b8cd5046a0086bf782d9026a101200ac65306b6039a002c38705a20172000c005002a00040108abd0d6a5d1c57e40218d9600040028007002a00840168aab31d2218c40b83b3178659041be86b700aa65a4c5885470f420ecc3658ad310e2189427781190a3664cc592402dac820df42ca86cb15a60d141d79521168200b455e82e300721784cb488e110964acc3ce997d0e16248419c865f0a46084c586934b164900e61d783452a422d04365803910c665f4385865f161a15c4a738b2480730b8c1d783452a422d0435b86cb0f42205c43889210672533428d9950805b2ba456983af2c820df41a29521168219a414486b711761b2cb0d89f305da5fbc021863f02aa27d4592808d2f5e046cb8594ad10c623fc0a281e30a921e842fb964e8043000400280070c1d001600a9641000200841d4963d06fa17c414b88630d96001414c802c80430054b20800106fa0a5c0108039009a0124562404d868a0ebc46a40498be25e7436582232fde218cbd98a9a8073005c010c0152c8200041be8039004200b201cc0152c8200041be86b52e8e008404f95ca802b00041c086fb002a586c01c804917aa279c0ef84211589012600a80010df6586c01c88a9114a2ba41c086f3007e) (ReplayFast.packedGroup 6 0x11002a000c2c68000800700042c580070002009400580050036002400196208013003c004802d008d0026005800f2b7a0064a40802e8007001c00080250dee002c01880210005001e000858b000e003403a40078002162c16680070012120c04083090b81001e000858b059a14d40098199000e00aa009c0010b16002688e81528003007c000806d003a004c03980088003000400f80170d6a066401a806b00da0074a4b872f28325cdc003810d00e209c41ab85be8003007c00b86b5006a009c011802900d620b403686f706de0dac0b094972c320004b64831b00de019c96885e70c021202011c027003e004c036401f806a007c011826f00661cba011c01f001e00d400a81091aea036401180f315cd007e01a800f2b7a007c00a88c702ca036200fc035003e00d4ade800f0e5e00141078437005d00d60058035002a384201ac199000e609a019c00502d100c6007858b00a6008a017c195014900a6014801d004900b67c681ad037e2d0a013c01504dd00960b4800a80330094016400b801e002c37b86f507a6047a005c019010a003c013834f003200bc013800f0032002c2c2834f00a6013c0e984bd0a9a01a403e8254805f153ca4f400b801e009c1a780530015009e007826d2bba00ba00cc02700321ad401880332bba01ac2879497126100ce01380190d6a00c401981d2804f003c01880332bba01ac08280bb006a13cc013806300a6566a01ac00504ed00ce00783270dea00ccaaa8da3009900ce01984b3006a0d6477740358dea1aa434f82770a760044009840880671bd431b862d0dee00c467d8ecd1d8a09dc6d18517093e12ec2998ec9006e3ac2018c00f005f005407d4025804a00d480881ab21b500b632788b5037500ae0d881d7001d006600b81690031009601a81ad0382402200cc02b0176005c00783792c6e0062005c0790111001e0078007002a0f1c005400f80b200c4017801100ae01ec73a4007802a0192002c0150e0e00b40188015105e00140258077001e001c0128033005a00ec01c858a8077056423a857700be04a4b0f4005802a00140084039807203ec47680d8807314bc00d852506a201f41de40058512001201ac1bf0105001e00392e0805b003cc1e401180aa00542c580110a9e00b2008c043002200ec024803500720f2c0198054806b1c1c01d8075009100460088039008a00d41dc807f06c9004601d8049002200f401a82ab008900ee0cc803f007600e201fc0450afe05640ef94e0807701540248a27008a046c01983a1007600fc01a807f0082085201dc03d008a289c024857d00660e8408d84f108ea01441e4803b01421f7a028c4f1023600d403f815f29ba1e7c24e8214809f14cca4f404d9dde3b340b98e68807f001c043403180a2080c02c80070062016c0249471009900c6018866d0092080c0038543001a51441018007007e19b42a1806100ba013c15580588047008c0da406380c61494013400386d6000a044c0270005021e00792e080a71ad40e9403f879200ce003942b000e538c01f8089000e1c74a71808b00a600ec01e8033008a021c51340538112012201fc71f00a600fa044c00729c60ffa040c0030306063c89b404d809a03ac02b400f80a60f24007800700c9014e0078007105e0b640078007099a003c352808b00a60204370960b000e09c4492837a80a7003c04580070dc2248c02995251d6e633a029c00f000e0b64266400f80a620b400786e100da0bdc08d8359068a0eb4044960b21ce1c5486d408b800e5b72040c08128860dfa007c6e1001e0f2400a942a8113466438a918c801f00540074087843219740c94085802a162a032c06505dd020e0de831c810309aca3d407f806a0b9c021401986da08ac8aa40018002006203ec0012f8501ee000980c80f30004560407780022dca03ac001068101ce00098e680df000470c40698002362a033c0011ac10196000940e80c700041ce4061800229ba02fc001176d01760008a5680b700045044059800228aa02bc001152501560008e1c80a70004654405180022a5a027c001147501360008a8a809700045e0404980022a3a022c0011c05010e0008cbe807b00046d9403b80022f5a01cc0011c9100d60008d248067000471d40318002292a017c00113f100b60008de4805700041cd402980020a82013c001073d00960008ba480430e0415b8564803f19fc3b0826e802b0004015400b805200060058001002a007a005c00100b6005c005401f8e5e0162007c2d9001d002e005800106a21cbc54191988033012c39540158002016a005c00106b1002639780028003002c018800100121afc03140098012002e0008062801300049ef8009004e002c055850e80170004087800100b1002600093ac800b0b6407b4001800e000400583cf00020014005800707b10016000800b0012001c37982d1002a1ad400c86472c82001401f8073004e232470b8589021a042c18d830f062a5b2cba6935d2f820964034834518e50016b20800b0002001c00f8027119233640028a4c803f29940028cf48033005435a82d10002002c0048007003200fc03985d90be2002c0048001000e009ca2f85890bb2102c26395cf1022183200cc0010016002400384bf05a200040058009000e00140ef8d190be2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34161 : (runProg 6 (evenMask 217) (s34161,get4 s34161 0) p34161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h45 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u48 := (R u46 (R u45 (R u14 Z2352 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2355 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2357 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2358 14) 45) 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s34161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z6891,(R u1 Z4 1)⟩,⟨Z888,(R Z4925 u38 38),Z7633,Z888⟩,⟨(R u65 Z1694 65),(R Z5352 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z5811 u120 120) u124 124),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4084 u42 42),Z7066,(R u65 Z202 65)⟩,⟨Z1098,(R Z5043 u120 120),Z7749,Z1098⟩,⟨(R u117 Z1909 117),(R (R Z5462 u62 62) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2885 u64 64),(R Z6090 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4303 u124 124),Z7246,(R u65 Z431 65)⟩,⟨Z1311,(R (R (R Z5136 u38 38) u62 62) u86 86),Z1311,Z1311⟩,⟨Z2171,(R Z5557 u62 62),Z2171,Z2171⟩,⟨(R Z3207 u110 110),(R Z6398 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4609 u124 124),(R Z7428 u80 80),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1500,Z5229,Z1500,Z1500⟩,⟨Z2421,(R (R Z5710 u42 42) u48 48),Z2421,Z2421⟩,⟨Z3528,Z6736,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z6930,(R u65 Z28 65)⟩,⟨Z944,(R (R Z4959 u48 48) u91 91),(R Z7651 u64 64),Z944⟩,⟨Z1761,(R (R Z5380 u42 42) u62 62),Z1761,Z1761⟩,⟨(R u117 Z2737 117),(R (R (R Z5850 u48 48) u62 62) u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z301,(R Z4126 u86 86),Z7108,Z301⟩,⟨Z1158,(R Z5062 u86 86),(R Z7822 u64 64),Z1158⟩,⟨Z1982,(R (R Z5488 u48 48) u91 91),Z1982,Z1982⟩,⟨(R u121 Z2936 121),(R Z6174 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,Z4386,(R Z7292 u64 64),Z517⟩,⟨Z1337,(R (R Z5156 u42 42) u86 86),Z1337,Z1337⟩,⟨Z2198,Z5580,Z2198,Z2198⟩,⟨(R Z3261 u111 111),Z6470,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z709,(R Z4672 u48 48),(R (R Z7450 u80 80) u111 111),Z709⟩,⟨Z1553,(R Z5264 u120 120),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5736 u48 48) u62 62),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,(R Z6776 u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z6976,Z88⟩,⟨(R u4 Z986 4),(R Z4993 u38 38),(R Z7681 u64 64),(R u4 Z986 4)⟩,⟨Z1814,Z5411,Z1814,Z1814⟩,⟨(R u53 Z2754 53),(R Z5867 u124 124),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z333,(R (R Z4177 u86 86) u124 124),(R (R Z7171 u64 64) u111 111),Z333⟩,⟨Z1181,(R (R Z5086 u62 62) u86 86),Z1181,Z1181⟩,⟨(R Z2027 u111 111),(R (R Z5505 u91 91) u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2979 121),Z6262,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4502 u38 38) u124 124),Z7341,(R u4 Z561 4)⟩,⟨(R u32 Z1399 32),(R (R Z5183 u86 86) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2239,(R (R Z5667 u38 38) u42 42),Z2239,Z2239⟩,⟨Z3339,Z6541,Z3339,Z3339⟩⟩,⟨⟨Z725,Z4705,(R (R Z7473 u64 64) u80 80),Z725⟩,⟨Z1571,(R (R Z5296 u48 48) u62 62),Z1571,Z1571⟩,⟨Z2610,(R (R Z5758 u42 42) u124 124),Z2610,Z2610⟩,⟨Z3619,Z6818,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R Z7026 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z5018 u42 42) u124 124),Z7703,(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5430 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),Z5998,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4238 u120 120),(R Z7197 u80 80),(R u68 Z373 68)⟩,⟨Z1235,(R Z5106 u86 86),Z1235,Z1235⟩,⟨Z2071,(R Z5538 u120 120),Z2071,Z2071⟩,⟨(R u121 Z3037 121),(R Z6314 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z637,(R (R Z4562 u42 42) u48 48),Z7386,Z637⟩,⟨(R Z1471 u61 61),(R Z5205 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2292 u124 124),(R (R (R Z5691 u38 38) u48 48) u62 62),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3425,(R Z6650 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u32 Z764 32),(R Z4904 u86 86),(R Z7528 u111 111),(R u32 Z764 32)⟩,⟨(R u32 Z1612 32),(R Z5313 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2666,(R Z5782 u42 42),Z2666,Z2666⟩,⟨Z3689,Z6842,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R Z6902 u80 80),(R u1 Z12 1)⟩,⟨(R Z911 u86 86),(R Z4935 u62 62),Z7637,(R Z911 u86 86)⟩,⟨Z1706,(R (R Z5359 u38 38) u120 120),Z1706,Z1706⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z5815 u124 124),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4096 u48 48),(R Z7071 u80 80),(R u65 Z212 65)⟩,⟨Z1129,(R Z5048 u124 124),(R Z7756 u111 111),Z1129⟩,⟨Z1954,(R (R Z5468 u42 42) u91 91),Z1954,Z1954⟩,⟨(R u57 Z2920 57),Z6106,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z470,(R Z4314 u91 91),(R Z7254 u111 111),Z470⟩,⟨Z1316,(R (R Z5141 u48 48) u86 86),Z1316,Z1316⟩,⟨Z2182,(R (R Z5568 u48 48) u120 120),Z2182,Z2182⟩,⟨(R (R Z3232 u61 61) u64 64),Z6414,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4615 u62 62),(R (R Z7433 u64 64) u80 80),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u14 Z1506 14),(R Z5233 u62 62),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R Z5714 u42 42) u124 124),(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,⟨Z3536,Z6741,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R Z6936 u80 80),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R (R Z4963 u91 91) u124 124),(R Z7657 u111 111),(R Z964 u91 91)⟩,⟨Z1771,(R Z5387 u124 124),Z1771,Z1771⟩,⟨(R u117 Z2741 117),(R Z5855 u62 62),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z306,(R Z4135 u86 86),(R Z7117 u64 64),Z306⟩,⟨Z1164,(R Z5067 u86 86),(R (R Z7841 u64 64) u111 111),Z1164⟩,⟨Z1998,(R (R (R Z5492 u48 48) u62 62) u91 91),Z1998,Z1998⟩,⟨(R u121 Z2940 121),Z6214,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4410 u124 124),(R Z7298 u80 80),(R Z540 u91 91)⟩,⟨Z1346,(R (R Z5163 u62 62) u86 86),Z1346,Z1346⟩,⟨Z2212,(R (R Z5584 u62 62) u124 124),Z2212,Z2212⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6493,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z713,(R Z4678 u120 120),(R Z7456 u80 80),Z713⟩,⟨(R u32 Z1557 32),(R (R Z5270 u42 42) u48 48),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,(R Z5743 u120 120),Z2581,Z2581⟩,⟨Z3586,(R Z6782 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,Z6982,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4999 u38 38) u124 124),Z7688,(R u68 Z999 68)⟩,⟨Z1818,(R (R Z5415 u62 62) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2785 117),(R (R Z5871 u62 62) u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4185 u86 86),Z7178,(R u4 Z340 4)⟩,⟨(R u32 Z1187 32),(R (R Z5091 u86 86) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2036,(R Z5521 u38 38),Z2036,Z2036⟩,⟨Z2999,Z6276,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R Z4510 u38 38),Z7347,(R u68 Z574 68)⟩,⟨(R u32 Z1412 32),(R (R (R Z5187 u86 86) u120 120) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2250,(R (R Z5671 u38 38) u42 42),Z2250,Z2250⟩,⟨Z3353,Z6561,Z3353,Z3353⟩⟩,⟨⟨Z731,(R (R Z4711 u120 120) u124 124),(R (R Z7486 u80 80) u111 111),Z731⟩,⟨Z1594,(R Z5300 u124 124),Z1594,Z1594⟩,⟨Z2634,(R (R (R Z5770 u42 42) u48 48) u120 120),Z2634,Z2634⟩,⟨Z3635,Z6823,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,Z7037,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z5023,Z7713,(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R (R Z5448 u38 38) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),(R Z6020 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4246 u62 62),Z7221,(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R (R Z5111 u86 86) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2080 u120 120),(R Z5542 u42 42),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3073 u64 64),(R Z6326 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4574 u42 42) u120 120),(R Z7397 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1475,(R Z5211 u91 91),Z1475,Z1475⟩,⟨(R u46 (R u45 Z2297 45) 46),(R (R Z5695 u38 38) u124 124),(R u46 (R u45 Z2297 45) 46),(R u46 (R u45 Z2297 45) 46)⟩,⟨Z3465,(R Z6678 u111 111),Z3465,Z3465⟩⟩,⟨⟨Z811,(R (R Z4909 u38 38) u86 86),Z7568,Z811⟩,⟨(R u32 Z1620 32),(R Z5321 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2672,(R (R (R Z5786 u42 42) u62 62) u124 124),Z2672,Z2672⟩,⟨Z3696,Z6848,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6908,(R u1 Z18 1)⟩,⟨(R Z916 u86 86),Z4943,(R Z7642 u64 64),(R Z916 u86 86)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5364,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u53 Z2725 53),(R (R Z5840 u48 48) u124 124),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4106 u120 120),(R Z7076 u80 80),(R u65 Z219 65)⟩,⟨Z1146,(R Z5053 u120 120),(R Z7762 u64 64),Z1146⟩,⟨Z1966,(R (R Z5472 u42 42) u91 91),Z1966,Z1966⟩,⟨(R u57 Z2928 57),Z6126,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4330 u42 42) u91 91),Z7263,(R Z488 u78 78)⟩,⟨Z1322,(R (R Z5146 u62 62) u86 86),Z1322,Z1322⟩,⟨Z2186,Z5572,Z2186,Z2186⟩,⟨(R Z3237 u61 61),Z6449,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4660 u48 48) u120 120),(R Z7438 u80 80),(R u14 Z669 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5251 u38 38) u48 48),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R (R Z2506 u80 80) u110 110),Z5720,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3543,(R Z6747 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R Z6941 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),Z4970,Z7665,(R Z969 u91 91)⟩,⟨Z1789,(R (R Z5400 u48 48) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R Z5859 u120 120),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z321,(R (R Z4162 u48 48) u86 86),(R Z7127 u64 64),Z321⟩,⟨Z1172,(R Z5072 u86 86),Z1172,Z1172⟩,⟨Z2009,(R (R Z5496 u91 91) u124 124),Z2009,Z2009⟩,⟨(R u121 Z2944 121),(R Z6236 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4478 u38 38),(R Z7302 u80 80),(R Z545 u91 91)⟩,⟨Z1358,(R (R (R Z5174 u48 48) u86 86) u120 120),Z1358,Z1358⟩,⟨Z2223,(R Z5654 u38 38),Z2223,Z2223⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6502,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z717,(R Z4686 u62 62),(R Z7461 u80 80),Z717⟩,⟨(R u32 Z1561 32),(R (R Z5275 u42 42) u62 62),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2598,(R (R Z5747 u120 120) u124 124),Z2598,Z2598⟩,⟨Z3594,(R Z6787 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,Z6995,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5005 u48 48),Z7692,(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5420 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),Z5958,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4194 u91 91),Z7186,(R u4 Z347 4)⟩,⟨(R u32 Z1197 32),(R (R Z5096 u86 86) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2055 u48 48),(R Z5527 u38 38),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3003 57),(R Z6292 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4530,Z7354,(R u68 Z587 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5191 u86 86) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2270,(R (R Z5676 u38 38) u120 120),Z2270,Z2270⟩,⟨Z3382,Z6606,Z3382,Z3382⟩⟩,⟨⟨Z748,(R Z4718 u120 120),Z7502,Z748⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5304 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2648,(R Z5774 u42 42),Z2648,Z2648⟩,⟨Z3642,(R Z6828 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3958 u120 120),Z7047,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z5028,(R Z7726 u64 64),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R (R (R Z5452 u38 38) u62 62) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2866,Z6038,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),(R Z4273 u42 42),Z7232,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R Z5127 u38 38) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z5548 u42 42) u124 124),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z3078 u64 64),(R Z6342 u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4582 u42 42) u62 62),(R Z7412 u80 80),(R u14 Z653 14)⟩,⟨Z1481,(R (R Z5218 u91 91) u120 120),Z1481,Z1481⟩,⟨(R u45 Z2413 45),(R (R Z5699 u38 38) u124 124),(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3491,(R Z6710 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4914 u48 48) u86 86),Z7578,(R u65 Z845 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5326 u91 91),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2677,(R (R Z5798 u48 48) u120 120),Z2677,Z2677⟩,⟨Z3722,Z6867,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z6920,(R u65 Z23 65)⟩,⟨Z935,Z4951,Z7646,Z935⟩,⟨Z1749,(R (R Z5375 u42 42) u48 48),Z1749,Z1749⟩,⟨(R u53 Z2731 53),(R (R Z5845 u48 48) u62 62),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4114 u62 62),Z7084,(R Z277 u86 86)⟩,⟨Z1153,(R Z5057 u86 86),(R (R Z7795 u64 64) u111 111),Z1153⟩,⟨(R Z1974 u110 110),(R (R Z5477 u91 91) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2932 121),Z6142,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,(R (R Z4362 u62 62) u91 91),(R Z7280 u111 111),Z493⟩,⟨Z1330,(R (R Z5152 u42 42) u86 86),Z1330,Z1330⟩,⟨Z2190,Z5576,Z2190,Z2190⟩,⟨Z3255,Z6457,Z3255,Z3255⟩⟩,⟨⟨Z705,(R (R Z4664 u48 48) u124 124),(R (R Z7443 u64 64) u80 80),Z705⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5258 u42 42),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5724,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3568,Z6767,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,Z6964,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z4976 u124 124),Z7671,(R u4 Z978 4)⟩,⟨Z1803,(R Z5405 u124 124),Z1803,Z1803⟩,⟨(R u117 Z2750 117),(R (R Z5863 u120 120) u124 124),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z328,(R Z4169 u86 86),Z7139,Z328⟩,⟨Z1177,(R (R Z5078 u42 42) u86 86),Z1177,Z1177⟩,⟨Z2022,(R (R Z5501 u62 62) u91 91),Z2022,Z2022⟩,⟨(R u57 Z2950 57),Z6253,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4493 u38 38),Z7332,(R u4 Z554 4)⟩,⟨Z1367,(R (R Z5179 u86 86) u120 120),Z1367,Z1367⟩,⟨Z2235,(R (R Z5660 u38 38) u124 124),Z2235,Z2235⟩,⟨Z3331,(R Z6530 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z721,(R Z4694 u120 120),(R (R Z7467 u64 64) u80 80),Z721⟩,⟨Z1566,(R Z5292 u48 48),Z1566,Z1566⟩,⟨Z2605,(R Z5752 u62 62),Z2605,Z2605⟩,⟨Z3614,Z6795,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3868,(R Z7000 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),Z5011,Z7698,(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5426 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),Z5982,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4213 u42 42),(R Z7192 u80 80),(R u68 Z361 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5101 u86 86) u91 91),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2060,(R Z5531 u38 38),Z2060,Z2060⟩,⟨(R u57 Z3013 57),(R Z6306 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u45 (R u14 Z603 14) 45),(R Z4544 u124 124),(R Z7361 u64 64),(R u45 (R u14 Z603 14) 45)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5197,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2281,(R (R Z5687 u38 38) u48 48),Z2281,Z2281⟩,⟨Z3390,Z6630,Z3390,Z3390⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z4725 u124 124),Z7512,(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 Z1607 32),(R Z5309 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2661,(R Z5778 u42 42),Z2661,Z2661⟩,⟨Z3651,Z6834,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4068,Z7057,(R u68 Z173 68)⟩,⟨Z1088,(R (R Z5039 u48 48) u124 124),Z7736,Z1088⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5458 u91 91),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R Z2881 u64 64),Z6054,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4293,Z7241,(R u65 Z424 65)⟩,⟨Z1288,(R (R Z5132 u38 38) u86 86),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5553,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3197,Z6354,Z3197,Z3197⟩⟩,⟨⟨(R u14 Z657 14),Z4598,(R Z7424 u80 80),(R u14 Z657 14)⟩,⟨Z1496,Z5224,Z1496,Z1496⟩,⟨(R u45 Z2417 45),(R (R Z5704 u38 38) u120 120),(R u45 Z2417 45),(R u45 Z2417 45)⟩,⟨Z3501,Z6725,Z3501,Z3501⟩⟩,⟨⟨Z859,(R (R Z4919 u62 62) u86 86),Z7592,Z859⟩,⟨Z1659,(R Z5336 u120 120),Z1659,Z1659⟩,⟨Z2683,(R Z5805 u62 62),Z2683,Z2683⟩,⟨Z3729,(R Z6883 u64 64),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z6895,(R u1 Z5 1)⟩,⟨Z892,(R Z4927 u42 42),Z7634,Z892⟩,⟨(R u65 Z1698 65),(R (R Z5353 u38 38) u42 42),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z5812 u62 62) u120 120),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z4086,(R Z7067 u64 64),(R u65 Z206 65)⟩,⟨Z1100,(R Z5044 u124 124),(R Z7751 u111 111),Z1100⟩,⟨(R u117 Z1913 117),(R Z5463 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),(R Z6092 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z436,(R Z4304 u124 124),(R Z7247 u64 64),Z436⟩,⟨Z1313,(R (R Z5137 u38 38) u86 86),Z1313,Z1313⟩,⟨Z2176,Z5558,Z2176,Z2176⟩,⟨(R Z3208 u110 110),Z6402,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4611 u124 124),(R Z7429 u80 80),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 Z1501 32),Z5230,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2426 u48 48),(R Z5711 u42 42),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3530,Z6737,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z6931 u64 64),(R u65 Z29 65)⟩,⟨Z947,(R Z4960 u91 91),Z7652,Z947⟩,⟨Z1762,(R Z5381 u42 42),Z1762,Z1762⟩,⟨(R u117 Z2738 117),(R (R Z5851 u48 48) u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z302,(R (R Z4130 u86 86) u91 91),Z7109,Z302⟩,⟨Z1160,(R (R Z5063 u42 42) u86 86),(R Z7830 u111 111),Z1160⟩,⟨Z1984,(R (R Z5489 u48 48) u91 91),Z1984,Z1984⟩,⟨(R u121 Z2937 121),Z6193,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z523,Z4398,(R Z7295 u80 80),Z523⟩,⟨Z1338,(R (R Z5158 u48 48) u86 86),Z1338,Z1338⟩,⟨Z2202,(R (R Z5581 u120 120) u124 124),Z2202,Z2202⟩,⟨(R Z3263 u111 111),(R Z6481 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z710,Z4673,(R Z7451 u80 80),Z710⟩,⟨(R u32 Z1554 32),(R Z5265 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5737 u48 48),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,Z6777,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,Z6977,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4995 u38 38) u48 48),(R Z7685 u111 111),(R u4 Z987 4)⟩,⟨Z1815,(R (R Z5412 u120 120) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2757 53),(R Z5868 u62 62),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,(R (R Z4178 u86 86) u124 124),(R Z7172 u64 64),Z334⟩,⟨Z1182,(R Z5087 u86 86),Z1182,Z1182⟩,⟨(R Z2028 u111 111),(R (R (R Z5506 u62 62) u91 91) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2980 121),Z6270,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4503 u38 38) u124 124),(R Z7342 u64 64),(R u4 Z563 4)⟩,⟨(R u32 Z1400 32),(R (R Z5184 u86 86) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2240 u111 111),(R (R (R Z5668 u38 38) u42 42) u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3341,Z6545,Z3341,Z3341⟩⟩,⟨⟨Z728,Z4706,(R (R Z7476 u80 80) u111 111),Z728⟩,⟨Z1572,(R Z5297 u48 48),Z1572,Z1572⟩,⟨Z2611,(R (R Z5759 u42 42) u62 62),Z2611,Z2611⟩,⟨Z3620,Z6819,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R Z7034 u111 111),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R (R Z5019 u42 42) u62 62),(R Z7704 u64 64),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R (R Z5444 u38 38) u42 42) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),Z6002,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4240 u120 120),(R (R Z7199 u80 80) u111 111),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R (R Z5108 u48 48) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R Z5539 u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3039 121),(R Z6316 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z639,(R (R Z4564 u42 42) u48 48),(R Z7387 u64 64),Z639⟩,⟨(R Z1472 u61 61),(R Z5206 u62 62),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2293 u124 124),(R (R Z5692 u38 38) u48 48),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3427,Z6654,Z3427,Z3427⟩⟩,⟨⟨(R u32 Z766 32),(R Z4905 u86 86),(R Z7530 u64 64),(R u32 Z766 32)⟩,⟨(R u32 Z1614 32),(R Z5316 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2667,(R (R (R Z5783 u42 42) u120 120) u124 124),Z2667,Z2667⟩,⟨Z3690,(R Z6845 u111 111),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,Z6905,(R u1 Z13 1)⟩,⟨(R Z913 u86 86),Z4936,Z7638,(R Z913 u86 86)⟩,⟨Z1712,(R (R Z5360 u38 38) u124 124),Z1712,Z1712⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5816 u62 62),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z4098,(R Z7072 u80 80),(R u65 Z213 65)⟩,⟨Z1134,(R Z5049 u62 62),Z7757,Z1134⟩,⟨Z1957,(R (R (R Z5469 u42 42) u91 91) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2921 57),(R Z6110 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z476,(R (R Z4322 u38 38) u91 91),(R Z7256 u64 64),Z476⟩,⟨Z1317,(R Z5143 u86 86),Z1317,Z1317⟩,⟨(R Z2183 u110 110),(R (R Z5569 u48 48) u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6426,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z666 14),Z4618,(R Z7434 u80 80),(R u14 Z666 14)⟩,⟨(R u14 Z1508 14),Z5234,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R Z5715 u42 42) u62 62),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,⟨Z3538,Z6742,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z6937 u80 80),(R u65 Z33 65)⟩,⟨Z966,(R (R Z4964 u62 62) u91 91),Z7658,Z966⟩,⟨Z1782,(R Z5388 u62 62),Z1782,Z1782⟩,⟨(R u117 Z2742 117),Z5856,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z311,(R Z4148 u86 86),Z7118,Z311⟩,⟨Z1165,(R (R Z5069 u86 86) u120 120),(R (R Z7852 u64 64) u111 111),Z1165⟩,⟨Z2003,(R (R Z5493 u48 48) u91 91),Z2003,Z2003⟩,⟨(R u121 Z2941 121),(R Z6222 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z541,(R Z4411 u124 124),(R Z7299 u80 80),Z541⟩,⟨Z1347,(R Z5164 u86 86),Z1347,Z1347⟩,⟨Z2215,(R Z5585 u124 124),Z2215,Z2215⟩,⟨(R (R Z3313 u96 96) u124 124),Z6494,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z714,(R Z4679 u120 120),(R (R Z7458 u80 80) u111 111),Z714⟩,⟨(R u32 Z1558 32),(R Z5271 u42 42),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2582,(R Z5744 u124 124),Z2582,Z2582⟩,⟨Z3589,(R Z6783 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,Z6985,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5000 u38 38) u62 62),Z7689,(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5416 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),(R (R Z5872 u62 62) u124 124),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4186 u86 86),Z7179,(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),(R (R (R Z5092 u42 42) u86 86) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2040,(R (R Z5522 u38 38) u42 42),Z2040,Z2040⟩,⟨(R u57 Z3000 57),(R Z6282 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4518,Z7351,(R u68 Z580 68)⟩,⟨(R u32 Z1413 32),(R (R (R Z5188 u62 62) u86 86) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z5673 u38 38) u48 48),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3355,(R Z6568 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z742,(R (R Z4714 u62 62) u120 120),(R (R (R Z7487 u64 64) u80 80) u111 111),Z742⟩,⟨Z1595,(R Z5301 u62 62),Z1595,Z1595⟩,⟨Z2635,(R (R (R Z5771 u42 42) u48 48) u124 124),Z2635,Z2635⟩,⟨Z3637,Z6824,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3930,(R Z7038 u80 80),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z5025 u120 120),(R Z7715 u111 111),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R (R Z5449 u38 38) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),Z6022,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4250,Z7227,(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R (R Z5112 u86 86) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2081 u120 120),(R (R Z5544 u42 42) u48 48),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3074 u64 64),(R Z6330 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4576 u42 42) u120 120),(R Z7400 u80 80),(R (R Z649 u78 78) u109 109)⟩,⟨Z1476,(R Z5213 u91 91),Z1476,Z1476⟩,⟨(R u46 (R u45 Z2299 45) 46),(R (R Z5696 u38 38) u62 62),(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,⟨Z3467,Z6682,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z814 1),(R Z4910 u86 86),Z7569,(R u1 Z814 1)⟩,⟨(R u32 Z1623 32),(R (R Z5323 u91 91) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2673,(R (R Z5787 u42 42) u124 124),Z2673,Z2673⟩,⟨Z3716,(R Z6853 u111 111),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R Z6914 u111 111),(R u65 Z20 65)⟩,⟨Z917,(R Z4945 u48 48),Z7643,Z917⟩,⟨Z1743,(R Z5370 u124 124),Z1743,Z1743⟩,⟨(R u53 Z2726 53),(R (R Z5841 u48 48) u62 62),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z225,(R Z4108 u120 120),(R (R Z7079 u80 80) u111 111),Z225⟩,⟨Z1150,(R (R Z5054 u62 62) u124 124),(R Z7766 u111 111),Z1150⟩,⟨Z1969,(R (R Z5474 u48 48) u91 91),Z1969,Z1969⟩,⟨(R (R u57 Z2929 57) u61 61),Z6129,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z490,(R (R Z4344 u48 48) u91 91),(R Z7264 u64 64),Z490⟩,⟨Z1325,(R Z5147 u86 86),Z1325,Z1325⟩,⟨(R Z2187 u110 110),(R Z5573 u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3242,Z6450,Z3242,Z3242⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4661 u48 48) u124 124),(R Z7439 u80 80),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u14 Z1517 14),(R (R Z5254 u38 38) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2507,(R Z5721 u120 120),Z2507,Z2507⟩,⟨Z3563,(R Z6749 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R (R Z6943 u80 80) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4972 u48 48),(R Z7666 u64 64),Z970⟩,⟨Z1790,(R (R Z5401 u48 48) u62 62),Z1790,Z1790⟩,⟨(R u117 Z2747 117),(R (R Z5860 u62 62) u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z322,(R Z4165 u86 86),Z7128,Z322⟩,⟨Z1174,(R (R Z5073 u86 86) u91 91),Z1174,Z1174⟩,⟨Z2010,(R (R Z5497 u62 62) u91 91),Z2010,Z2010⟩,⟨(R u121 Z2945 121),Z6238,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R (R Z4486 u38 38) u48 48),(R (R Z7304 u80 80) u111 111),Z546⟩,⟨Z1363,(R (R (R Z5175 u48 48) u86 86) u124 124),Z1363,Z1363⟩,⟨Z2224,(R (R Z5656 u38 38) u48 48),Z2224,Z2224⟩,⟨Z3317,Z6506,Z3317,Z3317⟩⟩,⟨⟨Z718,Z4690,(R Z7462 u80 80),Z718⟩,⟨(R u32 Z1562 32),(R Z5278 u48 48),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2599,(R (R Z5748 u62 62) u120 120),Z2599,Z2599⟩,⟨Z3595,(R (R Z6790 u80 80) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,Z6996,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z5008 u120 120),(R Z7694 u111 111),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R (R Z5421 u42 42) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),Z5966,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4198,(R Z7187 u64 64),(R u4 Z351 4)⟩,⟨(R u32 Z1200 32),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z5528 u38 38) u120 120),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z3010 57),(R Z6294 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4533,Z7356,(R u68 Z592 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5192 u62 62) u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2272,(R (R Z5677 u38 38) u124 124),Z2272,Z2272⟩,⟨Z3385,(R Z6618 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4721 u62 62) u124 124),Z7503,(R Z752 u80 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5305 u62 62),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2649,(R (R Z5775 u42 42) u120 120),Z2649,Z2649⟩,⟨Z3644,Z6829,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4052 u86 86),(R Z7050 u111 111),(R u68 Z170 68)⟩,⟨(R Z1070 u86 86),(R Z5036 u48 48),(R (R Z7731 u64 64) u111 111),(R Z1070 u86 86)⟩,⟨Z1871,(R (R Z5453 u38 38) u91 91),Z1871,Z1871⟩,⟨Z2871,Z6040,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z418 65),(R Z4274 u42 42),(R Z7235 u111 111),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5128 u38 38) u42 42) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),(R (R Z5549 u42 42) u62 62),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6346 u64 64) u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4586 u42 42),(R Z7417 u80 80),(R u14 Z654 14)⟩,⟨Z1485,(R (R Z5220 u62 62) u91 91),Z1485,Z1485⟩,⟨(R u45 Z2414 45),(R (R Z5700 u38 38) u62 62),(R u45 Z2414 45),(R u45 Z2414 45)⟩,⟨Z3495,(R Z6712 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z849 65),(R Z4915 u86 86),Z7579,(R u65 Z849 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5330 u42 42),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2678,(R (R Z5799 u48 48) u124 124),Z2678,Z2678⟩,⟨Z3725,(R Z6873 u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,Z6922,(R u65 Z24 65)⟩,⟨Z938,(R Z4952 u91 91),Z7647,Z938⟩,⟨Z1750,(R Z5376 u42 42),Z1750,Z1750⟩,⟨(R u53 Z2732 53),(R (R (R Z5847 u48 48) u120 120) u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4116 u62 62),Z7087,(R (R Z279 u78 78) u86 86)⟩,⟨Z1154,(R (R Z5058 u86 86) u91 91),(R Z7796 u64 64),Z1154⟩,⟨(R Z1975 u110 110),(R (R Z5478 u91 91) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2933 121),Z6146,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,(R Z4366 u91 91),(R Z7282 u64 64),Z512⟩,⟨Z1331,(R (R (R Z5153 u42 42) u86 86) u120 120),Z1331,Z1331⟩,⟨Z2193,(R Z5577 u120 120),Z2193,Z2193⟩,⟨(R Z3258 u111 111),Z6458,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z706,(R (R Z4665 u48 48) u62 62),(R Z7444 u80 80),Z706⟩,⟨(R (R Z1549 u78 78) u96 96),Z5259,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5733 u48 48),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3570,Z6768,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R Z6968 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R Z4977 u62 62),(R Z7672 u64 64),(R u4 Z980 4)⟩,⟨Z1805,(R Z5408 u120 120),Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R (R Z5864 u62 62) u120 120),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z329,(R (R Z4173 u86 86) u120 120),Z7143,Z329⟩,⟨Z1178,(R Z5082 u86 86),Z1178,Z1178⟩,⟨(R Z2024 u111 111),(R Z5502 u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2955 57),Z6254,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4496 u38 38),Z7333,(R u4 Z555 4)⟩,⟨Z1394,(R (R Z5180 u86 86) u124 124),Z1394,Z1394⟩,⟨(R Z2236 u111 111),(R (R Z5661 u38 38) u62 62),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3333,Z6533,Z3333,Z3333⟩⟩,⟨⟨Z722,(R Z4697 u124 124),(R Z7468 u80 80),Z722⟩,⟨Z1568,(R Z5293 u48 48),Z1568,Z1568⟩,⟨Z2607,(R (R Z5754 u42 42) u48 48),Z2607,Z2607⟩,⟨Z3615,Z6798,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R Z7006 u111 111),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R (R Z5014 u42 42) u48 48),Z7699,(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R (R Z5427 u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),Z5986,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4214 u42 42),(R Z7193 u80 80),(R u68 Z366 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5103 u38 38) u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2061,(R Z5532 u42 42),Z2061,Z2061⟩,⟨(R u57 Z3014 57),(R Z6309 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u45 (R u14 Z606 14) 45),(R Z4548 u62 62),(R Z7367 u111 111),(R u45 (R u14 Z606 14) 45)⟩,⟨Z1447,Z5199,Z1447,Z1447⟩,⟨(R Z2289 u124 124),(R (R Z5688 u38 38) u48 48),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3417,Z6634,Z3417,Z3417⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z4726 u124 124),Z7513,(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 Z1608 32),(R (R Z5310 u62 62) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2662,(R (R Z5779 u42 42) u120 120),Z2662,Z2662⟩,⟨Z3684,Z6837,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4078,Z7058,(R u68 Z174 68)⟩,⟨Z1090,(R (R Z5040 u48 48) u62 62),(R Z7740 u64 64),Z1090⟩,⟨(R u117 Z1900 117),(R Z5459 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2882,Z6061,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z427 65),(R Z4298 u120 120),Z7242,(R u65 Z427 65)⟩,⟨Z1290,(R (R Z5133 u38 38) u86 86),Z1290,Z1290⟩,⟨(R u121 Z2125 121),Z5554,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3199,Z6358,Z3199,Z3199⟩⟩,⟨⟨(R u14 Z658 14),Z4601,(R Z7425 u80 80),(R u14 Z658 14)⟩,⟨Z1497,(R Z5225 u42 42),Z1497,Z1497⟩,⟨Z2418,(R (R (R Z5705 u38 38) u62 62) u124 124),Z2418,Z2418⟩,⟨Z3503,Z6726,Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z4920 u86 86),(R Z7596 u64 64),Z864⟩,⟨(R u1 Z1663 1),(R Z5337 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,Z5806,Z2684,Z2684⟩,⟨Z3730,Z6884,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R Z6898 u111 111),(R u1 Z6 1)⟩,⟨Z899,(R Z4930 u48 48),Z7635,Z899⟩,⟨(R u65 Z1700 65),(R Z5354 u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),(R Z5813 u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4088,(R Z7068 u80 80),(R u65 Z207 65)⟩,⟨Z1101,Z5046,Z7752,Z1101⟩,⟨(R Z1919 u109 109),(R (R Z5464 u42 42) u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2917 57),Z6094,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,(R Z4306 u62 62),Z7250,Z440⟩,⟨Z1314,(R (R Z5138 u42 42) u86 86),Z1314,Z1314⟩,⟨Z2177,(R Z5566 u48 48),Z2177,Z2177⟩,⟨(R Z3209 u110 110),Z6406,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4612 u124 124),(R (R Z7431 u80 80) u111 111),(R u14 Z663 14)⟩,⟨(R u32 Z1502 32),(R Z5231 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2497,(R Z5712 u42 42),Z2497,Z2497⟩,⟨Z3531,Z6738,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3791,(R Z6934 u80 80),(R u65 Z30 65)⟩,⟨Z950,(R Z4961 u91 91),Z7654,Z950⟩,⟨Z1763,(R Z5383 u48 48),Z1763,Z1763⟩,⟨(R u117 Z2739 117),(R (R Z5852 u48 48) u62 62),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z303,(R Z4133 u86 86),Z7112,Z303⟩,⟨Z1161,(R Z5064 u86 86),(R (R Z7831 u64 64) u111 111),Z1161⟩,⟨Z1986,(R (R (R Z5490 u48 48) u91 91) u120 120),Z1986,Z1986⟩,⟨(R u121 Z2938 121),Z6206,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z526,(R Z4406 u120 120),(R Z7296 u80 80),Z526⟩,⟨Z1339,(R (R Z5161 u86 86) u120 120),Z1339,Z1339⟩,⟨Z2207,(R (R Z5582 u62 62) u120 120),Z2207,Z2207⟩,⟨Z3293,Z6486,Z3293,Z3293⟩⟩,⟨⟨Z711,Z4676,(R (R Z7452 u64 64) u80 80),Z711⟩,⟨(R u32 Z1555 32),(R Z5266 u62 62),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2560,(R Z5739 u120 120),Z2560,Z2560⟩,⟨Z3578,(R Z6778 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,(R Z6979 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4996 u38 38),(R (R Z7686 u64 64) u111 111),(R u4 Z989 4)⟩,⟨Z1816,(R (R Z5413 u62 62) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2760 53),(R (R (R Z5869 u62 62) u120 120) u124 124),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4179 u86 86) u124 124),(R Z7173 u80 80),(R u4 Z335 4)⟩,⟨(R u32 Z1184 32),(R (R Z5088 u86 86) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2029 u111 111),(R (R Z5507 u91 91) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2981 121),Z6272,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4504 u38 38) u124 124),Z7343,(R u4 Z564 4)⟩,⟨(R u32 Z1401 32),(R (R Z5185 u62 62) u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2241 u111 111),(R (R (R Z5669 u38 38) u42 42) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,Z6549,Z3351,Z3351⟩⟩,⟨⟨Z729,Z4708,(R Z7477 u80 80),Z729⟩,⟨Z1573,Z5298,Z1573,Z1573⟩,⟨Z2613,(R Z5760 u42 42),Z2613,Z2613⟩,⟨Z3632,Z6820,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R (R Z7035 u64 64) u111 111),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R Z5020 u42 42),(R Z7711 u64 64),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R (R Z5445 u38 38) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),Z6006,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4242 u124 124),(R Z7200 u80 80),(R Z384 u80 80)⟩,⟨(R u57 Z1242 57),(R Z5109 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R Z5540 u62 62),Z2078,Z2078⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6318 u80 80),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4566 u42 42),(R Z7395 u111 111),(R Z646 u78 78)⟩,⟨(R Z1473 u61 61),Z5207,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2294 u124 124),(R Z5693 u38 38),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3428,(R Z6662 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R Z4906 u86 86) u91 91),(R (R Z7565 u64 64) u111 111),(R u32 (R u14 Z770 14) 32)⟩,⟨(R u32 Z1617 32),(R (R Z5317 u42 42) u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2668,(R (R (R Z5784 u42 42) u62 62) u120 120),Z2668,Z2668⟩,⟨Z3691,Z6846,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,Z6906,(R u1 Z14 1)⟩,⟨Z914,(R Z4937 u91 91),(R Z7640 u111 111),Z914⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5362 u38 38),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u53 Z2721 53),(R Z5838 u48 48),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4102,(R Z7073 u80 80),(R u65 Z214 65)⟩,⟨Z1135,(R (R Z5051 u120 120) u124 124),(R Z7758 u64 64),Z1135⟩,⟨Z1962,(R (R (R Z5470 u42 42) u91 91) u124 124),Z1962,Z1962⟩,⟨(R u57 Z2922 57),Z6114,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z482,(R Z4328 u91 91),Z7259,Z482⟩,⟨Z1319,(R (R Z5144 u86 86) u120 120),Z1319,Z1319⟩,⟨(R Z2184 u110 110),(R (R Z5570 u48 48) u62 62),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6442,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4653 u48 48),(R Z7435 u80 80),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u32 Z1511 32),(R (R Z5248 u38 38) u42 42),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),(R Z5718 u48 48),(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,⟨Z3539,(R Z6745 u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z6939 u80 80),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z4965 u91 91),(R Z7659 u64 64),(R Z967 u91 91)⟩,⟨Z1787,Z5389,Z1787,Z1787⟩,⟨(R u117 Z2743 117),(R (R Z5857 u120 120) u124 124),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z315,(R (R Z4150 u42 42) u86 86),Z7119,Z315⟩,⟨Z1166,(R (R Z5070 u86 86) u124 124),Z1166,Z1166⟩,⟨Z2004,(R Z5494 u91 91),Z2004,Z2004⟩,⟨(R u121 Z2942 121),Z6226,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4414 u62 62),(R Z7300 u80 80),(R Z543 u91 91)⟩,⟨Z1349,(R (R Z5172 u48 48) u86 86),Z1349,Z1349⟩,⟨Z2217,(R Z5586 u62 62),Z2217,Z2217⟩,⟨(R (R Z3314 u96 96) u120 120),Z6497,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z715,(R Z4681 u124 124),(R Z7459 u80 80),Z715⟩,⟨(R u32 Z1559 32),(R (R Z5273 u42 42) u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2583,(R Z5745 u62 62),Z2583,Z2583⟩,⟨Z3591,(R Z6784 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,Z6986,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5001 u38 38),Z7690,(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5417 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2805 u86 86) u120 120),Z5914,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4188 u86 86),Z7182,(R u4 Z345 4)⟩,⟨(R u32 Z1193 32),(R (R Z5093 u86 86) u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5523 u38 38),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3001 57),(R Z6284 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4520,(R Z7352 u64 64),(R u68 Z581 68)⟩,⟨Z1418,(R (R Z5189 u86 86) u120 120),Z1418,Z1418⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5674 u38 38),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3357,(R Z6592 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z743,(R (R Z4716 u62 62) u120 120),(R (R Z7488 u64 64) u80 80),Z743⟩,⟨Z1599,Z5302,Z1599,Z1599⟩,⟨Z2639,(R (R (R Z5772 u42 42) u48 48) u62 62),Z2639,Z2639⟩,⟨Z3639,(R Z6826 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3950,Z7042,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z5026 u124 124),(R Z7720 u111 111),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5450 u38 38) u91 91) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R Z6028 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4252,Z7228,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R (R Z5113 u62 62) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2082 u120 120),(R Z5546 u42 42),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3075 u64 64),(R (R Z6338 u80 80) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4577 u42 42) u124 124),(R Z7401 u80 80),(R (R Z650 u78 78) u109 109)⟩,⟨Z1478,(R (R Z5215 u48 48) u91 91),Z1478,Z1478⟩,⟨(R (R u45 Z2321 45) u61 61),(R Z5697 u38 38),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3488,(R Z6702 u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4911 u42 42) u86 86),Z7576,(R u65 Z840 65)⟩,⟨(R u32 Z1627 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2674,(R (R Z5788 u42 42) u62 62),Z2674,Z2674⟩,⟨Z3719,Z6857,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z6916 u64 64),(R u65 Z21 65)⟩,⟨Z922,(R Z4948 u120 120),Z7644,Z922⟩,⟨Z1744,(R Z5371 u62 62),Z1744,Z1744⟩,⟨(R u53 Z2728 53),(R (R Z5843 u48 48) u120 120),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,(R Z4110 u124 124),(R Z7080 u80 80),Z228⟩,⟨Z1151,(R Z5055 u124 124),(R (R Z7767 u64 64) u111 111),Z1151⟩,⟨(R Z1971 u110 110),(R Z5475 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2930 121),Z6130,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4356 u91 91) u120 120),Z7272,(R Z491 u78 78)⟩,⟨Z1326,(R (R (R Z5150 u42 42) u48 48) u86 86),Z1326,Z1326⟩,⟨(R Z2188 u110 110),(R Z5574 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3244,Z6453,Z3244,Z3244⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z4662 u48 48) u124 124),(R (R Z7441 u80 80) u111 111),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1533,(R (R Z5255 u38 38) u124 124),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5722 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3564,Z6759,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R Z6944 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z4974,Z7667,(R u4 Z973 4)⟩,⟨Z1799,Z5403,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R Z5861 u124 124),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z323,(R Z4166 u86 86),Z7135,Z323⟩,⟨Z1175,(R Z5074 u86 86),Z1175,Z1175⟩,⟨Z2013,(R Z5498 u91 91),Z2013,Z2013⟩,⟨Z2946,Z6246,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R Z4490 u38 38),(R Z7305 u80 80),(R u4 Z548 4)⟩,⟨Z1364,(R (R (R Z5176 u48 48) u62 62) u86 86),Z1364,Z1364⟩,⟨Z2225,(R Z5657 u38 38),Z2225,Z2225⟩,⟨Z3318,Z6514,Z3318,Z3318⟩⟩,⟨⟨Z719,Z4692,(R (R Z7465 u80 80) u111 111),Z719⟩,⟨(R u32 Z1563 32),(R Z5281 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2601,(R (R Z5750 u62 62) u124 124),Z2601,Z2601⟩,⟨Z3596,(R Z6791 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3864,(R Z6998 u111 111),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z5009 u124 124),Z7695,(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R (R Z5424 u48 48) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2809 53),(R Z5970 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4206 u38 38),(R Z7190 u80 80),(R u4 Z352 4)⟩,⟨(R u32 Z1202 32),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2057,(R (R Z5529 u38 38) u124 124),Z2057,Z2057⟩,⟨(R u57 Z3011 57),(R Z6298 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,Z4536,(R Z7359 u111 111),Z599⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5193 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2275,(R (R Z5678 u38 38) u62 62),Z2275,Z2275⟩,⟨Z3386,Z6622,Z3386,Z3386⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4722 u62 62) u124 124),(R Z7509 u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R Z1603 u96 96),(R (R Z5307 u120 120) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2658,(R (R Z5776 u42 42) u124 124),Z2658,Z2658⟩,⟨Z3645,Z6830,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4062 u91 91),(R Z7053 u80 80),(R u68 Z171 68)⟩,⟨Z1077,(R Z5037 u48 48),(R Z7732 u64 64),Z1077⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z5454 u42 42) u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2878,(R Z6042 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4275 u42 42),(R Z7237 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5129 u38 38) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z5550 u42 42),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6348 u64 64) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4588 u42 42),(R Z7418 u80 80),(R u14 Z655 14)⟩,⟨Z1487,(R Z5221 u91 91),Z1487,Z1487⟩,⟨(R u45 Z2415 45),(R (R (R Z5702 u38 38) u120 120) u124 124),(R u45 Z2415 45),(R u45 Z2415 45)⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4917 u86 86) u120 120),Z7582,(R u65 Z851 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5333 u48 48),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2679,(R (R Z5800 u48 48) u62 62),Z2679,Z2679⟩,⟨Z3726,(R Z6881 u111 111),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,Z6923,(R u65 Z25 65)⟩,⟨Z940,(R (R Z4954 u38 38) u91 91),(R Z7649 u111 111),Z940⟩,⟨Z1755,(R (R Z5378 u42 42) u120 120),Z1755,Z1755⟩,⟨(R u53 Z2735 53),(R (R (R Z5848 u48 48) u62 62) u120 120),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4122 u86 86),Z7093,(R (R Z280 u78 78) u86 86)⟩,⟨Z1155,(R Z5059 u86 86),(R (R Z7816 u64 64) u111 111),Z1155⟩,⟨(R Z1976 u110 110),(R (R Z5479 u62 62) u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2934 121),Z6162,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z514,(R Z4368 u91 91),(R Z7290 u111 111),Z514⟩,⟨Z1335,(R (R (R Z5154 u42 42) u86 86) u124 124),Z1335,Z1335⟩,⟨Z2194,(R Z5578 u124 124),Z2194,Z2194⟩,⟨Z3259,Z6462,Z3259,Z3259⟩⟩,⟨⟨Z707,(R (R Z4667 u48 48) u62 62),(R Z7447 u80 80),Z707⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5261 u48 48),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5734 u48 48) u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3572,Z6769,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,Z6972,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z4978,(R Z7675 u111 111),(R u4 Z982 4)⟩,⟨Z1808,(R Z5409 u124 124),Z1808,Z1808⟩,⟨(R u117 Z2752 117),(R Z5865 u120 120),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,(R (R Z4174 u86 86) u120 120),Z7161,Z330⟩,⟨Z1179,(R (R Z5084 u86 86) u120 120),Z1179,Z1179⟩,⟨(R Z2025 u111 111),(R (R (R Z5503 u91 91) u120 120) u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2977 121),Z6256,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4498 u38 38) u120 120),Z7334,(R u4 Z557 4)⟩,⟨(R u32 Z1395 32),(R (R Z5181 u62 62) u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2237 u111 111),(R (R Z5663 u38 38) u42 42),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3335,Z6537,Z3335,Z3335⟩⟩,⟨⟨Z723,(R Z4701 u62 62),(R (R Z7471 u80 80) u111 111),Z723⟩,⟨Z1569,(R (R Z5294 u48 48) u120 120),Z1569,Z1569⟩,⟨Z2608,(R Z5755 u42 42),Z2608,Z2608⟩,⟨Z3616,(R Z6803 u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R Z7008 u64 64),(R u4 Z158 4)⟩,⟨Z1018,(R Z5015 u42 42),Z7700,Z1018⟩,⟨(R u4 Z1838 4),(R (R Z5428 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),Z5989,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4220,(R Z7195 u80 80),(R u68 Z367 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5104 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2065,Z5533,Z2065,Z2065⟩,⟨(R u57 Z3015 57),(R Z6310 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u45 (R u14 Z609 14) 45),Z4550,Z7381,(R u45 (R u14 Z609 14) 45)⟩,⟨(R Z1469 u61 61),(R Z5201 u48 48),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2290,(R (R (R Z5689 u38 38) u48 48) u120 120),Z2290,Z2290⟩,⟨Z3418,(R Z6642 u111 111),Z3418,Z3418⟩⟩,⟨⟨(R Z757 u111 111),(R Z4730 u62 62),Z7520,(R Z757 u111 111)⟩,⟨(R u32 Z1609 32),(R Z5311 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2663,(R (R Z5780 u42 42) u124 124),Z2663,Z2663⟩,⟨Z3686,(R Z6838 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4080,Z7062,(R u1 Z176 1)⟩,⟨Z1093,(R Z5041 u48 48),(R Z7745 u111 111),Z1093⟩,⟨(R u117 Z1903 117),(R (R Z5460 u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2883 u64 64),Z6078,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4301 u124 124),Z7243,(R u65 Z428 65)⟩,⟨Z1302,(R (R (R Z5134 u38 38) u86 86) u120 120),Z1302,Z1302⟩,⟨Z2164,(R Z5555 u120 120),Z2164,Z2164⟩,⟨(R Z3205 u110 110),Z6361,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4604,(R Z7426 u80 80),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1498,Z5226,Z1498,Z1498⟩,⟨Z2419,(R (R Z5706 u38 38) u124 124),Z2419,Z2419⟩,⟨Z3505,Z6732,Z3505,Z3505⟩⟩,⟨⟨Z882,(R Z4922 u91 91),Z7599,Z882⟩,⟨(R u65 Z1689 65),(R Z5338 u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2690,(R Z5807 u120 120),Z2690,Z2690⟩,⟨Z3732,Z6885,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z6901,(R u1 Z7 1)⟩,⟨Z905,(R Z4933 u120 120),Z7636,Z905⟩,⟨(R u65 Z1703 65),(R (R Z5356 u38 38) u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2716 u124 124),(R (R Z5814 u62 62) u124 124),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4094 u48 48),(R Z7070 u80 80),(R u65 Z208 65)⟩,⟨Z1102,(R Z5047 u120 120),(R Z7753 u64 64),Z1102⟩,⟨Z1951,(R (R (R Z5466 u42 42) u48 48) u91 91),Z1951,Z1951⟩,⟨(R u57 Z2918 57),Z6102,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4310,Z7252,(R Z464 u42 42)⟩,⟨Z1315,(R Z5139 u86 86),Z1315,Z1315⟩,⟨Z2178,(R Z5567 u48 48),Z2178,Z2178⟩,⟨Z3211,Z6409,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z664 14),(R Z4613 u62 62),(R Z7432 u80 80),(R u14 Z664 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5232 u124 124),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z5713 u42 42) u120 120),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3534,Z6739,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R Z6935 u80 80),(R u65 Z31 65)⟩,⟨Z956,(R (R Z4962 u91 91) u120 120),Z7655,Z956⟩,⟨Z1765,(R Z5386 u120 120),Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R Z5853 u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z304,(R Z4134 u86 86),Z7116,Z304⟩,⟨Z1163,(R (R Z5066 u48 48) u86 86),(R Z7832 u64 64),Z1163⟩,⟨Z1995,(R (R (R Z5491 u48 48) u91 91) u124 124),Z1995,Z1995⟩,⟨(R u121 Z2939 121),Z6210,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z532,(R Z4409 u124 124),(R Z7297 u80 80),Z532⟩,⟨Z1340,(R (R Z5162 u86 86) u124 124),Z1340,Z1340⟩,⟨Z2210,(R Z5583 u120 120),Z2210,Z2210⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z6489 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z712,(R Z4677 u120 120),(R Z7455 u80 80),Z712⟩,⟨(R u32 Z1556 32),(R Z5268 u42 42),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2576,(R Z5741 u62 62),Z2576,Z2576⟩,⟨Z3579,(R Z6781 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,Z6980,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4998 u38 38) u120 120),(R Z7687 u64 64),(R u4 Z990 4)⟩,⟨Z1817,(R Z5414 u120 120),Z1817,Z1817⟩,⟨(R u117 Z2784 117),(R (R Z5870 u120 120) u124 124),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4182 u62 62) u86 86),Z7176,(R u4 Z339 4)⟩,⟨Z1186,(R (R (R Z5090 u38 38) u86 86) u91 91),Z1186,Z1186⟩,⟨Z2030,(R (R Z5508 u62 62) u91 91),Z2030,Z2030⟩,⟨(R u121 Z2982 121),Z6274,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4506 u38 38) u62 62),Z7344,(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),(R Z5186 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2242,(R (R (R Z5670 u38 38) u42 42) u62 62),Z2242,Z2242⟩,⟨Z3352,(R Z6557 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z730,(R (R Z4709 u120 120) u124 124),(R (R Z7478 u64 64) u80 80),Z730⟩,⟨Z1593,(R Z5299 u120 120),Z1593,Z1593⟩,⟨Z2623,(R (R Z5769 u42 42) u48 48),Z2623,Z2623⟩,⟨Z3633,Z6821,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R Z7036 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R Z5022 u48 48),Z7712,(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),(R (R (R Z5447 u38 38) u48 48) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),Z6010,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,(R Z4245 u62 62),(R (R Z7201 u64 64) u80 80),Z387⟩,⟨(R u57 Z1248 57),(R Z5110 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z5541,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3072,(R Z6322 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4569 u42 42),(R (R Z7396 u64 64) u111 111),(R (R Z647 u78 78) u109 109)⟩,⟨Z1474,(R (R Z5210 u38 38) u91 91),Z1474,Z1474⟩,⟨(R u46 (R u45 Z2296 45) 46),(R (R Z5694 u38 38) u120 120),(R u46 (R u45 Z2296 45) 46),(R u46 (R u45 Z2296 45) 46)⟩,⟨Z3462,Z6666,Z3462,Z3462⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4907 u86 86),Z7567,(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1618 32),(R (R Z5320 u48 48) u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2671,(R (R Z5785 u42 42) u120 120),Z2671,Z2671⟩,⟨Z3692,(R Z6847 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z6907,(R u1 Z15 1)⟩,⟨(R Z915 u86 86),(R Z4942 u42 42),Z7641,(R Z915 u86 86)⟩,⟨(R Z1736 u42 42),(R Z5363 u42 42),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2724 53),(R (R Z5839 u48 48) u120 120),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4104,(R Z7075 u80 80),(R u65 Z218 65)⟩,⟨Z1137,(R (R Z5052 u62 62) u120 120),(R Z7760 u111 111),Z1137⟩,⟨Z1963,(R (R (R Z5471 u42 42) u62 62) u91 91),Z1963,Z1963⟩,⟨(R u57 Z2927 57),Z6122,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4329 u42 42) u91 91),(R Z7262 u111 111),(R Z487 u78 78)⟩,⟨Z1320,(R (R Z5145 u86 86) u124 124),Z1320,Z1320⟩,⟨(R Z2185 u110 110),(R Z5571 u48 48),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6446 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4656 u48 48),(R Z7436 u80 80),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5249 u38 38),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R (R Z2505 u80 80) u111 111),Z5719,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3540,Z6746,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z6940 u80 80),Z35⟩,⟨(R Z968 u91 91),(R Z4969 u42 42),Z7661,(R Z968 u91 91)⟩,⟨Z1788,(R (R Z5399 u48 48) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R (R Z5858 u62 62) u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z316,(R Z4156 u86 86),Z7126,Z316⟩,⟨Z1169,(R (R Z5071 u62 62) u86 86),Z1169,Z1169⟩,⟨Z2007,(R (R Z5495 u91 91) u120 120),Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z6234 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4472 u38 38),(R Z7301 u80 80),(R Z544 u91 91)⟩,⟨Z1353,(R (R Z5173 u48 48) u86 86),Z1353,Z1353⟩,⟨Z2219,(R (R Z5653 u38 38) u42 42),Z2219,Z2219⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z6498,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z716,(R Z4682 u124 124),(R (R Z7460 u64 64) u80 80),Z716⟩,⟨(R u32 Z1560 32),(R (R Z5274 u42 42) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2585,Z5746,Z2585,Z2585⟩,⟨Z3593,(R Z6786 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R Z6989 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z5003,Z7691,(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R (R Z5419 u38 38) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,Z5954,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z4190,(R Z7185 u111 111),(R u4 Z346 4)⟩,⟨(R u32 Z1196 32),(R (R (R Z5095 u48 48) u86 86) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2053 u38 38),(R (R Z5525 u38 38) u48 48),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3002 57),Z6286,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4528 u48 48),Z7353,(R u68 Z586 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5190 u62 62) u86 86) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2269,(R Z5675 u38 38),Z2269,Z2269⟩,⟨Z3359,Z6594,Z3359,Z3359⟩⟩,⟨⟨Z745,(R Z4717 u120 120),Z7501,Z745⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5303 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2645,(R (R Z5773 u42 42) u48 48),Z2645,Z2645⟩,⟨Z3641,Z6827,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3954,Z7043,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z5027 u62 62),(R Z7724 u111 111),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R (R Z5451 u38 38) u91 91) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),Z6034,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4254 u91 91),Z7229,(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R Z5114 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R (R Z5547 u42 42) u120 120),Z2083,Z2083⟩,⟨(R Z3077 u64 64),(R (R Z6340 u80 80) u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4578 u42 42) u124 124),(R (R Z7410 u64 64) u80 80),(R Z651 u109 109)⟩,⟨Z1479,(R Z5216 u91 91),Z1479,Z1479⟩,⟨(R u45 Z2412 45),(R (R Z5698 u38 38) u120 120),(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3489,(R (R Z6708 u64 64) u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z4912 u86 86),(R Z7577 u64 64),(R u65 Z843 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5325 u62 62) u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2675,(R Z5797 u48 48),Z2675,Z2675⟩,⟨Z3721,Z6861,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z6917 u80 80),(R u65 Z22 65)⟩,⟨Z926,(R Z4949 u124 124),Z7645,Z926⟩,⟨Z1746,(R Z5373 u42 42),Z1746,Z1746⟩,⟨(R u53 Z2729 53),(R (R Z5844 u48 48) u124 124),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4112 u124 124),(R (R Z7081 u64 64) u80 80),(R (R Z275 u78 78) u86 86)⟩,⟨Z1152,(R Z5056 u62 62),(R Z7768 u64 64),Z1152⟩,⟨(R Z1972 u110 110),(R Z5476 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2931 121),Z6138,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4358 u91 91) u124 124),(R Z7275 u111 111),(R Z492 u78 78)⟩,⟨Z1328,(R (R Z5151 u42 42) u86 86),Z1328,Z1328⟩,⟨Z2189,(R Z5575 u62 62),Z2189,Z2189⟩,⟨Z3246,Z6454,Z3246,Z3246⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z4663 u48 48) u124 124),(R Z7442 u80 80),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5256 u38 38) u62 62),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5723 u62 62),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,(R Z6764 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R (R Z6945 u64 64) u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4975 u120 120),(R Z7670 u111 111),(R u4 Z976 4)⟩,⟨Z1802,(R Z5404 u120 120),Z1802,Z1802⟩,⟨(R u117 Z2749 117),(R Z5862 u62 62),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z327,(R Z4167 u86 86),(R Z7136 u64 64),Z327⟩,⟨Z1176,(R (R Z5076 u38 38) u86 86),Z1176,Z1176⟩,⟨Z2016,(R (R Z5499 u91 91) u120 120),Z2016,Z2016⟩,⟨(R u57 Z2948 57),Z6250,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4492 u38 38),(R (R Z7306 u64 64) u80 80),(R u4 Z551 4)⟩,⟨Z1366,(R (R Z5177 u48 48) u86 86),Z1366,Z1366⟩,⟨Z2230,(R (R Z5659 u38 38) u120 120),Z2230,Z2230⟩,⟨Z3325,Z6526,Z3325,Z3325⟩⟩,⟨⟨Z720,(R Z4693 u120 120),(R Z7466 u80 80),Z720⟩,⟨Z1564,(R Z5283 u62 62),Z1564,Z1564⟩,⟨Z2602,(R Z5751 u124 124),Z2602,Z2602⟩,⟨Z3613,(R (R Z6792 u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,Z6999,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z5010 u62 62),(R Z7696 u64 64),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5425 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2810 53),Z5974,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4212,(R Z7191 u80 80),(R u4 Z353 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z5100 u62 62) u86 86) u91 91),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2058,(R (R Z5530 u38 38) u62 62),Z2058,Z2058⟩,⟨(R u57 Z3012 57),(R Z6302 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4540 u120 120),Z7360,(R u14 Z602 14)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5196 u38 38),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2279,(R Z5679 u38 38),Z2279,Z2279⟩,⟨Z3388,(R Z6626 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4723 u62 62) u124 124),Z7510,(R (R Z754 u80 80) u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5308 u62 62) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2660,(R (R Z5777 u42 42) u62 62),Z2660,Z2660⟩,⟨Z3647,Z6833,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4066,Z7056,(R u68 Z172 68)⟩,⟨Z1087,(R (R Z5038 u48 48) u120 120),Z7735,Z1087⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5457 u48 48) u91 91),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R Z2880 u64 64),(R Z6044 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4290,Z7238,(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5131 u38 38) u48 48) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2119 121),(R Z5552 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6350,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4596 u48 48),(R Z7423 u80 80),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1495,(R Z5223 u38 38),Z1495,Z1495⟩,⟨(R u45 Z2416 45),(R (R (R Z5703 u38 38) u62 62) u120 120),(R u45 Z2416 45),(R u45 Z2416 45)⟩,⟨Z3500,(R Z6716 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4918 u86 86) u124 124),Z7586,(R u65 Z854 65)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5335,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2681,(R Z5801 u48 48),Z2681,Z2681⟩,⟨Z3727,(R (R Z6882 u64 64) u111 111),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R Z6929 u111 111),(R u65 Z26 65)⟩,⟨Z941,(R (R Z4956 u42 42) u91 91),Z7650,Z941⟩,⟨Z1760,(R (R Z5379 u42 42) u124 124),Z1760,Z1760⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z5849 u48 48) u120 120),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z281,(R Z4124 u86 86),Z7107,Z281⟩,⟨Z1157,(R (R Z5061 u38 38) u86 86),(R Z7817 u64 64),Z1157⟩,⟨Z1977,(R Z5480 u91 91),Z1977,Z1977⟩,⟨(R u121 Z2935 121),Z6170,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z515,(R Z4382 u42 42),(R (R Z7291 u64 64) u111 111),Z515⟩,⟨Z1336,(R (R (R Z5155 u42 42) u62 62) u86 86),Z1336,Z1336⟩,⟨Z2196,(R Z5579 u62 62),Z2196,Z2196⟩,⟨(R Z3260 u111 111),Z6466,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z708,(R Z4670 u48 48),(R Z7448 u80 80),Z708⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5263,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5735 u48 48) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,Z6773,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,Z6973,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4992 u38 38) u42 42),Z7676,(R u4 Z984 4)⟩,⟨Z1813,(R Z5410 u62 62),Z1813,Z1813⟩,⟨Z2753,(R (R Z5866 u62 62) u124 124),Z2753,Z2753⟩⟩,⟨⟨Z332,(R (R Z4176 u86 86) u120 120),(R Z7162 u64 64),Z332⟩,⟨Z1180,(R (R Z5085 u86 86) u124 124),Z1180,Z1180⟩,⟨Z2026,(R (R (R Z5504 u62 62) u91 91) u120 120),Z2026,Z2026⟩,⟨(R u121 Z2978 121),Z6260,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4501 u38 38) u124 124),(R Z7340 u111 111),(R u4 Z560 4)⟩,⟨Z1398,(R Z5182 u86 86),Z1398,Z1398⟩,⟨(R Z2238 u111 111),(R (R Z5666 u38 38) u42 42),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3337,Z6538,Z3337,Z3337⟩⟩,⟨⟨Z724,(R Z4702 u62 62),(R Z7472 u80 80),Z724⟩,⟨Z1570,(R (R Z5295 u48 48) u124 124),Z1570,Z1570⟩,⟨Z2609,(R (R Z5757 u42 42) u120 120),Z2609,Z2609⟩,⟨Z3617,Z6813,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R Z7021 u64 64),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z5017 u42 42) u120 120),(R Z7702 u111 111),Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5429 u62 62) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),Z5990,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4230,(R Z7196 u80 80),(R u68 Z372 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5105 u42 42) u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2067,(R Z5535 u48 48),Z2067,Z2067⟩,⟨(R u121 Z3036 121),(R Z6312 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4554 u42 42),(R Z7385 u111 111),(R u45 Z615 45)⟩,⟨(R Z1470 u61 61),(R Z5204 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2291 u124 124),(R (R (R Z5690 u38 38) u48 48) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3422,Z6646,Z3422,Z3422⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R Z4732 u62 62),(R Z7521 u64 64),(R u32 (R u14 Z761 14) 32)⟩,⟨(R u32 Z1611 32),(R Z5312 u62 62),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2665,(R (R Z5781 u42 42) u62 62),Z2665,Z2665⟩,⟨Z3688,Z6839,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4082 u42 42),(R Z7065 u111 111),(R u1 Z186 1)⟩,⟨Z1097,Z5042,(R Z7747 u64 64),Z1097⟩,⟨(R u117 Z1907 117),(R (R Z5461 u91 91) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2884 u64 64),Z6082,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4302 u124 124),(R Z7245 u111 111),(R u65 Z430 65)⟩,⟨Z1310,(R (R (R Z5135 u38 38) u86 86) u124 124),Z1310,Z1310⟩,⟨Z2166,(R Z5556 u124 124),Z2166,Z2166⟩,⟨Z3206,Z6394,Z3206,Z3206⟩⟩,⟨⟨(R u14 Z660 14),(R Z4608 u120 120),(R Z7427 u80 80),(R u14 Z660 14)⟩,⟨Z1499,(R Z5228 u48 48),Z1499,Z1499⟩,⟨Z2420,(R (R Z5707 u38 38) u62 62),Z2420,Z2420⟩,⟨Z3527,(R Z6733 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z885,Z4923,(R Z7604 u64 64),Z885⟩,⟨(R u65 Z1692 65),Z5339,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2696,(R Z5809 u62 62),Z2696,Z2696⟩,⟨Z3733,(R Z6886 u80 80),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34161 ok34161)
