import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 7305766425083811184672) (lf 90117)) (node (lf 3825541157) (lf 1144052852743716988) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1135020364117262414) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 15235334214) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 95666571690012) (lf 104466221613116) (lf 1138699)) (node (lf 16174686377) (lf 1144031961552699420) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 9298239994716249522262) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7231790287708884205582) (lf 974899) (lf 974899))) (node (node (lf 945840594210685075) (lf 1080962875541815348) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1548469) (lf 1144009971320176686) (lf 1548469) (lf 1548469)) (node (lf 1117015867454455960) (lf 1022413881831981068) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121530463204868280) (lf 990876590349172756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214813711) (lf 1035945571099918422) (lf 2214813711) (lf 2214813711)) (node (lf 7896134315035445444742) (lf 927853679062138956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 15234973722) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490079) (lf 999902481436082198) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3457383) (lf 14765260832) (lf 1204363)) (node (lf 12685025445) (lf 918833285130780700) (lf 12685025445) (lf 12685025445)) (node (lf 131406606491847) (lf 9372062995410194464846) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941709) (lf 5903597691702104670220) (lf 1941709) (lf 1941709))) (node (node (lf 9887797105876965343236) (lf 125353251864604) (lf 999913479236878398) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 1117018059967332380) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 1117019159478976602) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 999883789201260558) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 1008918475777507404) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228325425) (lf 9372062977818008420398) (lf 4228325425) (lf 4228325425)) (node (lf 140202699579599) (lf 1022408384407977998) (lf 140202699579599) (lf 140202699579599)) (node (lf 139104060407996) (lf 990882087907393556) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 6509830173) (lf 131950321729626) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 1144026463994544204) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 1022408385884373028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309875) (lf 14899396630) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3252619) (lf 104464745218086) (lf 1105927)) (node (lf 26941189349391) (lf 1008918473160097820) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418129) (lf 1035951066443415636) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 7674539165976971395084) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 139647037456412) (lf 14765555780) (lf 1187857)) (node (lf 12819161239) (lf 9371756733043346669614) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571222) (lf 9371981940512506298464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 101164599672846) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1080977169192976462) (lf 10268893333) (lf 10268893333)) (node (lf 14161584323) (lf 1026919677798547508) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 1022421578950361108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 1035953265466703877) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 9371954907919625748556) (lf 13893214411) (lf 13893214411)) (node (lf 136904835916005) (lf 1044959919260631078) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293511) (lf 999903581216161818) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1106053) (lf 3383707) (lf 999913478297354288) (lf 1106053)) (node (lf 131403384938639) (lf 117653516222492) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 1144050653250650196) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 999902480764993548) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 14765719640) (lf 11879456909)) (node (lf 16711622837) (lf 1008901980485746734) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584173080) (lf 9298240003512342544486) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 13872496543863466164312) (lf 990910674807488526) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888236565) (lf 126452897726548) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 9150593965840568942644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 124809334931478) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 6493974572352735019030) (lf 3195157) (lf 3195157))) (node (node (lf 88859811084653856798556166) (lf 1135033558256893957) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1008919572671791182) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 1044959920468590648) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490133) (lf 6936768493214165762080) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 8560145022098342395936) (lf 548875)) (node (lf 7046897705) (lf 918829986595848220) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 9298167932724164952142) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501029) (lf 1044959922079203408) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033271307) (lf 113254932381701) (lf 114361826410556) (lf 5033271307)) (node (lf 1482805) (lf 131948912263196) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1026943867054456922) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 5682272792713718054926) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 1135006071070359604) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 9371954891426951331886) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 1022425976460066828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 6936696429023057936404) (lf 2072701) (lf 2072701))) (node (node (lf 4228128783) (lf 1117010364258517078) (lf 4228128783) (lf 4228128783)) (node (lf 8486466157489704943750) (lf 8486430127586663841868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1022418281220735008) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 104463671476246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7674593222366639472676) (lf 1597587)) (node (lf 15906250893) (lf 98962086723612) (lf 15906250893) (lf 15906250893)) (node (lf 8781650092566125297862) (lf 1080981565829988436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 990869992742436876) (lf 7584211023) (lf 7584211023))) (node (node (lf 918813498284261508) (lf 126452897726492) (lf 14765506622) (lf 918813498284261508)) (node (lf 134702591025301) (lf 1117019159478976540) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1135039055815114842) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 7010483402019495477262) (lf 16980582645) (lf 16980582645))) (node (node (lf 963853893275631750) (lf 1035940073541779532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094107681) (lf 7896125296833490157620) (lf 4094107681) (lf 4094107681)) (node (lf 1144037465621446862) (lf 1022431474152505358) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 14093884496544902529086) (lf 91269397528596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830173) (lf 138547525812314) (lf 6509830173) (lf 6509830173)) (node (lf 14027399365) (lf 8855401037858544992332) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 1022421580024102948) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 7674566195271317061658) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3473785) (lf 14899527718) (lf 581639)) (node (lf 25841409253391) (lf 1135019264605519900) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553901350691461298454544) (lf 1144037459110920276) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 84671790792716) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 95663149137925) (lf 999913479773749318) (lf 5435957263)) (node (lf 135252682408102) (lf 9150503890549486485550) (lf 135252682408102) (lf 135252682408102)) (node (lf 1777753) (lf 9298276029010826690656) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 7674701296663068655630) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780629) (lf 1135020364855738446) (lf 10805780629) (lf 10805780629)) (node (lf 8338874188302428700867) (lf 1144013269855010868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 124809334915092) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 990906277163565076) (lf 3547567) (lf 3547567))) (node (node (lf 10773132748219717271556) (lf 1080989262411497479) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893197963) (lf 9371972922318135263308) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 1022424879364341808) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 999913476820959258) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 3506559) (lf 14899609648) (lf 1646727)) (node (lf 1071953480082833550) (lf 126450682986524) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132506252353681) (lf 1117010363385856086) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 8560145011103226118156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 918833288956182580) (lf 15571058792) (lf 14027202705)) (node (lf 136901614280857) (lf 1135002771931168814) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509769) (lf 9372081023002843512934) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456473) (lf 14765113358) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537051025429) (lf 136348368306260) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 8855464075059188760628) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 1022405086678351898) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 7969714098252183502870) (lf 3162391) (lf 3162391))) (node (node (lf 15503532199) (lf 1144040758115811430) (lf 15503532199) (lf 15503532199)) (node (lf 130306960629957) (lf 1135020364117213262) (lf 130306960629957) (lf 130306960629957)) (node (lf 909387) (lf 124809335242812) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 6936804522011184791584) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 108862389141536) (lf 1138821)) (node (lf 15637749927) (lf 95663551791132) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 9298185947122674466894) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980517101) (lf 1044959922616074328) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403045515) (lf 5637373959) (lf 1044956072446328892) (lf 10403045515)) (node (lf 33538930286613) (lf 1026943867054456860) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 1135030259721961562) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135256306630866) (lf 7305586271203111387150) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 810731505810817156) (lf 1144013269854748679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341871) (lf 9371972905825460846638) (lf 8523341871) (lf 8523341871)) (node (lf 15034196172) (lf 124809469067276) (lf 15034196172) (lf 15034196172)) (node (lf 1711436586065690684) (lf 990879888884105236) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228046863) (lf 1135024762902249558) (lf 4228046863) (lf 4228046863)) (node (lf 5973286983) (lf 963882476215369804) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 882793496149786656) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 990906277297782806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106501) (lf 3408241) (lf 990896382632509476) (lf 106501)) (node (lf 15906349197) (lf 1080962874132037660) (lf 15906349197) (lf 15906349197)) (node (lf 8781650092566125265038) (lf 123151745499220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927727) (lf 7231790286609372577804) (lf 7449927727) (lf 7449927727))) (node (node (lf 113809185431691) (lf 136348502523932) (lf 990900782826569796) (lf 113809185431691)) (node (lf 1098981675520925844) (lf 1135039055815114780) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976631447) (lf 1144052852273938522) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 999887087736193038) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893719) (lf 1117004865827602437) (lf 5972893719) (lf 5972893719)) (node (lf 1441185969646010416) (lf 7896134304032744914996) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 193520556769360) (lf 1044959917650018318) (lf 193520556769360) (lf 193520556769360)) (node (lf 140204310257855) (lf 101165002326036) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15033704600) (lf 1026943869403299936) (lf 15033704600) (lf 15033704600)) (node (lf 15638077641) (lf 1008918473160212556) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 1044959919126413348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 87971265249306) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3375485) (lf 999902483180912688) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 113255738097692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595533) (lf 1080990361923141716) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 999887087601975308) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 1035923580733145134) (lf 990910679236673616) (lf 3288604689)) (node (lf 1515577) (lf 927837186790375470) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 9371981942711529554020) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089207) (lf 7305793436785970806798) (lf 2089207) (lf 2089207))) (node (node (lf 14563942553) (lf 6040485893) (lf 14563942553) (lf 14563942553)) (node (lf 55531042054213) (lf 9371909858729212428340) (lf 55531042054213) (lf 55531042054213)) (node (lf 8302034753247350751392) (lf 1022401787874983958) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227913) (lf 14765162516) (lf 3227913) (lf 3227913))) (node (node (lf 12148056227) (lf 1117018059967332359) (lf 12148056227) (lf 12148056227)) (node (lf 12249124497688531386436) (lf 9150666036628746534988) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899561) (lf 124809469362224) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457359) (lf 122060555894810) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646725) (lf 9060384773) (lf 103366441533496) (lf 1646725)) (node (lf 3288719401) (lf 139646433132572) (lf 3288719401) (lf 3288719401)) (node (lf 8855446076609906966672) (lf 9298167937122211463254) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 990900779068473356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812111379) (lf 98961684070407) (lf 1812111379) (lf 1812111379)) (node (lf 12752224410) (lf 9150548926545760272430) (lf 12752224410) (lf 12752224410)) (node (lf 136903762043033) (lf 9372081032898448162936) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238713) (lf 5903633724897170210836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537319477261) (lf 138547525812308) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687948871) (lf 9150620987438333214772) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678058756990325784612) (lf 1022418280818081818) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375389) (lf 999889287296352278) (lf 3375389) (lf 3375389))) (node (node (lf 15503581351) (lf 1135039056419192944) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 8486466157483194499150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 124809469476926) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211609) (lf 101165807632416) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 999917875270189088) (lf 1138823)) (node (lf 12416589993) (lf 1080959575597105180) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967695) (lf 9150666037728258162766) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 1859804) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 6040027141) (lf 107764890763326) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1135030259721961500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788950) (lf 1117018059967332442) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131093) (lf 5903651735997144842254) (lf 8121131093) (lf 8121131093))) (node (node (lf 98966248267908) (lf 112155823800325) (lf 98966248267908) (lf 98966248267908)) (node (lf 17114325167) (lf 9371981913024715604014) (lf 17114325167) (lf 17114325167)) (node (lf 138553499295948) (lf 1022399588314824718) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 6125057704176870785044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1288063580033433614) (lf 125351037190149) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 7047028805) (lf 1035940071327039564) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 124809335013408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 118757322850326) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3506545) (lf 14899511332) (lf 1155205)) (node (lf 129754989985932) (lf 927853678659469340) (lf 129754989985932) (lf 129754989985932)) (node (lf 62127843434573) (lf 136347495645268) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 999880490532110348) (lf 16175194343) (lf 16175194343))) (node (node (lf 927820697673220230) (lf 138547525812252) (lf 999913479639531588) (lf 927820697673220230)) (node (lf 12819308695) (lf 1144052852273938460) (lf 12819308695) (lf 12819308695)) (node (lf 135804653068439) (lf 9298185957018279116896) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817079) (lf 91268994875406) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 1144026464598868044) (lf 3825475609) (lf 3825475609)) (node (lf 1441184869865881632) (lf 9371873829932193398836) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1585320401054597152) (lf 1022407285298987028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204243140798) (lf 7231979442191768993812) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1335331) (lf 1135030260326170720) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 1135019264605634636) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 1022420480646676518) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 990893083426488346) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335889) (lf 3473789) (lf 7674728336952530599984) (lf 335889)) (node (lf 97318524477583) (lf 1080977167783411740) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573265) (lf 1117024657037197396) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 990888684440387596) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 1116988373152940037) (lf 14765654096) (lf 10805715087)) (node (lf 8120639529) (lf 9150512897748741242926) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865737) (lf 9298276031209849946212) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 990900779202691086) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 125351037140997) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 1135006070466101300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013430876934635680) (lf 1022413882503069718) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195149) (lf 6493947550754970746902) (lf 3195149) (lf 3195149))) (node (node (lf 15369412773) (lf 1144039658604183652) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 9372062994310682837068) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 1022425979412856888) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342673) (lf 7010501426313609642016) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384601) (lf 139646903238663) (lf 118759604551736) (lf 1384601)) (node (lf 7583703057) (lf 1035945568885194780) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 9150621006130030886998) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 14899314700) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 1026919680147488820) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 1026916379263713326) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627905540248) (lf 1022401787203895308) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933496) (lf 82473304375316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478020867438799962124) (lf 139647037456468) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118211393167559) (lf 9372026952319524274228) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 1022435873004388378) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490077) (lf 96767089967126) (lf 3490077) (lf 3490077))) (node (node (lf 3288670247) (lf 1135043454465704056) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 1008919572671840334) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958115) (lf 1022431477910601798) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 999902482107170848) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 7674701306558673305632) (lf 90119)) (node (lf 7046766629) (lf 1144052852273938439) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 1144027563506221134) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 1022435876628267088) (lf 7584194661) (lf 7584194661))) (node (node (lf 1006739467) (lf 98964972404764) (lf 990899682778054716) (lf 1006739467)) (node (lf 16174686353) (lf 123151745499164) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 9372026971011221946454) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 990873291411587086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 1116991671687872519) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 8855446057362144362542) (lf 16980091061) (lf 16980091061)) (node (lf 1558312547387064394) (lf 1022418279878557708) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1024123) (lf 999883789603913748) (lf 1024123) (lf 1024123))) (node (node (lf 4228128795) (lf 1080981567239487574) (lf 4228128795) (lf 4228128795)) (node (lf 8486430125394151096454) (lf 7896134317226884448332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 1022407286104293408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522847) (lf 103364159832086) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3506535) (lf 1044957170078908448) (lf 1335435)) (node (lf 11879620749) (lf 927840484519739420) (lf 11879620749) (lf 11879620749)) (node (lf 122609439662223) (lf 9372081009808703979598) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 7010402336126691033100) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474236461060) (lf 125353386082332) (lf 114361960628286) (lf 9887797112474236461060)) (node (lf 134702859493557) (lf 1135032458745249820) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881991) (lf 1135033558256894042) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 84671925010446) (lf 7852564565) (lf 7852564565))) (node (node (lf 118207768879251) (lf 1026932871938015237) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228325409) (lf 9372080992216517935150) (lf 4228325409) (lf 4228325409)) (node (lf 123160269340878) (lf 1022413881966198798) (lf 123160269340878) (lf 123160269340878)) (node (lf 1139544861982818492) (lf 8560027921910960783380) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 270361) (lf 136347495645189) (lf 270361) (lf 270361)) (node (lf 14027399367) (lf 963882476483821644) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 1022413883442593828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 127553416003606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3408249) (lf 107763280150566) (lf 122887)) (node (lf 34637904994343) (lf 1026932871938015260) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192721) (lf 1080987063388209236) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 7969687071156861091852) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 14899773508) (lf 1140973581)) (node (lf 16577454231) (lf 918829987132964910) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 9150666047623862812768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7674692289463813898254) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1117005966212005966) (lf 10805780631) (lf 10805780631)) (node (lf 13624729795) (lf 1080962874132299828) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 1022425976996937748) (lf 123710025179297) (lf 123710025179297)) (node (lf 3416479) (lf 990899680093700116) (lf 3416479) (lf 3416479))) (node (node (lf 124255955353763) (lf 1035953267547095140) (lf 124255955353763) (lf 124255955353763)) (node (lf 13758980291) (lf 8486529206778466173004) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803303) (lf 15235072038) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 104463939911706) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 3408255) (lf 114361021104176) (lf 1187975)) (node (lf 131404458745999) (lf 6040485916) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556881) (lf 1144052852273938516) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 103363488743436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940557) (lf 1135002772669693998) (lf 14899937368) (lf 14026940557)) (node (lf 16711622825) (lf 1026916379263664174) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 9372026979807314968678) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164280) (lf 999917874062229518) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888236557) (lf 131948912214021) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 9298167918430513791028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859779) (lf 124809469149206) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 6789122477532624715798) (lf 3227925) (lf 3227925))) (node (node (lf 10847144904496058220550) (lf 1135033558861054054) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960662733) (lf 1026933971449708622) (lf 130306960662733) (lf 130306960662733)) (node (lf 909421) (lf 15235219512) (lf 909421) (lf 909421)) (node (lf 3539285) (lf 990888685782564896) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3473761) (lf 104464342564896) (lf 286739)) (node (lf 11342766245) (lf 927837185984806940) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300615) (lf 9371954909019137376334) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693645) (lf 15235416144) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 113258757996572) (lf 999917877149237308) (lf 9597722763)) (node (lf 33538661834773) (lf 136347495645212) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308436063486623812) (lf 1035951066443415642) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 5903633721598635327502) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 1135006071204577332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516143) (lf 8855464071760653877294) (lf 516143) (lf 516143)) (node (lf 12765696388194831515674) (lf 1022431474018287628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 7231844334202947633172) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1812127759) (lf 1117010364392734806) (lf 1812127759) (lf 1812127759)) (node (lf 1646665) (lf 8855365009061525962828) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1022420480244023328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 990899680227917846) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3457387) (lf 990888686051000356) (lf 1597603)) (node (lf 12684927117) (lf 1008905279020367900) (lf 12684927117) (lf 12684927117)) (node (lf 8191291231262545068174) (lf 1117010363385823316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 999877191997177868) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 131948911755269) (lf 14899724350) (lf 1171471)) (node (lf 134702322458773) (lf 1135033558256893980) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1144046255204073562) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 7231844330904412749838) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910037) (lf 1080976068271767557) (lf 1677910037) (lf 1677910037)) (node (lf 4094042145) (lf 8265060178308352278580) (lf 4094042145) (lf 4094042145)) (node (lf 139652943757518) (lf 1022435872199081998) (lf 139652943757518) (lf 139652943757518)) (node (lf 1720444884832141374) (lf 990888684977258516) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 6509830161) (lf 139646903238746) (lf 6509830161) (lf 6509830161)) (node (lf 14564270277) (lf 9150548943038434689100) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 1022424878559035428) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 7969714100451206758426) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171591) (lf 3506553) (lf 990893084902883376) (lf 1171591)) (node (lf 34637770711055) (lf 1144026463994478620) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 1080989262411497556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 7674566187574735667212) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214731789) (lf 95666437783598) (lf 999917877820325958) (lf 2214731789)) (node (lf 135252682408086) (lf 9371864819434403758126) (lf 135252682408086) (lf 135252682408086)) (node (lf 53332287348821) (lf 9372063005305799114848) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 990896381156114446) (lf 2040055) (lf 2040055))) (node (node (lf 12416393365) (lf 1144027563506122759) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 124809469132820) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 999913476418306068) (lf 3383707) (lf 3383707))) (node (node (lf 10773348921001831055364) (lf 1080989263955099748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 927853687049044106) (lf 9150621000632472748108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915945) (lf 1022425978875985968) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490125) (lf 114359544709146) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187973) (lf 3539327) (lf 127555160834096) (lf 1187973)) (node (lf 1071961176731410574) (lf 131948912214044) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8855446076609906966728) (lf 1135024762163773526) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 104463000387596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7674638256168252850316) (lf 927840488210939956) (lf 15571075176) (lf 7674638256168252850316)) (node (lf 1116994424494424216) (lf 1144009971320127534) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456441) (lf 14899331086) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537051025421) (lf 136347495596039) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 9150611980239078457396) (lf 47834058006599) (lf 47834058006599)) (node (lf 64328208785445) (lf 1022407285701640218) (lf 64328208785445) (lf 64328208785445)) (node (lf 3277079) (lf 990879889018322966) (lf 3277079) (lf 3277079))) (node (node (lf 11745419427) (lf 1144040757645852679) (lf 11745419427) (lf 11745419427)) (node (lf 121509793800333) (lf 1144027563506171982) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 1044959920737026108) (lf 909355) (lf 909355)) (node (lf 3473751) (lf 7231952427191074488352) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 990906277968871456) (lf 1204357)) (node (lf 11879653541) (lf 1008901980485435420) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 9371972923417646891086) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177933) (lf 15235481688) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 9060384796) (lf 14765490236) (lf 13624270987)) (node (lf 31339638464533) (lf 1035951066443415580) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1144037459110920282) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 990874390923231246) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 1144013270459334708) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564847) (lf 8855473078959908634670) (lf 1564847) (lf 1564847)) (node (lf 16913268957) (lf 1044959917515800588) (lf 16913268957) (lf 16913268957)) (node (lf 14020088513050675347516) (lf 999887088138846228) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1288063580436119574) (lf 1144031961552699399) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 7047028807) (lf 112156226519116) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1022425977802244128) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 999913476552523798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3441009) (lf 104464611000356) (lf 172037)) (node (lf 103365905514636) (lf 1116991671687872540) (lf 103365905514636) (lf 103365905514636)) (node (lf 8781650092016033906830) (lf 125351037190228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 7674512144379207122956) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198713999) (lf 138546786828293) (lf 999907982081310788) (lf 113811198713999)) (node (lf 1098979476296204436) (lf 1144046255204073500) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 8486529217773582450784) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 87970459942926) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 1117004866700378188) (lf 2214797333) (lf 2214797333)) (node (lf 1441185969646010400) (lf 8265069185507607035956) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1585320401054597152) (lf 15234875406) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140203773386943) (lf 990895282047123476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15033704592) (lf 1035951066443415557) (lf 15033704592) (lf 15033704592)) (node (lf 15638143177) (lf 1035940071327088716) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 15235055652) (lf 62129454227529) (lf 62129454227529)) (node (lf 3547567) (lf 90170288537626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139271) (lf 3391869) (lf 103365904662576) (lf 139271)) (node (lf 91277957943850287122137102) (lf 1008919572671741980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085573321) (lf 1117019159478976596) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 87970325725196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436088337) (lf 1080959575597105157) (lf 999917878491414608) (lf 5436088337)) (node (lf 3825639465) (lf 8265069182209072152622) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332425) (lf 9150666049822886068324) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 990899679691046926) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 9060434004) (lf 14564139161) (lf 14564139161)) (node (lf 55531042086981) (lf 1008905279020679220) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 1022405086409916438) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260681) (lf 14899380244) (lf 3260681) (lf 3260681))) (node (node (lf 125906229436579) (lf 1135032458745249797) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386380) (lf 9298239989218691383372) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803273) (lf 1044959919931719728) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490127) (lf 14765211674) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253521) (lf 126452763508743) (lf 990896383974686776) (lf 1253521)) (node (lf 3288719377) (lf 117653784674332) (lf 3288719377) (lf 3288719377)) (node (lf 8855446076609906933904) (lf 9371954913417183887446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 990906276626694156) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3422773267) (lf 1008905281503756340) (lf 3422773267) (lf 3422773267)) (node (lf 1540250) (lf 9298122879135705120814) (lf 1540250) (lf 1540250)) (node (lf 136904298930377) (lf 1022395190134030348) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641107641) (lf 6789077440436839301140) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537050976269) (lf 139646433132549) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 9371981916323250487348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1022420479841370138) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391773) (lf 7305658333195195957270) (lf 3391773) (lf 3391773))) (node (node (lf 8486285992611741450374) (lf 1144046255673950320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8117504253868195217548) (lf 8855401038958056620110) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 1044959920871243838) (lf 1958125) (lf 1958125)) (node (lf 3227993) (lf 7231970441589584003104) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 118757993938976) (lf 1204359)) (node (lf 15637815465) (lf 1116988373152940060) (lf 15637815465) (lf 15637815465)) (node (lf 122609439695047) (lf 9298239990318203011150) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941733) (lf 127558584352872) (lf 1941733) (lf 1941733))) (node (node (lf 42333143965709) (lf 9060433948) (lf 999907981678657598) (lf 42333143965709)) (node (lf 93091568025196665124454420) (lf 1144037459110920220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 1135032458745249882) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131061) (lf 6493947546356924235790) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 112155823800327) (lf 1237015) (lf 1237015)) (node (lf 4228358201) (lf 9150666020136072118318) (lf 4228358201) (lf 4228358201)) (node (lf 123710025162959) (lf 1022401787338113038) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104597410012) (lf 7010501419716539875348) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1318945) (lf 125353386082394) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1080976068271833164) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 124809469231136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244337) (lf 122060555862038) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3359091) (lf 96768163708966) (lf 1220741)) (node (lf 129754989887628) (lf 112155823800348) (lf 129754989887628) (lf 129754989887628)) (node (lf 62128917192783) (lf 138546787336276) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 81373255860236) (lf 17114734831) (lf 17114734831))) (node (node (lf 7600842263877932630150) (lf 139646432673797) (lf 114362363281476) (lf 7600842263877932630150)) (node (lf 16577454265) (lf 810743596478529582) (lf 16577454265) (lf 16577454265)) (node (lf 135804116066455) (lf 9371972933313251541088) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 7674638246268285353998) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 113258758045774) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 963869282075836468) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 1022413882368851988) (lf 123710025212121) (lf 123710025212121)) (node (lf 140203706269886) (lf 990896381558767636) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2617548835) (lf 1135030260460388448) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 1144026463994593356) (lf 6107537483) (lf 6107537483)) (node (lf 108807751488355205487591464) (lf 1022421580158320678) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342661) (lf 101165404979226) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598033) (lf 3506557) (lf 107763951239216) (lf 598033)) (node (lf 105015240155279) (lf 1117005965339246620) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595473) (lf 1135039055815114836) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 96766418878476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 1116988374025961518) (lf 14899871824) (lf 11879456911)) (node (lf 8120639513) (lf 9298086850338686091310) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865689) (lf 9372063007504822370404) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528440295513) (lf 999907978457432078) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107127827) (lf 125353251864660) (lf 6107127827) (lf 6107127827)) (node (lf 125907840311491) (lf 1144013269855060020) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1022425977131155478) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 1144039658738401380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 1022431476971077688) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 990882088712699936) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646745) (lf 95660598853637) (lf 122060556140600) (lf 1646745)) (node (lf 11216124826914795094032) (lf 1080981565829988380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107603027) (lf 9298194958719975735382) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 5534689832924518449166) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 1035926877187244037) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 1080959575597465646) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454570648) (lf 1022405085738827788) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521802424) (lf 5903651739295679725588) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478020865789331144716) (lf 1008923973335646294) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023060679) (lf 9298276004821570879540) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 124809334964250) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522845) (lf 999900282412793878) (lf 3522845) (lf 3522845))) (node (node (lf 3825541159) (lf 1135043453861691399) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898083468) (lf 1035941170838716494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 1022435875957178438) (lf 1958091) (lf 1958091)) (node (lf 3391835) (lf 8560136014899087638560) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 990896382364074016) (lf 155659)) (node (lf 3825606697) (lf 1144052852877934716) (lf 3825606697) (lf 3825606697)) (node (lf 100949364581849158054887438) (lf 8412724217184495861838) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389533805) (lf 124809335406672) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812045835) (lf 98965106622492) (lf 107764756545596) (lf 1812045835)) (node (lf 1080961229026295952) (lf 125351037190172) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 117661905731730) (lf 9298276023513268551766) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023669) (lf 999880490666328078) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 1116991672695062580) (lf 46731190542357) (lf 46731190542357)) (node (lf 2072765) (lf 9150593962542034059310) (lf 2072765) (lf 2072765)) (node (lf 1558312547387064346) (lf 1022420478901846028) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1040507) (lf 84672327663636) (lf 1040507) (lf 1040507))) (node (node (lf 2214780943) (lf 1080981567373705302) (lf 2214780943) (lf 2214780943)) (node (lf 8486466154191170060422) (lf 927853679464792140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1022408385615937568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 990896381692985366) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3309929) (lf 14899478560) (lf 1597579)) (node (lf 12685025421) (lf 98961684070428) (lf 12685025421) (lf 12685025421)) (node (lf 131405532684431) (lf 117653784674388) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 7231763265011608305676) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472331) (lf 126450682527749) (lf 118760007204926) (lf 13758472331)) (node (lf 101716973625493) (lf 1144039658134208540) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1144040757645852762) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 6051252710184853962766) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429659287) (lf 1026932874152804428) (lf 14429659287) (lf 14429659287)) (node (lf 4228259873) (lf 7600977391653600460852) (lf 4228259873) (lf 4228259873)) (node (lf 139653010940118) (lf 1022425976594284558) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089087) (lf 90169885884436) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 138546787336197) (lf 270353) (lf 270353)) (node (lf 14564270279) (lf 8412679180088710447180) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 1022418281489170468) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 6493974574551758274586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3424633) (lf 999907980068044838) (lf 188423)) (node (lf 26941189316623) (lf 1080976068271767580) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 1117015860944044116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 990876589812301836) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 918829990421299246) (lf 127556503011396) (lf 2214731791)) (node (lf 16577257623) (lf 7896125293534955274286) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061472918) (lf 9298240000213807661152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 103363622961166) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 1135020364117164037) (lf 12416393367) (lf 12416393367)) (node (lf 14161600707) (lf 1116991671688134708) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 1022431474555158548) (lf 123710025113761) (lf 123710025113761)) (node (lf 3482023) (lf 107762072190996) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 8855464088253328293964) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1022418282294476848) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 990899680496353306) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253511) (lf 3441023) (lf 118759067680816) (lf 1253511)) (node (lf 855780697969049742) (lf 123151745450012) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 132505178579089) (lf 1008923970718351446) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 7231979437793722482700) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879587985) (lf 1144009971790233646) (lf 127557845188696) (lf 11879587985)) (node (lf 16711622809) (lf 1080959575597416494) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584074776) (lf 9298276032309361573990) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 118756785979406) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537319477275) (lf 131950321729620) (lf 33537319477275) (lf 33537319477275)) (node (lf 1026932878448541828) (lf 9371954894725486215220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 1044959918186889238) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 7010483406417541988374) (lf 3277077) (lf 3277077))) (node (node (lf 10847144907794660253702) (lf 1135033558995271782) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301325) (lf 1080977167783460942) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 1022431477239513148) (lf 893003) (lf 893003)) (node (lf 3359063) (lf 999895885037305888) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 107762877497376) (lf 548883)) (node (lf 11879653543) (lf 95663149137948) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945547) (lf 8486529207877977800782) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389501005) (lf 124809335472216) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 5637373957) (lf 118759872987196) (lf 10403029131)) (node (lf 29140480991253) (lf 138546787336220) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623764) (lf 1080987063388209242) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 6493929531958414721038) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 1144013269854748677) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523341871) (lf 9150611976940543574062) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 1022435872064864268) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 7674566191972782178324) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228079639) (lf 1135024762163740677) (lf 4228079639) (lf 4228079639)) (node (lf 4899528773) (lf 9298086866831360507980) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1022421579755667488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 999906879482658838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 96768029491236) (lf 7158066364012550996100)) (node (lf 15906349221) (lf 1026919677798285340) (lf 15906349221) (lf 15906349221)) (node (lf 8781587041621250719886) (lf 1135024762163740756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 5903624713299868942348) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154255887) (lf 131950321729564) (lf 127556100358206) (lf 3154255887)) (node (lf 846777897163456660) (lf 1144040757645852700) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804250415255) (lf 1135043453861691482) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114357) (lf 7674566188674247294990) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214797335) (lf 1080976069681348684) (lf 2214797335) (lf 2214797335)) (node (lf 3825606689) (lf 9371864822732938641460) (lf 3825606689) (lf 3825606689)) (node (lf 1843297) (lf 124809334865934) (lf 1843297) (lf 1843297)) (node (lf 1720444884832075838) (lf 96766955749396) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805772432) (lf 139646433181703) (lf 10805772432) (lf 10805772432)) (node (lf 15638012101) (lf 9298122895628379537484) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 1022431475628900388) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473729) (lf 990879889286758426) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3187075) (lf 999900284157624368) (lf 1237127)) (node (lf 91276186993368266130636814) (lf 113255335444508) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858317001) (lf 1135032458745249876) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762097385646) (lf 7969714092754625363980) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288473613) (lf 963865986695086126) (lf 118760544075846) (lf 3288473613)) (node (lf 135252279607446) (lf 927837186387722286) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526426882133) (lf 9372081019704308629600) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 999903580410855438) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1144027564110495822) (lf 14563877013) (lf 14563877013)) (node (lf 55531042021443) (lf 9150548929844295155764) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 1044959918052671508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 122060555845652) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 1117018059967332357) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 9298194953222417596492) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 1022431476434206768) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359055) (lf 990910675612794906) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1253509) (lf 9059926021) (lf 990895284463042616) (lf 1253509)) (node (lf 1071961176664227982) (lf 136347495596060) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8265082710607389065360) (lf 1144031961552732246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 990899679556829196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 98961684070405) (lf 1204243) (lf 1204243)) (node (lf 12819341467) (lf 8265105211006091182126) (lf 12819341467) (lf 12819341467)) (node (lf 123709622509721) (lf 9372063014101892137072) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775325369) (lf 127552879132686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888187405) (lf 138546787287045) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 9371972909123995729972) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280644) (lf 1022408385213284378) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 999887088273063958) (lf 3326231) (lf 3326231))) (node (node (lf 127005338427555) (lf 1144040758250029158) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886822541) (lf 8265105228598277226574) (lf 130305886822541) (lf 130305886822541)) (node (lf 811083) (lf 15235252284) (lf 811083) (lf 811083)) (node (lf 3490135) (lf 990893083829141536) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 999913477223612448) (lf 1335429)) (node (lf 12416524453) (lf 1026916379263352860) (lf 12416524453) (lf 12416524453)) (node (lf 131406606508239) (lf 9150621001731984375886) (lf 131406606508239) (lf 131406606508239)) (node (lf 1974509) (lf 15235530972) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 117653515763717) (lf 14899707964) (lf 13624369291)) (node (lf 33538661720085) (lf 1080987063388209180) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1035953265466703962) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 999881590177972238) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 927853682350473292) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2089151) (lf 9150620984139798331438) (lf 2089151) (lf 2089151)) (node (lf 138553499295948) (lf 15234859020) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664527069) (lf 8560009907512451268628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1288063580436119566) (lf 1144031962157006934) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 5436416069) (lf 1008918473160163404) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022431475360464928) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 114359276273686) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3457393) (lf 107763145932836) (lf 303109)) (node (lf 129754989985956) (lf 1135006070465789980) (lf 129754989985956) (lf 129754989985956)) (node (lf 1712209) (lf 126450683035732) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 7969660049559096819724) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198697611) (lf 138547391594524) (lf 108864805060676) (lf 113811198697611)) (node (lf 1098981675319459988) (lf 1135043453861691420) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804653068487) (lf 8855464099248444571744) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135043461982748852) (lf 90169483231246) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3825410069) (lf 1135019264605519877) (lf 3825410069) (lf 3825410069)) (node (lf 1441185969645944864) (lf 9150512901047276126260) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 193520556769312) (lf 1022401787740766228) (lf 193520556769312) (lf 193520556769312)) (node (lf 140204243271902) (lf 999902481301864468) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 123156108083344) (lf 1035951068658057312) (lf 123156108083344) (lf 123156108083344)) (node (lf 8560262142083443769540) (lf 1080976068271882316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 1022413883576811558) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178821) (lf 999895884634652698) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335879) (lf 3416479) (lf 104465416306736) (lf 335879)) (node (lf 91277957943849737030778894) (lf 1026933971449659420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595529) (lf 1135033558256894036) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 7010501415318493364236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1080959577006932014) (lf 118761215164496) (lf 5436219409)) (node (lf 3825639449) (lf 8412643134799017001006) (lf 3825639449) (lf 3825639449)) (node (lf 66526963769429) (lf 9298240002412830916708) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 999906878945787918) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 123154228576340) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1080962874132348980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714698912) (lf 1022407285433204758) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 127553281785876) (lf 3293449) (lf 3293449))) (node (node (lf 12148088997) (lf 1135032459349426276) (lf 12148088997) (lf 12148088997)) (node (lf 12249124496039062568972) (lf 9372026965513663807564) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803241) (lf 15235153968) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211601) (lf 1044957169676255258) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 138547525812229) (lf 104465953177656) (lf 1384593)) (node (lf 7583703087) (lf 1008923970718318620) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609772716176) (lf 8486529212276024311894) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 122060555780108) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 10134659219) (lf 10134659219)) (node (lf 1556634) (lf 9371909855430677545006) (lf 1556634) (lf 1556634)) (node (lf 136904298930329) (lf 1022398488668962828) (lf 136904298930329) (lf 136904298930329)) (node (lf 136904835801273) (lf 7969669061156398088212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10477894764999764770828) (lf 139646903238740) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821732469624815622) (lf 9150666023434607001652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644037) (lf 1022425977399590938) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440925) (lf 999890386807996438) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 1144046255204073479) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 9298122896727891165262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 15235268670) (lf 1941731) (lf 1941731)) (node (lf 3277145) (lf 7674692299359418548256) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 122060555943968) (lf 1335431)) (node (lf 15637881001) (lf 1135002771930857500) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 9372026966613175435342) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 1859806) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887580933094851559428) (lf 123154362794012) (lf 108864402407486) (lf 9887580933094851559428)) (node (lf 93091568025198314593222676) (lf 1035953265466703900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110882003) (lf 1144039658134208602) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 7010456380421731205134) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838675991) (lf 112159246467148) (lf 5838675991) (lf 5838675991)) (node (lf 4228358193) (lf 9298239972726016966702) (lf 4228358193) (lf 4228358193)) (node (lf 140202833862871) (lf 1022405085873045518) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104597409980) (lf 7231862348601457147924) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 2214830105) (lf 126450683035653) (lf 2214830105) (lf 2214830105)) (node (lf 7047094345) (lf 1117004865827668044) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 1044959918857977888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 14765178902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3424627) (lf 101166210285606) (lf 1351813)) (node (lf 1433647) (lf 963882476215304220) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 139646433181780) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 990874390789013516) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837190414786694) (lf 139646903238684) (lf 999917877686108228) (lf 927837190414786694)) (node (lf 12416508055) (lf 9150395804158429397038) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571270) (lf 8855473106447699329120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 999895883829346318) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 1008919575289135182) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 98962086985780) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 1022418280415428628) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148553160883421374) (lf 8560145015501272629268) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2885984291) (lf 1144037459110920199) (lf 2885984291) (lf 2885984291)) (node (lf 6107553867) (lf 8412724216084984234060) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 1022425978204897318) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162439) (lf 103364428267546) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598041) (lf 3539325) (lf 999907980739133488) (lf 598041)) (node (lf 131403519221903) (lf 1135020364117164060) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 1144046255204073556) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 101164465455116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 1116988373152940039) (lf 127557308317776) (lf 14026940559)) (node (lf 12416622761) (lf 9371873826633658515502) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297584173128) (lf 9372081021903331885156) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528440164409) (lf 108861181181966) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6107127819) (lf 126450682986501) (lf 6107127819) (lf 6107127819)) (node (lf 125907840344261) (lf 8486511179185817124916) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 1022431474689376278) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 990876590483390486) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 1080990363466727526) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 963883575726997582) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 1022435875017654328) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424597) (lf 90170691190816) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646761) (lf 95666437472284) (lf 14765457464) (lf 1646761)) (node (lf 16174686383) (lf 1117010363385823260) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 5682263785514463297550) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 1035926879268028468) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 1116988373153300526) (lf 8389107741) (lf 8389107741)) (node (lf 1117012018962432152) (lf 1022407284762116108) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9187586568371679461560) (lf 7674539170375017906196) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478020867438799912972) (lf 1026938369496236037) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118211393151171) (lf 9372062981116543303732) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229124) (lf 124809469181978) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359007) (lf 101165136543766) (lf 3359007) (lf 3359007))) (node (node (lf 7046766631) (lf 1144050653720461432) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 1080977167783510094) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 124809469542470) (lf 1859787) (lf 1859787)) (node (lf 3440987) (lf 103364830920736) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286731) (lf 3375457) (lf 999903581618815008) (lf 286731)) (node (lf 7046832169) (lf 810743593928343580) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 8855446074954330406990) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194637) (lf 124809469624400) (lf 7584194637) (lf 7584194637))) (node (node (lf 2885787659) (lf 112159246352412) (lf 108864268189756) (lf 2885787659)) (node (lf 1378130076700524562) (lf 126450683035676) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 48933972369477) (lf 9372081014206750490710) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007267) (lf 81373390077966) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 1135006070465789957) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 9298167915131978907694) (lf 16980091061) (lf 16980091061)) (node (lf 1558312547386998810) (lf 1022421578413490188) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1007707) (lf 6789122476433113088020) (lf 1007707) (lf 1007707))) (node (node (lf 4228128791) (lf 1117010363385823237) (lf 4228128791) (lf 4228128791)) (node (lf 8486466157489772093574) (lf 8412643151291691417676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 1022413883174158368) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 999903580947726358) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3342697) (lf 127554087092256) (lf 1335443)) (node (lf 15906349233) (lf 963869282075574300) (lf 15906349233) (lf 15906349233)) (node (lf 131406606491791) (lf 1008923970718318676) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523751535) (lf 7674485122781442850828) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758505101) (lf 126452763508764) (lf 122060556189758) (lf 13758505101)) (node (lf 134702591025317) (lf 1080990361923141660) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1117024657037197402) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 6493974567954688507918) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 1035940071326973957) (lf 14429642899) (lf 14429642899)) (node (lf 4094107697) (lf 918833285667848244) (lf 4094107697) (lf 4094107697)) (node (lf 139653010940110) (lf 936826794463068174) (lf 139653010940110) (lf 139653010940110)) (node (lf 1720444884832141422) (lf 6789149498030877360148) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 794657) (lf 138547391594586) (lf 794657) (lf 794657)) (node (lf 15638012103) (lf 8486466156383682871372) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 1022420480512458788) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375425) (lf 7010483408616565243930) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3449251) (lf 999913477626265638) (lf 319495)) (node (lf 34637904994319) (lf 1117004865827602460) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901283135817486237712) (lf 1135030259721961556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 999883789067042828) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 927837189676056622) (lf 990906280519008326) (lf 3288473615)) (node (lf 104465954029718) (lf 8855355985369596788782) (lf 104465954029718) (lf 104465954029718)) (node (lf 9076798001593970114710) (lf 9372026976508780085344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 7231979438893234110478) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877015) (lf 1135020364721520718) (lf 14563877015) (lf 14563877015)) (node (lf 14161633475) (lf 1135006070466052148) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 1022435872601735188) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 999907978860085268) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 1080989262411497477) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198019) (lf 9150611993433217990732) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404841) (lf 1022420481317765168) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440973) (lf 990906277566218266) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384583) (lf 3473791) (lf 14765391920) (lf 1384583)) (node (lf 1071961176731410598) (lf 125351037141020) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 132506252353737) (lf 1080981565830021206) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 990896381021896716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027071633) (lf 1144009971924451374) (lf 1818844) (lf 14027071633)) (node (lf 136901614280873) (lf 1116988373153251374) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 9372063008604333998182) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496542763149099064) (lf 122060555796494) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15944730714125) (lf 136347495596037) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649892996) (lf 8486529193584326639668) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 15234940950) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7674566193072293806102) (lf 3293461) (lf 3293461))) (node (node (lf 11745435815) (lf 1144040757645852677) (lf 11745435815) (lf 11745435815)) (node (lf 130306155323533) (lf 1117005965339295822) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 1022435875286089788) (lf 892971) (lf 892971)) (node (lf 3408215) (lf 96767761055776) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7674737335355692335136) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 963865983540641820) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 9150611994532729618510) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 124809469689944) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 8926167068) (lf 122060556173372) (lf 13624254603)) (node (lf 33538930286629) (lf 139646433181724) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974708232082422267924) (lf 1117015860944044122) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 7010438366023221690382) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 1144013270325116980) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1040447) (lf 9298185929530488422446) (lf 1040447) (lf 1040447)) (node (lf 138553499295948) (lf 124809334849548) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065756220) (lf 7969714097152671875092) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 4228079631) (lf 1135024762768031830) (lf 4228079631) (lf 4228079631)) (node (lf 5436416071) (lf 9371873843126332932172) (lf 5436416071) (lf 5436416071)) (node (lf 108203214755541699262988326) (lf 1022424878290599968) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162407) (lf 999907978994302998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3375473) (lf 990893084097576996) (lf 1089541)) (node (lf 15906152589) (lf 1035926877187244060) (lf 15906152589) (lf 15906152589)) (node (lf 8781650092566125297806) (lf 1144031961552699476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 6051198665889813790732) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 136347495137285) (lf 7674737355146901635140) (lf 5301985295)) (node (lf 1098981675520925860) (lf 1117024657037197340) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 1144050653250650202) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 990879888481452046) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 1080976068271767559) (lf 3825410071) (lf 3825410071)) (node (lf 11806195463340117327904) (lf 927840484922605620) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 53332287299617) (lf 124809469083662) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902529086) (lf 990893083023835156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123156108083344) (lf 139647037456474) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564335817) (lf 9371909871923351961676) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 124809335046180) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 999887088541499418) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 3219847) (lf 101166881374256) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 963883575726948380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573325) (lf 1144039658134208596) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 990879888347234316) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 1026916381478387758) (lf 14899789894) (lf 5435957261)) (node (lf 135252682260630) (lf 7896134300734210031662) (lf 135252682260630) (lf 135252682260630)) (node (lf 48934106603545) (lf 9298194966416557129828) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 104463134605326) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 117653516222469) (lf 12416458905) (lf 12416458905)) (node (lf 46734412161093) (lf 9298122882434240004148) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 15234924564) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211529) (lf 1044956069761974292) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599102173188) (lf 1117018060839911524) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 44535388872717) (lf 9371981929517390020684) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 1022435874480783408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440975) (lf 118757591285786) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384581) (lf 112159246352389) (lf 999902483717783608) (lf 1384581)) (node (lf 1450033) (lf 138546787287068) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 8486511197877514797142) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 107761535320076) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 98964972666932) (lf 1543675923) (lf 1543675923)) (node (lf 1556668) (lf 8855401021365870575662) (lf 1556668) (lf 1556668)) (node (lf 136903762043081) (lf 9372081028500401651824) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238745) (lf 5682272796012252938260) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477269) (lf 138547391594580) (lf 33537319477269) (lf 33537319477269)) (node (lf 47834057990211) (lf 8855473082258443518004) (lf 47834057990211) (lf 47834057990211)) (node (lf 107598678076773038304280612) (lf 1022413882771505178) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408153) (lf 87970996813846) (lf 3408153) (lf 3408153))) (node (node (lf 15503515811) (lf 1135039055815114757) (lf 15503515811) (lf 15503515811)) (node (lf 130306960629901) (lf 8412679181188222074958) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 1022431477373730878) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 999900283083882528) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 114359947362336) (lf 1597573)) (node (lf 15637749925) (lf 1035923578652311580) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945487) (lf 9371981930616901648462) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484325) (lf 127558584336488) (lf 16980484325) (lf 16980484325))) (node (node (lf 909811796654784651) (lf 117656804573212) (lf 127555966140476) (lf 909811796654784651)) (node (lf 93091568025198314593337380) (lf 1117015860944044060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 1080989262411497562) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 82472901722126) (lf 8121131109) (lf 8121131109))) (node (node (lf 98966046916740) (lf 927853682484691020) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325167) (lf 9298194936729743179822) (lf 17114325167) (lf 17114325167)) (node (lf 16913244364) (lf 1022398488803180558) (lf 16913244364) (lf 16913244364)) (node (lf 139104664395965) (lf 87970862596116) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1288063580436086798) (lf 123154362794074) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5973286981) (lf 1026932871938080844) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1022435873407041568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 990910675344359446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3482023) (lf 14765293604) (lf 565253)) (node (lf 129754184581260) (lf 1144013269854748700) (lf 129754184581260) (lf 129754184581260)) (node (lf 53331750412365) (lf 131948912263252) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 990873291277369356) (lf 7449731119) (lf 7449731119))) (node (node (lf 783705509597364358) (lf 138546786828295) (lf 990906280384790596) (lf 783705509597364358)) (node (lf 12819308711) (lf 1144050653250650140) (lf 12819308711) (lf 12819308711)) (node (lf 122609976533143) (lf 9150612004428334268512) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 999890386271125518) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 1135019265209892940) (lf 5972893717) (lf 5972893717)) (node (lf 1441185969377509408) (lf 9298086853637220974644) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 193520556703776) (lf 1022405086275698708) (lf 193520556703776) (lf 193520556703776)) (node (lf 140204243271870) (lf 103364025614356) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123156108083344) (lf 1080987064797626464) (lf 123156108083344) (lf 123156108083344)) (node (lf 1663051) (lf 1117004865827717196) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 1022418281623388198) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 96767358402586) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204817) (lf 3441021) (lf 7305793455477668479024) (lf 204817)) (node (lf 105015240155303) (lf 1035941170838618140) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353743) (lf 1144040757645852756) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 90169349013516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 1080959575597105159) (lf 122060556337232) (lf 9731956877)) (node (lf 8120639541) (lf 8855364992568851546158) (lf 8120639541) (lf 8120639541)) (node (lf 53332287332377) (lf 9372026978707803340900) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023639) (lf 107761669537806) (lf 2023639) (lf 2023639))) (node (node (lf 1946378251) (lf 123154362794068) (lf 1946378251) (lf 1946378251)) (node (lf 97926681079912863791333380) (lf 1116991671688183860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 1022408384944848918) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 5903651740395191353366) (lf 3326217) (lf 3326217))) (node (node (lf 15369314469) (lf 1144039658134208517) (lf 15369314469) (lf 15369314469)) (node (lf 121510062301387) (lf 9298276018015710412876) (lf 121510062301387) (lf 121510062301387)) (node (lf 9150666052579048063176) (lf 1022420481854636088) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244369) (lf 14899429402) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 138547391594503) (lf 107764488110136) (lf 1646737)) (node (lf 7583703081) (lf 1026938369496236060) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 9371972927815693402198) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 14765096972) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 1026919677798285319) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1008901980485795886) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570696) (lf 1022399588180606988) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933528) (lf 990874391325884436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478020867438799962132) (lf 139646433132551) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821735768226848774) (lf 9298239976024551850036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644005) (lf 1022431474957811738) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473693) (lf 999895884366217238) (lf 3473693) (lf 3473693))) (node (node (lf 2751782949) (lf 1135043453861691397) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 9371909873022863589454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941707) (lf 15235317828) (lf 1941707) (lf 1941707)) (node (lf 3342681) (lf 990895282852429856) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1044956070567280672) (lf 1597575)) (node (lf 3154468899) (lf 1144009971319816220) (lf 3154468899) (lf 3154468899)) (node (lf 122609439694991) (lf 9298276019115222040654) (lf 122609439694991) (lf 122609439694991)) (node (lf 2072813) (lf 15571116136) (lf 2072813) (lf 2072813))) (node (node (lf 81000833945388945089052676) (lf 125351036682245) (lf 990906279982137406) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 1080989262411497500) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1080990361923141722) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 990876589946519566) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838659603) (lf 1008918475643289676) (lf 5838659603) (lf 5838659603)) (node (lf 4228358177) (lf 9298276001523035996206) (lf 4228358177) (lf 4228358177)) (node (lf 140202833862863) (lf 720654013959503886) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104597278908) (lf 7305649324896429572116) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 270365) (lf 126452897726554) (lf 270365) (lf 270365)) (node (lf 7047159881) (lf 1135019264605585484) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 15235022880) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 1044957169407819798) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1613957) (lf 3539315) (lf 103365233573926) (lf 1613957)) (node (lf 34637904994347) (lf 112156226453532) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192781) (lf 1026943867054456916) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 999881590043754508) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190347636870) (lf 139646432673799) (lf 122060556238916) (lf 927837190347636870)) (node (lf 16577405079) (lf 9297969756748374245422) (lf 16577405079) (lf 16577405079)) (node (lf 8191327264458147414166) (lf 9298194964217533874272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 96766553096206) (lf 8523800679) (lf 8523800679))) (node (node (lf 84628054252200188107210772) (lf 1026933971449659397) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13624713411) (lf 1008905279020630068) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 1022420479438716948) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162371) (lf 104463537258516) (lf 3162371) (lf 3162371))) (node (node (lf 3422855203) (lf 1144037459715145824) (lf 3422855203) (lf 3422855203)) (node (lf 6107521035) (lf 9298167931624653324364) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404901) (lf 1022431475763118118) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211591) (lf 990896381961420826) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 108863462883376) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 1144027563506122780) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 1135043453861691476) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 990895281510252556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 1135002771930857477) (lf 122060556402776) (lf 10805715085)) (node (lf 12416622745) (lf 95663552102446) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 9150666050922397696102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 990906276760911886) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403070090) (lf 126452763508820) (lf 10403070090) (lf 10403070090)) (node (lf 918844288368394372) (lf 8855446060660679245876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876195) (lf 1022435872735952918) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 84672461881366) (lf 3326221) (lf 3326221))) (node (node (lf 10846892702916925472774) (lf 1117019160351539302) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121510062301381) (lf 113255738146894) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 124809335210040) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473749) (lf 91270202834976) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7379454317793767374980) (lf 95660598853639) (lf 14899675192) (lf 7379454317793767374980)) (node (lf 132503030849681) (lf 1135024762163740700) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107586579) (lf 9150666042126304673878) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 5903624714399380570126) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1035926879402246196) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810909) (lf 1135002771931217966) (lf 68723570810909) (lf 68723570810909)) (node (lf 9150593986187843141784) (lf 1022408384273760268) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531562716496056) (lf 7969687075554907602964) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214813719) (lf 1026938371845161046) (lf 2214813719) (lf 2214813719)) (node (lf 127008023109831) (lf 9372080995515052818484) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 1044959918455324698) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408159) (lf 7674692293861860409366) (lf 3408159) (lf 3408159))) (node (node (lf 3288670245) (lf 1144052852273938437) (lf 3288670245) (lf 3288670245)) (node (lf 44535523139599) (lf 1117005965339344974) (lf 44535523139599) (lf 44535523139599)) (node (lf 130857723248842) (lf 1044959921408114758) (lf 130857723248842) (lf 130857723248842)) (node (lf 3473755) (lf 7231979448788838760480) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p34584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12dc16751cb88a210b28a7c3c107e11cb618686350e0a1cb488ac8630e861fec5abcb57229e44528c9c75300bd445688a85048e770c5c39d44fb96ae1c1c8c988510e961fe488a84faa39316542ee51c78c2619aa8e2c6272369470e8b587269057189c39344fb8e0e13ea2f8c82b0be1470631d8734a37f18fc13351bd8d9e1cd28ddc7030d821caa8dcc74310a546de21c865aa2d71c1c42f88630e961d0c42887fb22d617943884f3f8e0e0eec3068f3ea36b1c1c40691750ff21c9c3a5867710a21c2a8d9c8610ff145d638385070a0a17a48ba51b1861e1cb28d7c7050e5946b603b807b035d46ae1bf81b2a35318cc39651a7834e46960d89024a34702bc758480d8e06217c431874b0e8621443fd91a28e8f1d1c40651a38a0e14142f2867b0e154686055819489f7453c28244f789ee01ec27d44c58d9e0c5439c44bf898a1a3425f519f8c7a17fa8cec3c9078e00b28cdc7050e1646668ab87298e0a1afc31687288b2315742c851978ac2190c1bf86d30b3946561e0915aa3271c3c8c8c69f168907a60f4919103e22dc28c8c6b70d7e2df418cc3190e6d463e2b0856503e520a63a588290be1463630a913b046a09f40f948018e8e20028c5c60d23131c148c2870b230f21443a587f910be442a8c2c3bd0c661c1433b867b0e4e11c4281518390aa1fea8c0c3c5078600b28bfc72708e311c43fd517d8052057a1a3c095068e03fc016517b860a187c11a51798b4216328bbc64d10c945d633f8726a2e7158c2b2802ca2e31b04393516990b21f2641b87c8a2cb143430e8720a2c719648afc85310aa20c2417d0ef105d456e31085fea22b05645194f3f90c61d0c3fd885f0e962144385867b0a0539ae3138b358e0a1ca2482d00b1e7e05b473541ed8abe186c2ff41e983da44545be8b350be617e40f68211041624145bd915b222a2df40f487030c4644ec17b87290e1e455e8ab885ea2b71a4c34e857f16d544560f6820d0c922af4185863b16ea192455e8275062a4152482c5f3120a07b20f4c6bf03d22dc259ac30d03ce2af2482c30522751936423881e83db44545ab864d157a07b43258649166a2df41de8b7122c6457a326cb570e0e44540e0864d16fa191c59a83bd120a1ccc8b282ef05ea0bdc182815516f6456c28351658c762dd432086050c062dec5b586af22c945561b88590920b4454011823d0c9a2df43238905166a02fc3f5c0af1dd51d1641088370fd5193688a916916ae1c1c0e0862303ba193459a863d16ea45c48aa85ef061a1d128b8c23d0be645be11a823b22db038414251698d7e45a28aac62322da2d5a326cb57222a07040ee864d22aa2dd28a8c72f22a2093a8aac63916e21afc31185f322de08d4137830d015e45528b7c6bf077a45b617b872710be218c3a5874310a21fec8b5830516f545ae38385030cf61c3a326c3fd0e4a08f488a864f03de19328b4c1ef16e109062f385ef0cb6090420351658bf217cc8b2516788f2125a393c7050e4d45962bf91050b09458e3a187fb21ee2d1288acb57222a453e23d8b44a22b453c3228b710c922df435f87050c4644548a7864916fa192c59a83bd0e0a140a8afc6bf0e0a188c8af51618ff221843e25115a22a1fea8afc8630e4d45760a982eaa29f24140f9864116fa1c143218b350c722dd455e862303ba02bc188914f0c4609d412947458e5e219c3a2879704ea093a8adc71122b31fe48abc86110a14556382872f22a2094a8a9c8370f2d45463cb883710cd453e3cb874510ce1cb23a9c82d0ea5453634880fd0595452e19e8382a29300f410581c103b5451e07281b681f303e434851458dae04a28a1c03b0d5a04620d9c6d50365450624e84a50d21403e1c8839b201d44fe01d814b00fd165e2b085970bfd44f6028834307820e0289dc20d041608d289cc643226f0f042ff5135809e083c03f411181ee044225ac0f702960442257c4b5095e1a42899c14f035944c602883a700fd44be07b82a5022144b60548621046944ae06f81ac8f0f213c3c35129829e06d2000c0090006000402f83730e9a1ef642687bca24f117403f5125815e0652891c23b046a0bcc04680e10151448630b86af0e39447e1d8807ea23b03d408b511b80e613e288cc64b0865445e4308806a22b1c9c238c74310c511ae235807708e1444e21b8536a223157c2be510f8dae1a42885c7050c660ef4393867f0a05441e43583350e931d243d850ff87561bda589d0ef100d142e87f8cdf19c6142c5898ce10d52440e30f871c96271c1488682ef162621443a5885f0e5a18d48854b138e0a440c387869f18a1142e671830f19c61c14285874b10a20c1467082f70e1e1a841808b6e8a17217c3fc8ce30e0a1cac396867f0bd218d4589831305ea05542858c9ea1ff441c87f910d86120bba87fcce30d721c1487f5107a20e0c14670510b86262c4a884c2d7066543fe87f872aa20f338c35c8705220e21443a5885f061e1caa883c69519c61c14881870ea20b0eb42ef510385fa2a9a880c7050ff21fec3a5874310a2218c38585e30e4d43fe42f874b100e314455384d521fb068429a50fb8d2a183438650f98d360b5c37250f78e0e43d623d8502a1e70cf41d086ab06c543c63d390ef90c2217a876c74710d106ce2b0864503e216720d8c1b100e606ca2ecc6d10e79175e2eb807d0bb1) (ReplayFast.packedGroup 6 0x26aa45ac10912e921de01788b50ad2490c13783090c1200ec17d86a10e0621dc7aa48b5a48609bc1848609007600fc17d86a10e063d1443bc70d052620fe42e8749066120f638191990e19205e24492268f9f127c348402f8ad600bc34587cf0b86278c01f923d13aa2384923859f0ab600e401e82370cd23c6445a8817007600e46a08d0702da363240bc8e10bf217f4035801100c20c5450080b7116a1c1490b819f128e1ec60578d1c805f3c64017477f9e363f640b68e54805f00bc2b5c039007a09f411b402f805e15ac3bf898e8ad701ac0088061007a02dc9298ea486db1ab41b6402f8ad600bc3bfc8e1007e48f44ea803912de0d4c49b877f10ee0fd23bfc3c1102d15ae01c803d046e00fc91e89d5005e1dfc2b588e124a21f3c2e189e30ab609bc929900b0d960db4484869108ee01ac01d801100c20c5405b8a011cfe347c35f8f15051a1ec434187b3107d1dfe01f923d13aa1f3c34286f112de0d4c49b88e124a201bc03087cf0b8600540f9803f00720b3408d924d07ea0edc4d3870708f6140c3fd88550efe494c0cb402f91c2494403780610f9e170c00a81f313c600fc91e89d5002e01c401789b9249a20f433890430c7a09144a3838320b2100482b483d84de0db441e86a5121120f62ad803b007e1b2c1b6890924a63c2c6c88fff062a3c541468a010f561a4435f884708ee20f24dcc06f00c21f3c2e1801503e6238434286ad0de21bbc4848feb059a493440b806d0026018409481a71372389628d855690ef114440bc0af128d00be017896e86db00ec01e924e805f1f3c2e1859f007e48f44ea924d24aa1b2c01d803d005e493c484402f80d6018401c8011007e071c40b8937005e0fd475583c1017500be4f1887700d600ec01c802f0022018400b803f00e224dc1fa83c1128e0e0c05d8ed11d0238941b6813302da032c91d48178d46156c305856d102e20dc3ef88b502121a4423b8490a4ab1ab4378890924a63fae01d803f1e160a4c7f55253833e22d2928c30d248e1b14500524f85c20aca926c7cf0cd2490a3e7c7cf007a36cc3e7803f247a27546fb924b8ad2387a924c1f71b814886910805e8f9f3c643e7523b80be488405150358c7a115c3354f1980da01ac0d64f1585260a54197498f807a00fc81a47cfa476263c4f187cf0d5a24244b7803f247a275401d8061002e00f403888b502123c5478e8f1906a60e0c49b863d08a219aa78ac8b5007600fc0cf8f0b0ad23c52923c309061a2804922c63b0e6d490e01c803d046d48ee4c78061002a01bc0f990bd8c7e09f4336498f8f9e25bc342803f247a275403680710c721664335923b0822114422b837f126e26e44c784f906a6132c85e523b8f9e1a1492081f10c7219ac2cc896f007e48f44ea806b0022018400b8071128e02ec1c0924308da491491d8a00a48b47048f584a3056e1bfa921c1f111c200fc23084eb126e1bfc1a982b723d6280418680af1d8d490631c859a8f9f1f3c500923f8d8a43d631d8f23862a1cda3e7c03f247a27543e789470c7a19ac21a84511e451fe63fc8861100e14c2791c9370c161c144b78353134e0eec87a885fa2c20f423f4c6c909d61bda3e7c85f137218cc38287cf0c7218fc4f188e10d7e0c343978865108e1fa436586f709d63c8c92047cf90be26e4319866b086a118449b83b9247e100c3e788470fd2490436586f6a4831324275898f12de1b048b3523f86d2490437b859909d648fa920c6c70d9248fe4f18f2386e2263a42fc3fd0a5a217c31f8f230cd5217e470852d07fa1c1401c803d0d961be4168830d2352217c43087a71e4619d4137823b05ee0cc2791c06b00e248ec2364f19807600f47918f1f0b123c6291ec55f2479207e40f88470f9d48ee2288725247548f635585cd0af948ee4dc806d00d606d491cc527246f069c8125235906e205a3a8c8410ea2017a224c4492403480402f520780be481c0e45233902a211c42b5231828a01fa917c25703e548b690992110df51da63f7884d0ed148ae27a807ea423053c908522985ca01fa913c4e7021a48963f88761909e1d82273c39709cd488e02f809d24431d643a7521f89ea4876234807ea437013402782cea433211c41ec83d0d05485e35f862d085a0da439791770b151d1636184970e8a162a90ac7d50eb3213c3ac521382a24846072807ea41f013402782cca41b0ebc37b520b81ce01fa904c05f0396481e3c3874ea40b139c3a9c05f0ea61fd2900d2010ea1480e22587f38fe6480642087d6a3ff0a0c03f478990821e228fec9d913b601fa8fdc0dd00fd47e60ee82cca3ef43c419851f582a601fa8f9c51b06fe13b425f81430aad47c613e863f04d547be87b869f0bca1c2a8f6c2cf059203ec0a281288633192418c51eb8d9a190439b51e98a6e445e88b87f8a3cf069c29b51e5908e1fa28f1c80f0fa547860a9821923bf03a403f4821906e20828eec37f0b31476e4048534a3b309bc13351d788fa140a3a5c7f9034e1d2c4038536a3ab0c1439051d390aa20228e8c8510f9b21843e651558aba45528d8c6bf0c5a1c9a8bac0db017144561b8858a96af06c48104abd901a45d23a1c1b11ff91cb62d0865883d31c140f48b750c4e44548d841e9861e1cb455e87050c7e09f45ab87fb0e86218c39581e90626099a5abc70516ad473e10c82eaa39b)) (q (ReplayFast.packedGroup 6 0x79602381e4821b00cc086437580920dd21b9c04906e50dde02483768e571c14395458d8aba16323b9c8550ee5201642a88128d07218434147e590c2206a3dcc8610fc91df6430877c8f6720b43dc478b905a1e2a3aec82d0eb91d8e42087628f071ecc3c1477b8f661dea3f6c80f0fd91f8640787e08f97203c3e54781901e1e023bcc80f0ef117c641b85f08fef20dc41a47dd908e21123d1c8470f451f6642387dc8f77211c40a47a58f4a1eea3e1c7a5104d1ede3d287f68f431e943ec479f8f4a1f0a143c805050d1e7640288248f2720143ce478f900a1e4a3c6c8050f191d5642787548edf213c3db473f909a1cfa3abc84d0f1d1a0e41d8682850f1e8414347558f3e0a1a09fc76f027d017e3ab805e8e9f1d5402f474d8e9e017a3a0c74d00bd003e3a0800ea4c30d4c30586a307aa026411d81c50ae545e6312855d22f11fee43188550ff614228d4c70523511c2e381870a8e231c0c38850fb8e0643ea283c7070a0d140e38385028a0b1c1c28245098e0e14222b7c55b0add15c62ad85708ae7156c2b9434380a20d0a205c0510815477602591dc9ccb185473250018ac640028bac04b22e949062b092409e9711447a54e698c2639a239dc6490e7545160269144a29701448a5525f8c6645c225ac03b0969044601d811083e7013c0f9438580a20e121c4c05107110e0e0288382870301441c0438780a20e1a054c0390151070e2b281c28693158c1a441178076045a089c03b022502ee02580ba817f012c05f459d8ac2167288ec03b223904a60268128817b012c05e40b7809602da05cc04b0171045601d8114823300ec08c457f8abe15fa2c1c55f0b05166e2b0859a8b3315842cc41db807a076a1b0c03f06c10d7e01f835e86cb00fc1b24363807e0d8a1b3c03f06cd16062af85808b0b157c2c252278096489a87fc70321fd48f6307923ca31f013c8c750f3807e43ca92ec1a71fcd1cfe39f800e88930e3c224525b816e496604985fea4af017c08587610e9d495683590650dbe413a929cb1f04ea33aa928c3850ac60d14348524f8d220404921524d8902120c01652479ffa4224297908c902f04dc01b8816a48717f404b9172a4573ff4838832d20a543b6014802107951f4e316858c8e5f1c1431984070e5e43b43e9522781ba103c8ee440b88160d0e1a18382a42f1a1c34586f6a3bb024c05c51d3862609aa450c56103e222828ccc6ab0b9a1bda87fc7070e0a32c2850c6c90c7a15842e191dc8e031c0484dc051097d426631886bf0e5d416603f9131009610c282bc56503b608da732c2831cc9410e83f832d204931ee35f86c118f54106767824520813cf61728f3c8afb1aac87f857c9e8f04947a350338d92130434486fa8e031b2425f84c1068a0e0a37fc6ff0d0a1c02804cfff0ab1399e7338f3b02da4012801c151036d40061d283ab06913ffe279922a9fd705840b68e449fb3051c0a286fa9f6713c42614f558c7a10c27a5c63d078210ba7a3c4f1097d3d0e90d802701f607cc1674f3d85c601fa79cc6cb0baa0b8c37c4f1b9e963a142008f469e333b34850840121353c568008ea90802400a785ce991c42059c73f4eab9f5a3dac0c58eae9d4b006400d815e9cdb3d0c7e281671cd93a060cf81a7153139a631e84510ce1399631e845b0ce1395631e85d308aa19aa6c8d0ef1021214e8e988529a831a2425086fa9a3f1a74304870d8e061c324f1c561114126e636292448ad71b1418c402f8ad600ba3cbc1a71b3d1c4e01c803d047501861de90f6805f1c4c3458561005e01843cb48fd833e34dc67d88f582ce35a23cbc03f247a00e401e836d21ea23d446188fd121e182434e830d107a0bdc11d4061805e0bec35087130d16158401f923d21ea1e5c030830d119e2344304898e80c300f46d9803b1a9e0a4c6f182fb1bda01ac00880611bea0bb415c80b71b02359c0c58d328f2f22f478c819f1b3d1c4e017871313721c0c01f923d007200f4365836d11ea230c304869d061a18d44f188fd0b8618e42cd877f0b3219ac0ee826f0bfe08ec20582f711d61c3442c88370f2e02bc12949e393720db4461830d007e48f447a869d0c1220f417e888293731b2c1b690f5121d269e31e84570861241687883328e1f1c0c38748a18b861b1c92047139e321b2c01f923d0e26233c87a89d9061a00ec01c803d04762284482803b00720bb445ac19f1e2e394c0b38fb090ef18f422b86708eff170c31c866c8e271c4c3658039007a08ec43b877f007600e401e8fdd20663c9472b830d02da21f23bfd24511ca22f4185803b007200f43bf487780d6004403082ed016e00f47ee8eb503023eca389c02f10ee1c4a453c47d0a091c4e38986cb248a00ec01c88b50b8627a446888a7061a241245ac03f116a0c3c8568569213122d692288b48fa320dc3e8471385f61b2c92286a100de018400a858703e618243658703007200f417a82c9046e05544c788b50de2197c34885ff08ee0edc4d5871322b214224c7c30f107922d647288bd061600ec01c88b50ad23cf4734816d201122d601d8039007e3ce47ff816d1cc921de017860910ee22d417d85c306121a843818039007a08dc137870d114e214c0cf88550f520cd245ac309005e182435082fb107a22d24a3c1a71ff922d601c803d062a08ec17688bd033e22d401d8efb02b2) (ReplayFast.packedGroup 6 0x1b04395532d99de14ac60d86d70c664cb459a8b1d0d7e0c4c67093ad83e20b3a9d5d35f0a26147c60d937b15622c740ac9391833e4e429d4c30f27314e8e067844b242b4854050535fa746144c29f935f02b22acc53593a7861e4e6e422939910c620048d785e921ed4d7e9af880127354d7e42d935f061e2acc62e93a585fa4dfa9afd39926be2aca9d1c5130a3a1b4418a93a1a6f647ac17a88471e8601e410782cb273f03ec0944f439e8607cc011815ea73b19fc2f48502a737141423d8abd18b94a561709294a73321a442d91af0e56178c9cbc6770e154e5632393938da23c8a9c8c30b26594e3e181871ca6eb1ab49ba53458d964dd2997c4d50a6929169a28a450a364cba430c63510c14e363fe87d90ffe48d462e8cd717aa2acc23d86a30c160d4c2488573020604240e28b790d620ad2522c5050a0605641dd8a44a6a3317423d9350a71707142b753898c861b4c1bf8598a6c7331c62e8b7919da11ec26a848d269304245595347a68e320428d8c1b077a4d229a2d363268a056423d8a6aa70f0c44395538586224e029c1c6090e154e0631a91aea6ff1a7c387537d8d621c729bdc6d106314de635486faa6ef1aec90c537585c21bea9b9caaf18b24dc60ac936f88f614129b6c649062e1cf29b5c3530ae54d7e0cf935ea6d3076415a536783b2448a9b2c3bd0c6e10229b1c5050a0e11ec1de8be4a6c3069c0cf8a94a6b74d6c805535f85fa4d768058fb105da3ff29adc2ed1f614d668ce85fea53f1acc94f53578e16455c3955355889e0f04979c64325e54d4e30c86b322214d46282815915654d3e3628738a69b022c016534b8d8e16729a3d34710354aee35092baa693141c9a3c159156112662668498a68b140c28283bd02b229629a1c6b3268307642bf533f901a1caa99ec3bd07762e2a99dc2ff26731a843875337815e18dc12853358d2a1a7c62c46838d062142999c07d00f21402998c69524f54cbe23e847b18514cb61de80af0a0e4cae0ca878310054ca606f83f4a64f01e40d7532580ee0d82991d1590a0d4c861808238a63f3fe480382ed1f5d08b611685fea63b1d843a6531b83b24c6630d8584a62f1a7c93d9315a2b23502989c5e50e154c461818722a61f192c2ff530d88f2122a985c72b26132c4c29a53078d3e132c387930590a614d2981d201088d4c06187872aa5ff1ae434a92eca5fb218c8dc870aa5f7182434e870aa5f30c3c0d38505100620048d9878310d2201c0ca91b1235e14dc055850b0c4610d41bf842ca5ef11ec97252f5829e01fa979c37f08514ba69748534a5e30d041af52ef8d9a190439a52eda202140c2f285e90e16455c39352eb8d4e4862972c69f108a4404281886325c94ba64048807237243bc973c70b0bc61c9a972c5e90e4d4b8e0d8900aa5c30d4c30586a308f2122c3ef87db246a1ee42b6849725bf167c1b48598a5bb200428252db821205da884c19f22114b662cf84c90dc14b5e8ab870ca5ab042417f84910e1a4b4e3f0885aa5a3037413552cf867a0e02932d26510b54b360bf8498a553182c26586a308f20d4c24583d10f921f7a2e7c6950d7a4aa426690f706d21ff42e78598a5971a5c23e84cd23d94b26286928ea58f16742cc82110bc14b1627985c90ded4b0e0bf8f88a583405c80884011d654afe2448f52a57b460c28152bb85fe1c3295cc1a120494ade30b86af0e354ad61d283a70ded4ace1d990cc8b9f1f742cf86e08afb173c2be435d8c320d7488852918c2e4a428f6c35323d94ac604880b6a55f46e442152ad82a61402955c21d0bb5476e34b85a30dc5208e42291da8fdb1f743fe449b877a11f440e88232306478c3f685090812062c24d52a988fa133487b849723ca1ff2953c14b02294a9694c8506a547024405f52a18b4644b6305912ca3db47b46a0529f83b20aba94ec8632537460c6a05299a2b21c3294bc35321814a160d08159250921168c191b910894a5635682b0a527069c29a52918d5e4442947c61d0e354a360489174a517024405c52898d8a1cd2943c64923794a162829283a22e14d2940c56d24ff122c3f08818a4fb144438d527b8c1a1c2a93cd1590e1d49de0cf901aa4eb1a54939c60d24c649c68ac870aa4df037405e526d8c3a1c72935c647237914c626a8530a4d3039c0d75267830214da932c7470a61498e23e925b8776140a91dc6470a3e1cd2917ceb3030e3a5a90fc6a90df1484610d85daa3df0ef428151ed8916475e3ec87fca31b1a648a8c4d50dc144be1dd8506a25b0d4c2b651158d8a42663238734a0af036c05e442b8bf610aa39fc33d0709047e08e811f0e7e1d027d9c4cd0dc135061dd90f68893012422448a7806248ea120c63704812186382915090ab012c92d484f8abe415a3a2c55d0e892136233921e908f486c8f648458e0647ba420c04f231920ee01c912c8afb157c2be48378d8644523e9c55d0fa520d63829098905b1a346a04827809e48ba412c2192421206e38288a6902b1b247d948138e0e475a407c14b225d163e2ae858e8adb156c2b6410b8066042a2c5c55d0b15073601a81cc839700d40e541c9806a07221abc03706ad0d5601b835486b300dc1ac40a18062028204ec0310139027e018809e814700c40514121808a0482087c033021d078602381e083c7011c0f141df808e077a0e7c035039d))) (q (q (ReplayFast.packedGroup 6 0x448aa4cc61f0e41525e37194958fba20caa49c6d30b315246a458a1ea91f16fc31c866aa91b1b448e0548b8c7646f29e6d3cd1669445628f9114a9130eec23d88112366140aa43d2350ffd52163e58818a9070eb41b354818d96487aa3dc37124be219c3e88402a8f351e4a3d547fa2b21412a3cc61f0d261c741839478a777069c9dd5479a8f2281aa3ec6270c0e10fc32b547b943a1a7c50654798d4e2832a3bc59f04de1962a3ac6d50d2151ce26a8a0ca29f113c8a7545ba8b6219aa38c19f061e441c59a546f856a0abc0a58112a8db1814a35c2fd0e2151a60ec861b0469519e4028830a7cf4f9c43254658b6215b2a31c80510854e2e91a938aa8c30544934545fa1de2cd2a2ec5a10ad9516e3fb86589b2336442b754598c0a515438882fd1419515e08d82caa683186c9a054558d3e1c2aa29c50b19795136a26814702521284a2454518baa00bc03f544f88d611d406e8432a89b03f4a24544b81ce15340d754498dde1ba43484123804e008409193d0a88f0a4c0e44381870a0e0489e8afaa88b03f434854438116035c05493f5016e51061e0864b22b550fe3228266a87b03640d6543b81de043a9a5c5f30bf60fd21fdc5db269617821f9c3fb0bee0fca1f7c3ef07ba17faa1cc149022544de1b1835f0c3244daa1bc75703be08f405b543582da028aa19c3b108ea198c32e85fea86305b4086541d8dea0ecc2ee85850dea507430785dca85f1acc2c2476d8f3e1db2218c48906760d52215c42b08611e4e02480451f1d16ce320873c8b571d3c3c9827a83c314bc87141cb808e00d40dd85ab03c21d5c3c287410b66072a3afc3550f4a1d7aa16c0e908e950ae1f28474a85301f403c84f899a701e46695427850a086410d86fea84b0e9c1c354238be617ec1fb54218a5a06c2904c65521d516ae01a85ab0b424822a0fc07d00ea11ca1abc5a106ad507637a85dea83710ec9939016a83303d4089532781ca4c9c14251638c0a458aa0bc3930ea15056074847300fa0a12a09c60528231a84a07c2fb0e1950363688738a8171b5432281f10b350ce619c86590fee1eb2a04c61f0d621c8a1f3c3d907ce17faa03c21d07661bd42f0540581de0432a01c57703b55006085800501394ffe07b8112a7fb0afc34853fb8af20d8a9fcc0f102ce04329fbc08d01511d9e3c68766a7eb022c06b80b8a7e71a2c16653f18426076a8b1d1630e154fbe8ce8afaa7db1b2c16453eb81ca44a29f4c57906cd4f9e3ee86e2a7cb11f423c8c3aa7c7178c59a53e185760adc92053df82960a8417553dd8daa16729edc39b1c114f663c6874ea7af067c54d45bd8e9e1e742de53d584b602da9e9c1a915494f4692684c0a5ab1a8496a53cf811602da39fc3a10e7d4f363ee8864a79706ec0e453c99a9a0a546d8435da2220d7439f4b13962614da9e3c2fb0e1d4f1617c8332a7871dec3f153c1829a04629dfc30f23514ee61938ff0a767455c38752c58996042423c848c9e87036405e4d8d8c8607bc2ce4afb8c8617fa522c08d02bd20d69dc8a451e8632ac9df850d186e20d463386c108f20c143829121192e36349c38afb1e2b0c4c1774d8d976a0d4c30586a30ab6219c43292350fb248642b98491038a0a349d94835948a2a240cf8f4319560c3c9df853f0a7a4ee428d8bfd0dae20d41898d8d05de0bd438b84af0d223c542418ff38122057a41aca89033e0c3c57d83050a1a2ed461b89a12242325c351860b06a620d443392350ae6071430f9122906b2ed461b9121192e0d4c9db8835194e327c35492c527860d9c7f953b382062d549d982b4a77f4ee45228a89191a06840d8830526ea3ff435893c0a77329146548a891e8632ac187819f277e214487793b9237646a4633851b17f94efe6548a8905fa144c99d853f16aa0c047fe53bd8c6a2cd2754c18b1d510a663d182989e872914544819f1e8614fc28f93bc9e873d0c9df53c385ee440a9e0c2f916a94efe5228a89148a144c29f851f033e4ef618a8bfd26d64dec9518afb061602bc75453bb8e8e14d29dcccab0a4a149c18791b1235e327c31a837f03662bea9d9c9a10e2a448a9d8c6950e1d4dae18a82f485e30c54178532d899614d297cc60b26d5334e0398284948b4cb497c850d19a629129c6c31305e94b6e1dd83d499a72004434932d27664be428692db061e4edc3fe87d9060a334a3b4c7690241334e89091030d261aa43588aaf19a631645e88b7506a611ec9b9c10909214b6e401877b156605640cf937305ee0c0c96d5373a2424e329b1d19327614d463b484e2a5f34ecc293852525f24cb2997d1b30ee14be618293610362144430e871d0d261aa435892f926a24dcc18786b91ffa1cac434874726c611ec2828159265e2a529b1ca6b05f22d0a97cc51107821ff440188010fb21dec4349363061e4be40ac8aaf276f1ae439552f9a6c24be454a8c4316be042417c8176a5f30c3c395867f25f14b6e5598c5d25b62de29d9d32d276614743688315272617e417782f50e2e1a449dac0ff090a00940af53b3a65a3d0e18a86d127264dec8f585f90c8e0bbc17a85230e2e1a4425882cb059e083c7a153b18fea138a9d5c6a90ded4dd630f935f860a1c729a3c6cb26e94cb69af8513275633bc9a3935f2756144c558880110d2200c3c18cef061e05640cf819302364cb428d8c81275f) (ReplayFast.packedGroup 6 0x199c33085fe835721fc0d58a1d0e2a469c50941ab942206ac9728a0e85e3039480142d988fa14220d5c2d914260bc450c8a0d1416115c31e81ab143a21fc43e91d114124544306887b142e47cc9c4837f0b8a171c7aa80d920b1474631e86131e9639a406d8e1d10a921ee43d8a1f03562874a3c94890e15454628b8554941b21ec50f8a0d142e1afc0d59458941b0b64509887b143e06ac50e82f1143228448c59189141218043048461291e2852503c85121de4efa16cc2d9141922061e0845125e50b6616c8a07035628744408d9185f64dfa440c87b143e51e442b88510fba43bc8d88a171102286c35c84d50e4e1b84319859f2712282a440c87b143e214487791b1142e0bc495f8a1885b321ec50f81ab143a0bc450c82d9143628344408851236643bc8d88a17214252845054881a8f24e0ca2a8a150c0217346c842d990f6287c0d58a1d05e22864a3c86b9110246e49988a090c2645442cf82d910f6287c44091b90d7206ac50e947925cd454644091b91b2351e49c193431429220635c94791086218c39391b10c66285c5059389141a167c8a8487b90fe0bc4a458a18835721fc1788a19292206ac9338a1a83570c1435c86d90e2a0bc450c861110fe06ac8d88727142e18cc50593890b8a1c741bf86d30d1252dc26381470a0106ae43287dd0356281c35c871514260b5ca3941ab8e2a284c1788a190c220c0c3588723141a135443d81ab079a144243dd10d276d06ae35c8715142651e443288690fba1d1c43d86e10a6a0c8c0d5487f85e22864a638a1f1b2221fc50d888123a22874308938ea3a3531c50f887f1436283435c94a691031ae4358945890ff3644a658a0f0d5a4d148a0888110fa0bc450c94cb141e3644a5786ad27c2285ca638a1f0dea47441818a1d10fe378aa57c6ad0d921bdc37c84f109de450417385f50bf201fc33680e90cd54f8636494d4a3a31ab41799345252a13c49ff4d91940e532c50782f11432536450d94dd142a532c50794d914361b24a638a1f05e22864a3c861524ce287430493e1142e158431c90a10b8649942cc85ff141610d46c88369076e18cc17b840323a21c329f0d4d91436499c50e94c7143e46c443191b929b5499631c85c30cd536461788a19298e287ca658a0f086a364434386a905de287450683090c124994a5786ff29be4f8450b54dfa8f2466aa57c2f114321854a638a1f0b86174c32e8669142e17fc11c86bf081a0f6407194af08d9364621a82f114321854a658a0f0d92531c50f947926ea287430492650dee167c2e18669142e08d48d881c51b21499626484eb141a284c9329454a9bb1b242af86ab22824662a6cd4c7143e1ae4a6c9459a8b22872a6dc2fb1a3d536638a8a13298e287c35c82d729ae21943ee9473a8e621eaa6bc30f276d4afe85092bea9ab158431c85c3095e1662a69c61126fb0c0c9be54d18d960b2aa67c6c108fa4bb233ad2d70e4d19ce33a85f30ce5532ea658715143a2844972c47d298e287c36092e4a99b184c230866a906f157441b54cb8926532629193950a49531e1788a19298b18ec9c954c18e1645648f747f98ff247ba935c52124d52bee8dc941290971c2c262d2af0dc10bc64258a1d0c0a13145078a1115f6287ca60847d28f21c2c42891b30a0a055417854c1898a283c508884b143a181417b94790e1a2bec50f847d10a246cc282815526d5212e42592678d524dd2425ca11098a283c38a8a1308fa51e450d86bd09a20c148908a150b621b84421918324b6282430e871d10961ac450344c594222bec50f9479098a14742908a13141653049338a1d29870c14177526788760ef431486050e162164428885b0fa246cc3a3840724ce141aa60ca13141610ec57d8a1f0c9e1ccc0d881a71b3e405c235915b07ae4082a5fc6cf0e71131657d84c5143d072e10181caa97b069c8095495a92a195a2ecc6470bb152ee3f28850a97321643fb8656a913522442854b786fe1b4c25e52e5a5ca2832a5ac6cb0d2152ce30d8238a96316c437054af8e2a2874a53d2f71421516650892f714192bee31394a70d7e1ae43608a171436283c57d8a1d28b252b642890ef29512bee2b086a9221e284457d94ab900221a4a54c30f235d529e313872710c6460c8dc9459143a0c145068a11294b11ec282815505e5528e877930095f711dc92d8a090c3a2bea95fd3bf141544e62b0913895f715848f7850314160edc57d50c3a1864afc87154a180c22842a4fc34b0ad9526643287dd0dc1522687791b090ff0b44a4c86050c12286450a887f14360b5c50394818d66076418082ae90ff21fc2cf9481142a1aac168949c90ff0b4435f862d28f2527c2e68a150c1221fc91a856f2912071414782f7140e1ab4157549f85a252643048a150d56527636586f8a903167c2d18a1b290228743049498a9030b44a405499a8f2522418d919aa91351e44c7487f90b2219c68f831b16690b6643287dd05b121eea3c86e485b351cc37041ab8d721c54509947910fe21ec5068a1109aa11ec9db886510c621a43ec87dd23061d1c24586e523de14c429a839905b60b640d59302a2471d6c04e479984f61d643cc484b85ae1c545099479141a135437393bb10951c56182949926ea1abc50a8a0d060a459450483530c1651e438a8a11224652242b9549ba3663502891c87d038a)) (q (ReplayFast.packedGroup 6 0x21406792212b2506be2a481aeab5f198c2f055ad882602e2ad5c54902a214023b6c1210eda0dd2ad4c3fd0171569e013947503e556962bc85dcab47054cabf55a182ce5642acfc3ad06c556761d38384858b0b140ed559b87d602a2accc1530dea0ecc27e559781be02a2acac33d07420d7aac9c0cf079e027aac8c085013d563e36785210e79563610e807eab17054406c81b4ab131734307866cab0f511409455858116035c054558381ea04a2ac0c2bb0d2155fe10e82eaaa9303dcaa454178092505aabec6ad228155ee009801b00fd55e6008801900fd450e8a18112aaef03e4089557580e601dc2805573822a450e8a180f8855304541548690aae311647ff556f85424a9aab6c2a10969023e04785feaad7129cab355698af20d829fdc3ad27f551e630a9478aacf051c9cf52158072037c03f47bf872a03241e78083242a111a207c40f083217fa1aac38d06760dcc1aa876f0f7d1cf6323873caacb1a5438655638a424db2a04c307281155861a08364aabf183c81a555d883a10942ff425d84ba17faaadc0f10526042aaacc53f035d15de2bb9148aaaf051c2538128aaab06ec0239206aaa71e3c0f1555180ee01d41b1802b03b5553e086922509bd553625880fd0251552e20f91dcaa930534089511b80ee446aaa3c4232515447e074911eaa8b09640f980230175550e1549328aa831ac435781da9ae735cc0b8816519f154fe11a823b01c202a2a9ec4951ac944ee89d8827059550d60659434aa770b849945539812245caa9bc1a723a3474454855359af214bc6bb47f988f61fe2a99c52f1bb90a3e1478da51bae0a5469e5531818a34a2a97c23b2a5208e2924c2e129c92f2e69b81371b2d2dae148813502152da62d08bca96cf157c2b08b6716d616a45b44da19b4249246d8552d827604cc6a353cf81ae4f3a6b9cd7302c63412a95c0850139371e6e38dd7065637126e3c329065a371aa94c55f0aca4fc2a93c14d0a0153c606a80c71a5150660a094189a7f05240db4b71a9e22dc2147d5271a7e0a3c69c552785220a4c6d3552580f2075408c55239b12362c1938d86a6bf187c343935eaa430f94054551f8abe158ca884da1840607f46d0551da7b2073a6d5c037006a36aaa8dc1bb240d5466a8c816f02ca34d2a8ccd3f02c235caa8bc14b27fd54562af856306c9544e06580d31a1550063a8874d0eb61d84a00551187d60d92a87c0db04b60a12a86cdc11a0a05b469f4dc182de3702a85c01900c602a2a84c2a529c9541e704852f1c21541604580ba9b8305c467a4db59b6a374c0fc8dc09b6b081c0fe8db4a8b30e94a2c55039c0e14bc70755019a8e14bc6a254ff82c203c440b54fd954e387aa7dc07500e60baaa7cc07b00fa0baa553c55f0ac22a9aa7bc54b0e3553d60a181ac943301ac50c534182920462553d341154e53ce2d485b1153953c62d08b74a9df03dc08b54ed8222019476b54eb8a763872a74c3a928e5539e2af8561043a177403d82eaa9cb157c2b29144a9c7538c65985b11979538e2d185a91969538616b93e70e51537e2b48d8e9ab701240228d5aa9bb02a40108114a9b30514a6ac68b0d1e15842b184c3098210441c154cb9c3e531e70986df1bc52a9e2af8561154e168c54f54af8abe159410b81daa94f475c24652818c160d4c94054a19bee122470954919b1e12246cb548f882e4fd2a44c47d0a0951e61418670a8e7157c2b18362a8cb157c2b092ab24223b923cec79d0e9d51662b0856309460e12442c0e30ce1220e441888500fd50ae7098e0b0a5e367a9f0c3df07520d829c1c5a11c3d4d4634393458c3e1c6a907c68b241d3b5e01d8ed6a68736c46a682931bc14d062af856126632a8455785a115514ca60a58118a5cf157c2b08c4f18ba168462b52e58abe158403480670bb54afe687816d1a914ad66f0832d1ba548362af856323e70eac1b151d19526168454a51c981c650aa8d3c7250a4d45463458687076248328a6c68b0d0e4ad28a2c21503b5416608c8d4e9eab36246c182931a6d3b966cf8de3065a375276ecdfd1c1e12546b14ed781ee02348b94eb58abe158450ec07b00f2176a50cc07501ca037c4274a17877a141a509c0e908e52746357872292d7189c35c8b3491ef1acc9a0475385d61b649a88120855701141558e9689771d4c26f42c58c364442155c0471d72012476e82c5057a3b0425d86ad0d6623c477288f7074e0e8477682ab1dad23de35986ad008e3ae40248edd12063b5c5098eed05571b7c4e8896b1d6a12241558e8691e3051c25583a509f912ee0238eb9057a3b0416280491dba447474388f11dca051c25583a509fa43cc35586ef1dae452425d8eec91e3447474380471d720af476082c500923b7447884891dae0e8447b48f1808e3ae447882931d6a45242bb86ab1dda1b7c4b548f7a23a3a1c16280491dba43cc19e89030aea23dc7764a13842247224e8c6df0ad22742481c33d06c51ece3d987f491ef0b140238eb9057a3b0436f896b120612241498ed71d6a15ec1b144bb9d6a0a4c2b488f6858b284c7598143008e3ae40248edd1a660b0416282bd229a12ec0944a13808e3ae416082bd1d9e0c8c76044bb896612ec3484a11a28a1a42507c6d505952836310823a941705340884a098d2e519243fc0e101d20fd243dc0e726511c5606c92b08b8f) (q (ReplayFast.packedGroup 6 0x5ace13a967cad630c54b3856af8c361602b09c2fd2c255ab6019803709215aae2d486bb0dc55aa6185954ea7f70d049fd542fa85e093ab47c55d2d1d5a9e07c8116ad4b10e4aef465186a61a8c2ad83bb0c0e48d43e485f1225a19441e85485a90a4b6a7d9c6991f65594e34c9652ad4718a4a334a0986a62822b50c36307e55a7e0f882c8ad3b1b540f882ccac73502cb1c81b2ad371dec0bb4fb38d7a3ecab4cc07b2d2f01e42f0569585761382b49d4fb265244cc78854678872195a7dcc6290b62180c1a984391412519c32b45ed8bda4862797cfb929de3cbab48c16709215a3e3619218ad1b077416882c8ad171334246568987560d7a24dc371093620da39ec51f0e795a1e01e8039046550be0ee859a8aff50bcb43857e89331af424c5687875a0d7ab42c44f07820fda9b4c6b326d15a0e1808f14ad031dcc3d4567fa9f644cab3ec30b033e0cd2b3dc47b077a1424892c8030f063cce0cf91249cbf3ccc72f816d1fed59e62668c86acef4cdc9b791830f2959d60b98ff6ace70c04179567186020bbab37c3bd0a1146de31491b687db16a432c43db87b60fb42ff566d862e0bd2b35c08d07e9599623d9664acd3067c783566799a65922930d2350f924982b32c3bb0a11598e04780a8acc354fc046823aacbf17cc2fd83f0867f0cfc1b2565d8c5619620e9c1d3005945f6012917cacb705647d6565980be1e84222565780ee595603d81acaca71af426686e4aca3053408a564f841e07ca8ecc1dd23b15936a0c82b2ac97051c094564981ca06b2a1fc1f1287d4eb636a93acac8f16a46685645812a02341fb5643ab86057ab20c47b0a114d269a48b78ac7f099c8ba826cac7b587417a563b87e60fdc01f9180a8b71ae43608c2aa3770c3c8dd52bda2e211f495e88628e471434391538b8b621a5c301945b12d609bc433938b046958e610e83a70bc158de30a8670ac6b07c436a940b0592167c16886e2ac6709d4a2d5631a5460bca943c51d250d58be2d895da838707ac0e1562d8c121a742b753e38d721a543d487a7237243bc9f1870cabb718acaed532387764c8c97d562b83a2070a893c463224d2af60ac8abcac53185411a5627ac3a0bcab12c5b127cf4f9c4b556238d2e1a7462f545b8c4e180c4b585b128b558863628736ac3f18542ff472d84ea1cb2ae3c635015e571c59a53f18c4228349f88238ac3b008c013815eac3718d413a9107235d4a961dd92a4a92f525c32c52d7a5ae2cd290ec4672439047e022811ea8a3174ca2853ef8ac24fbaadac1372b690aa60a582a8a4a3014492847b387221eca986c69f2619576e30295daab4f463cad350d38d72434a091c06d024551ee319947aa83b0874a0e435d8c320d728f6c6a323d9213e2fa884e87c30ea41f0520b809a482aaadc1352ab5586606680a0aa8b036caa25431826650c2a25c149289510c61c88430a88f0804a2351db8d76476ab0bc3ab09f9569610b95a4ac2b105c93755f9842e57e2a01c2172805560e0a09582aad30eb4ab455638d9e558a9e5c1f7279528662fa8a189413180c504552f8bea54ba41bc62f106d584618282f29b1b1b546c647d38d7e1f4a413c20d104d203e01d880eaa0b05249ff42ab80860aaa481c3a11205035e06b95048b671b342d9531b8d664c6a967c3a1259d102e1d1840aa2970e848a5554f85f609d441f9412a6eb0c5417746018c02310c3018605187e311c9b3c6af26e9443609b954ea21709f411c51098d8a4702300c601298a3122300ca650bca178c30082f705fa58446234955ab2a1662300ca650bc618044aa910b172a18343058c47187e0c14933910d188a1ae459a886b0e9244249b38b3ea2172994b0a8c470c1230fc2af95eb17c2585c62285cd11ee2cfc618933b22d621448d9910aac2f585462385e30d2a1ae49d98726ac2b17942f183052c23499c622910d0d722cd443191832c21584e0cf8332ac230c141798c3102aa141ab07c471166956fe057863706222cd443391530fa209542f78408aa870ecc28051cd836607c48e651f5843247d23d9c131067612541ac87b309c513860a5954289bb0d7cadf836280bb137402e84e08e47187439155a5875a5692aa1d5432aed5836945864b2561582e03e80770509582602281310ea1581e355857eac0b01f403b864b24b318f4142426184c24962b01c0dd082e4a2ab00c63d0cde57fe2fb842eabfb13ac25f55fb8c9610b29f4c3ad27d157e62bc81daabef185433755f581b64ac2af9c0e307ca4fdaaf8c01f06c557be2f9823487c300fc07183e100fe007c1b0511f8436447aaf6c0950bfd57ae31e83c10c2617faaf4c60d07760f42905c1432415579e3679244abcb184c1e08f4b2bc70974af0c0db10a9577e1dc83d0abbb457c32d55db84ea1962aecc6a92591575e344868d0df520b625f86c9105a12f2aeac3a30705574e0a481acaba318ac12849d18c2e2742ae7c0af1d2a3b8c24a8edaab9b18841f855cb90b248d42b955c7ab8e0652a2ec60328b9572606c928aab8f1e0443450d38d2a19d2865cee321a61004865540582565012ae2d1930fea1392ae1c0ff0d21570604180c3013d56fe30c857eab7b00dc1ca9192ab770ebc03f55b9874a01faadbc42327e956d6086922509c50dde1bb879f00bd56ce29f81b0aa43038ca9055b1882e037405c522182ce) (ReplayFast.packedGroup 6 0x56454d4aed8e3e0c1438f8b2b06020bdc34c831505ea05545769665100620043bd885b0e1e4f1cb708b6295db1c7c180970e92ab18e44aa471f8e3e4dd493e824f0a222d9416b824f0db22bb4836471fa4fa1ac438f527d849e143c93e9375199a4c545b2527d96561a6493e9375199a183438588512ce646ccb18c1552cc949f69ba8c92965749f4127830116560b5c288971314814c5617d9092a4fb093c9ba8bc0a2ff45fc6a050a58a222742841c5bf271125562df8955222141b65e089d120da32eca7c835306ce420a845c6b124f941e6a4183671f330ea43354c739002350238fc24f0a221c7a638c4cd21c131be98a870e96970d4cb484b099ea2438424490c095db0be454d4a758c7a1144337424f96121a64127970d14ea13340d886b90db213dc187872b10ca1f74b2982d724ee28aa53ac6b9169629d416b82f9061e067c19987ab0f4e1f7487786e30e522cd42cf8c6f0c6a502c576424f849e1b6458484f72e1206c4b8686b906060c3c2928c71099a1ae4395908b2032219419496ce98e329d4b828c64849f093c584830f2c61093eb8486d9161213dc1278c73036231c4266901b1d0246ec34c886510c61f748dc965323465bd2638cb4b18e229d416b82fb27c6584a639c6d909ee31cc6668b65099a0b5c17d90a520f24234a7d912905720bb480d8f9902fe3f3ab18d7090db258c2b86d7090db22c24b18c4f718e613340d89277153558960cf95c6a6bb067c9ae53c585ae4f129e3ca99278e28aaa2fd45f10a1468e17e870ea1a7067c7fe4b09ae12434c30e8b0926fa468c35c96312e1a0c3c16b86b90d325894b82936715215c3616b8a8305f20c3c0cf890512d558c6b988b52a347324c5b28a9b05ae0424b9691a296132c2418796310d72434cb8683052e655cde35c9735acf64c02b99d30110c6460ca525731ae0a28aab86cb5315060b5c17c819f2d030ccc3d390ef276d58c6b8690d29613434cb848cc716122d9416b8a9b02125a04b18572d8612530ab40ca9b03625cc40cf938d29de3c5ab18cc9316122a6c5b2810923472d9454d82f9033e5aecb40833296130c0c54d8f15161206c40cf935f2bd6149c605963123455c6e23891eeae0b4c040ac967b88e24dba869d7092e36093c869527982123d42869d2792e621a648698b63199a2c1c16b86b912d609d49f3886b0b3e16a43a48cbf06624e2417b8527181258c43f550d38d3218148698b652a9e2c2293cc313271a3c540aa82f70a2642a493c830f199949e6b82885123660c3c9b78c92a1a74bf44b5424fae36434cb84824f061e144c0d88a9b1973067c810424fae365c2434c972d049e3334583896b2c66219465c87dd0c3244e465f96ab05a25202127d709079a1a64302824f2cf61ae431392d6a1a75c2434c90d306120c3c1778ccd05ee49e2b96c3130a2642a2869d7090a4e42ac18990d305ee58c4775967b181202bc583567bae120f3417e824f0d724bdc541424f9926093c58450d3a1a659ec64850d38d32181493c862721a55c6eb84972d2e3549e6649927918155cb6b8485132e5a144c70c972b0c7a456ab98c30b061e2c22b8dccc7191a5c6c662572f8c6a0c3417e93b316695cb61e0972b8a4e439ab94c63f0bfd5c9e846908509123cdab0fc63f2c3d5c961d58500ae470e9c25f5721898212fc2408382ae3f408483e832d20cd5796af28e68ae3b130434785feae371ae497b57198e9259f2b8bc4cd24ed5c562d4827522c55c26b8496b12de62d8c2898a9905ae5c4e084907d26523d42b88d0211ea205b473b570d8c3a4df2b84d4c50d325ac4b8486052e1a1c24b87c5132d255c36385936b10a20554b85d1b326dd5c266468a9527260bf4387864710a2301c8d98060aa9f0b5caa75707a4e20182b82c6990e1d59ee6048a99160e0564b3d51f9823647e2b49c1b10db22d4c54182d70212067cb498fecae0716fc337570188a25bfe1e083f4adfb0ea41b356fb88f64a12b7cc77b2d754a0e9418060adef0abc27082b4adeb0b5c51556f3862a530ab78d28326dd5a5eaa183b32d2d0c5e18b82eeaddf19042cc56ed8c3e4d7c2ff565d84ea5972b74c2752dd15bae26a8699141216c493f92350cfe212437056e98c56196a2bfc03f007a16120e9c1d30afd49fe34c835324fe2822b73d293222e3502b72c59f271147b623d91eca55b53e4956568b88f25a2a24cc47909315b3e3ee9652a6ef15749bb5219899a3eccb67848a8db71f6434f87030ab644b41a992190db6122a0bcc09902f15a4642891b32cca11ec42b87d910b21f24b4892daadc7456497d56e182125aeab6fc69f0e0611e4b4756dd8d961ab417086fcadb70c2c58056d9873a1d42b6bd0051fef0bb47fb56d586a6577ab69c109121d5b46325842ead9f167c1a59110ad9b123424883972b895b260aa936ead831b1c2cc424f8d3e1814385885922a6215c3ec8851236621743a482750c561fdcaed865b26de5b241ce847b2d5a018487b85ef04a2093c06481fd088a1f5c3a896c1027a5b2e09a848cad93011c0218252ad8f0ee42f856af809e01442ce48cfad5e233a1f6c62507d95b1603e81f2ad87215c3875279a4f20182b60c2750c565af419b56bf82aa4e3299bc30b266d5af60c085030bde0942b5dc19f02b205dab5cc1552ce55ade0e081f2ad6b18942d486bb0b19))))) (q (q (q (ReplayFast.packedGroup 6 0x333c42b87dd0dc2167c42e874910a246cc55282fd2cfa01841378c1308ae19ca626cc0d161e1acc3498c95199e303464a86b30d262c3c50a8c4d09aa212c66b86bb10ae216c42e87dd0e8e1d248c6859f27a60c2c58786b30a7210d43398aa504de0bf419a4c958d662c3c50a8c0d189a18c418686bb161e4bdc34986b3166a218c8dc91a3150931363498cd10d724e1c43191b91899303658786b30d2630341278c9b192a531464b4c9589aa212c64a4c9b89aa326c5874c0d8d662c3c50a8c0d06162c3c349868515aa0c54a628739106a42a2606c68524761a4c6068c9500c2200442d8c4da3462a7256ac6312e2928563598c4d049e4394b418b110d662c3c50a868524762b5434991a310a246cc0308af8a5d3184cb9450e5a1ca0c4c58786b30d260c3c97482ef05ee1c3c42890ef0e523252974c6b925ee2c3a872c6b3161e1ae497b8af8989b2c3c3598c4d2d062c4497481a9035543768ab937e999f468c5524c4d961e1acc6268cce99b3069c982937e999f2be426a8c9b834e208a626c4d5189a4eec42d4c4d961e1a4c38782f7062d212e35d86050b52212a608c6052d6a52ec3854b0f8d661ac4b078cdd0d5a33646268c9b049e13543428319161e0c5466c91eb0e6e4914667864719aa175c60882750b5210ec87290dd20d60ebc509560f8d661ab43588c4d1936336412786b909aa4c2a64dc6b10d6631343568cd915465eec66e8c9b0d725c1240dd60f1035515e1de97968327515c0c957bb8d621acc5518c4d0d0a48ec6088319161e326c0ac936f10061e0cbdcc30b1e655ede314862b15b931466258c590b463142bdac8590fee576abd9c5a90b4233623cec6ab0f395ec62e686728f3b18ec36291e08b771e742dd530b834e0c3c98557af9a82521c97c52e98d3e135435c92e8af5b46ec8ab91a2af57189ca544267874a0e120f5c1eb04cd444e0d39112af5309d48db57a785ae5a02938c60d0cfe19dc938925aab133cfc9cc872b100219fc92d51e18c1e1734ac491990afa19ac8f086f8ad030c3cb4057a5a2be5ba2bd1c6b90c0a4d5abd0c2d706615e7e23083f2af3b02bc13a8eeb20ae41a2ac6c3b12b195e6e77581851f415e6616b869b0dc55e5e31992bcaf2b189c95e57938d8220aab0dc30d2c355e468dc92faaf1f1ae439354a780c2042423d94a6af1b14dc19a843504de19c2bc5c27506695e268d79787908a218abc2c42f078e5672bc1c8670fa21022a8dc1f72a35496606d95e124b202f2bc0c6a90e355dfe379977d89421a42bbdd0651e5a122482d5779a01a406c2448f16aeef05240885075864a41d2087c13701e2043abbac3c108a20fc208ac02100e60452bb9c4510c7a471abb1c6132ec55dc61dd85f0ad9f157cb67567582da59d2b19c30d2c65048e0328122a93f183ca4f576f8d825d0a97cc6a325f1164635f8590aedb1a7c93d57018c265c02896c6a32259588e3519622aed744c403f804b08551d4e0988752aaab00d4aaa57698b3e168c2cc8ce8aecf184c3365463a8c6476a8dec51d23795bbe36696eeaecb11841fb83f328460f0cacf94ccaec71184338575d80f65d72bb0c47b08f231b2babd75725f55d7e1a9975e8b7f16fc2c057578b465d5abafc4372bbd5d76039846ea92b18942d49494aeb718a421d8656aeb316c45525757a55e4632948c34b0b3e4a42a4ad49523195d560d3901aa9171474a4551b78c0e46daba2c6d32e895d4e13e95f6aea31844390433d867a0d8285ec61521795d3e31e842cae07189c32b549f8c725c0aa3bc66f07e2167ca4f53598c7a4d62a34c8f728ee51a2b63c60d2d8d52c62fd83f88d2f1a5ca584b87887610fc5c3529da53a2cd2b8dd71b2e855d3628d854ea5c73a04971574b8c9609aaba4c63f04fa099a087d31d021d5d1e3088876ae8b0dfc26357438c662cd2b9fc6352e7d5d060b58e52ae7f18cc56d45c588c219ca1bdc5c50da618e41bd8598a6ab0da420152198a364d5234cc6992431074e35981d2ae7b040c15656ed8c965bb2a49c64529255cee1a595deae7318f4af25735a8be1c2ab3dc1592cf61c9a852c15921495a2e34c968aae671814385546f856a03dca3746838ab61a0c97d573182123d3214cc29910ad4b7e1dc865725be100ab89c6110d5e2552950c69925415c3e35c882aae1b18d4b84c81b2deb11c48b856cf8ac2175c70f521988f24862acbc08d2b2d5a4e093802cad235a34b5555458e6e1ce43238522a78f1c342f2964086b7185411b434986b60d229c7c2c903ba1f4a98ac6330e4d1f4e2d187d2a5b34e2496c94b6a627185411c45918c5a164293ed18323724c4cb204cb38b6232ca24bc6bd099a11e48f287dd092e4b7c7d950a5a2b24dba836c20d2a893226358861f271d319684690970dbe41c25d8c0dd25612d8e36786908aff067c80541d38afe074a576c03d00760ad238fc6b10d21093e57683050e3e1ae417981552e6a093c38f86b915da0c14179815517622d8c17783091e2a187c34c8af716a618d416b8b3510ce21943ee86e30b3e31948528c8898cb594c632926123b60ee4645938917f12ec6b9a8bb096c71444a044b2ba53a4c02576caed0e3e1ae4595970515312cae576847b25fe1c7a576c24f0a1e324457696930602424a576c2fd15051c7e38f830516562bb46498699199a49ec42891b32cca) (ReplayFast.packedGroup 6 0x59cc180815526de59dc3ff880304de454c3c1823504aa066415391f8a2d3090435686b10d26285432789f713f6317c1ec8cad07aa2f5c34395eaa18b219c9c245bb88f60d4c24843d5877611ec30583530e0a156cbd78d4123da1ffc3fe92350f9217c43ec912d07aa0f44316849104060e7406781370b75204ea55806087b30c0412086b10d5a204c58f827d0d0e587c31f861518be32b423d85ef0bce285434982350472071404c8cc317ae0f64afb859f0a06521c2b74cc386a6521497c48138d5a1ac4b39815518be32b423d85ef0a122004434938484831ac412086ad195a2854409885faf22218a409c24110261ab48d88ca1270a313457e450b8c060d4c8b4976c8483204c3928a150d5a4314120860910be3164661932325ee462463f86bf108a3064285886323564e1458d485f90be204c3568241142a182434994cf18564bec8c4885117ce43bc8d88c5323564e14573485f8482204c313884510c652a2120d0c510261c1450a855b0d5a1ac462f8ceb1992180c313885f17ae45c460f83bd0876018495e87ff100232143e887f70be221a4201975b048246c41b4859f163e524c672485f8c060d4c1dd8d41087e217a8b8c6ad218a1ac46758a150d6645c42eb8ce50b42144c87451718c86204c35686b119d628543018c5f08f61a1c342944119d6189c58f9253061a46bc433886322a61fdc8c1965d0a06167c2f7942ea18b204c35686b10d0e49f48cd8c5f19d6189c8628c850d8245c48bf886717ae1fdc94090e519c94a0650a86030d5a1ac4343872d28822c7a862ca150d5a1ac48cd8ceb18be49f4359851b264e43145eb92190bae43aa862c47b142a1acc35686930d121a141a99281099252dc25e85d712064312993c59f0b424e24672519b90261ab493e8a1523364bec42c8851246a43bc993932d295218b43138bd119be5b94896532da64e49f440986ad24324cb4316862719bd4cb64098a15295a4bea993c81323364c8c50a92fb10a243bc35697ab18fd4c8e36092f6a337204c18786ad0d26204c93e8c590c4e28543049323173a0eec8cd92bd18a613a461553238d5a1a4c409927d142a1824343944114da2b9cb97919b28b613a462952a98d7e4bda274c6430d661ab434486850a3652dc1bf84e9258d49f64098a150d5a1ac4349927d18be2f9c3049188a4fb49f460f93bf10c6460c030527d861e1824b838845183248ee43191178c4e46ba587d2fb10a246cc8924813a22e2854409860924fa2c3c35686872476191c8ca523b97ce515442891b317fe4dc452d5125ad9259ca88bca15102618243568693222e3164b838ca6a22f204c8929117015e0ff4356923b2ce60c049518a6d05fa3b1291dcb0f1026449488b8a150c121a4cb838275015e18a450a86ad0d264bec8b188590b3e16848a987d1266e17bc20483692dde3282892d37b161d445e50a86090d5a1a4c573970715f9126e361849a90271ab43588c5f161e1a14656937b1026494c1de8c1f247649ac6648c8509ee069c265901b264e4192409c6b10d5a317c587868526f62c7c1858813183e59cc0aa936f224a2ad2409d23b24d6332464281a71026445c996527d961e285435686b10d0a49f462f8ceb17ae180c1a992a9183e32b46a091612d494aa695483bb19594aa6675923b24d63324642843f255149f6356927d173a4c8c61c5365af4a49ea9aad60b01d211ba991ca1525b35ae49915169a2d25a9293ed2d924fa285435986ad0d624d542968bb70a1e0d4c21f90c12dfa43629aad27d0d5a323c587868524764b6493e8a150c121ab45ff8bb70c5210e41dc83532bbe1f1c3e287bb0f9a44b42cf85a119424d54b7752d9a4fa1ab4653527d942a5b8c9b886ad1a82291a587c6ad0d6231846788caf24fa2f645878c94a4fb1ab450a8c610d6233c46578ced0d661a1c97d8851236601846108ab721ca0bf467385d70b420c0484b50e58782190c8ad4b0f82b22ada571d12d24661c3250ac6ad142a1acc57196b119b52b8e35986ad142a2c3c3499683161a4e1443191b923462a8250aca150d662b8cb588c4e97c75c6442e4ae3942a1accb418ae3061a2854359968315c618d435c8be3161e1a4cb9a4be38d662854587860d172e1814625968315c61a1cb5896712ce6313c18495eb02aa1ae45f195c7033e299a588c8570fba216441086bb0d261a142c6968d0dc5285658886b9161e4bdc50a4af98d261a2496c4a15a1ca21448778a1516221ae4359938715f1439658886b9161e1acc8724a1596221ae458786b3142a439634991a325ee2a12626c3131e2a0a8c6264a1596221ae450a869310ae1f741899634999f0e9c10b85e096235ac458845cf8d261a142e784970bca215c3854c9b8c0a5152588c6b32ce22c445524c95acca4564bb64b118d660c24587869323460bf40cf885b10ba1de43a48335062609bc0cf82fd162209d466b9673060218540aa817904713136342969e981b19942ff4ad58ffe1f449b24a15942a2c3c359869315aa1ae4606938710c62a14b5c927c981b285456a86b9161e1a4cb974ad5981a1acc50a8cd1161e1a4c667885910ba20843a48c4d154a2c3c17e86b30d262b5466b86310d761a1c185967d2c2609bc36f858d06021854122823928863b12626c6b3181a32743498c0d0d66334435d8b0f189a093c50a8ad519ae)) (q (ReplayFast.packedGroup 6 0x1a2434292fb10b2215c428923510421f748d9912d2c5a3ecc24b8bbb175e2f3c23d80610d76476c9bb8b8f2eae1b8457c81bf049e132428d84bd06d2162c2c785e90c62077c284879102b61d524d5c2ad01e60a8c50a86b117b644b440891b3196259940ac8ab88db7144c87345cf88f6173c12045b58c125c1a156c2a3142a1a1caf583010db60ab460192fb10a246cca5242ad86020bcc50a86db0c121a4c3588241054603cc18085b508c2184c97d82ef10b2214442e8309246a46cc3a4962d0ada01840e2834b13562a3c4f380f7055a0b44b0949e79d4a58740af91812cd51b6eb3981550d620a8c34395eb184614e4401878306022ae417783091e660c4c59145b5849e166436d8cb108f616d236dc599049e1824a2a885910ae48d43ec87dd2c5a463437381c50cfe0b44b9e848c8b9f093c2cc85b5a50a2ae229cc061196114c61768a0e880b305c0308ca4867f4a8489640f385461a4c50a8241080a0cfc29880f3092e4c5c1dd92fb10a246cc60e40f38b6e168c2da8289179e27ac4f38c5706a611ec304976d192a216442b8b4b246a1f243ec86db2bd24b6c2dd848b01e6033c09b9256867f285412085a30546329429c8531092e10142cf82a30482285419f9389265a31b219fc539080a14c424b82a3067e300a29cc2a3187914c650a84050c1209042d1859f054614c42e78b0f187a329431c853928a93076283815914e12c3e50a82410546167c20285310b9e2c3c2d18c570c72184ca66866b189210d4a178536961f285458784048a73216c3a38613299a19ac1278599086a14e22e7ca15048216c41518c5d1956173c60e8061142a5b8c20245cf848228542d882a30b46338c321859f2712320c62e84050b9e32aa298ca15080a09042d882a32002167c2988a15080a182412082a30d265dcc970824f259606a454752e1989206a453852cb849e06a4b838a5e8a63285420282410b620a8c298900198ba2c3c65547cd80c2307235ed05b0ad240b2298c5310b3e18e4a664531880a285412085a30546329462b847b2dc614c48f78c168a63285412085a3054616c4671859f2ee5101612082a30d62318c2028599049e28542d88cef0b4633a431c859f19621af4611806123da46cc24b88070c2619ac21a85308d7b4e24bb98c8725962f6a202c2a30d62090450a85b119de168c67486390b3e318ca668bdb0d0a101435e93bb18451af69c48c87099a1af4970440585461ac41208a150b6233bc2308bdb08ae308c631860b086a167c85e96d50d620a8c591863707721a141208a1520020da43e287cd015e10129ddca150482168c2d8859f05461ac419f8cef19d218e430a866aa003168c2d88cef19d218e4bb4433f8482285430492fb10b21f24baf824f2daa10d41a986b1079a1acc344851721820cfc1b2836700ee01ec80081ad0ab1125e15186b1092e2f6c3209392892f59cc15184971776055424b8a152dc60a8c9b78ba0892f285430482410d2619049dd8497062a4bec2e7970710a246cc9b781591472563c51e538f8a3a1cd224bc315277619041208a150d0a16cc97d885710b6125c3a3938ea85f214c97d53bb942a0c5497d885123662e4c9dd815914754eee282850708fa0ef45c8958f17014e3e5d1851d049e4d5e2cc9292a66f050c260532d899a0d4cbb692d326194c9e31386b910b2215c42887f70fba43bc32c86e3064225aa950d2332ed94a062d89466a4830bf453251f98c7a10a28b8c2fd14c544963fb83270cb12be62db82012c591f4e03084712629166626a824e850f48d4896400f850e003a151c599054645c44319183224916662cc968315f116668fc8241142a1ac4342917110ce219441087dd2482328c8ed87d305a20774164859924fb0c4c57f5241a2e247e43588599189a2bfa2ccc3010c2a219c91a91f904820a8c50a86b10d0a49f45dc92a1225a4984651859f076e18e492085970b3149f6358967302aa59c418482410d721a1caf58a8d2c4a300257cc6b1142a09048fc8aff2c6632a2574c51b15f125be0ee884685471ac48fc8241142a45c4433886510c621a441087dd23061e041518ae92c66316c4b78c550c721ac434396730c2a05542ff83b70a0e30ea4b7c6b1048228541518ae92c66316c187897112de1a1c34287d323b6077416882cd023659cc30a962b02aa03ec9ac8199015e2fa2151c241142a1ac43428f15189a0c4c151938f18a92b96313863515c9494e17e8a3aa3f3090435c8a150d2618241879356a337502c5795171a9ae09028b4c51320411d0e180874290bf4fdc11c42a78a2e153a120ca15054e217c12050f586fe5d149798d8d024e4672120c2a721ea46c412086ad061e4e14a5485e9176e2b9c6268c52976f43dc400939884830a9c87a86ad0d2609045ff8a0723462a2a120c6ad151609043568c39054e2854349868723462164428923521de57ac5db912d0b3e0c3c8dd872918d24e2465050f5ad621ab465786ad2d62285415386090d2643d438682fd156d43d642891b32d621ab4343824118c20184610863d0c2a59cc2ff8155076e590262fd3bf17fd2f5e17e8a9693f74a6403043d985ee4dd2153c6b10d5a09041538cf10d0a43d2153c6ad0d625a0c58f830d0d5a1ac4b418b1f22d2307c05782410d26285432789f713f6317c1ec8cad07aa2f5c30986350d0a) (q (ReplayFast.packedGroup 6 0xa12274c5610abe177226dc6050e191366305869d0e19125e7c181851d89121e8d990ef0a0e14142f4867f166910f63179154869b10f465b834d26ce33221bbd4ef05e50d361bb8b6105f60d3454b81b121a50d36243830f069a332a243ca97033e06c49ad8159191d113613a8be28887183495d443d887a0c146648609152e0ddc5b08c8f257621448d981b1033e110c55e8cca88870d3418a900a869b0c2c1a6443d86ee2d8454b8c4502120bcca778a9706ee2d8417c819f080b06c478443ff860259cc9b49517253d0dde6448376877f1fdca34437799922a5c5eb819f0e850d46046802c869b4dec582433f801e5bda156c59d199e166a151cec11efa06147f84241808e546a0f1c63b238d07260d897548387069c81040f3adae3eb2007d6b106020a8c0078c3d0546003c0e18ba10c42285407986b118c629c417e8d1f10b248d4b1681c50fee1acc356868703923174aed909721262bac2eb864507de08ea0e4c00f05461ac46318a1514e20bf468f88512366070c5d08687039257ac5f541c9877a30720e1ca1505461ac40078c6325b230f20dfc629250105760578ad500c1048630a910a801f03cc1518241142a156c35882890d260ab40078cef140627fc30190ff1962057426c84db024218a41de85390ffe48d43fb85f10ade196432b81c903fe06fa090c6b1001e0a8c120815d099a321c26d84d9099204842968a15055a33bc30189ff140603cc34986890d0a308c28d94b7097a33a41b486bb0c4a162c40e864d104220144198849141215bc32c865723b608040cec0d52cb10576090852d0546003c3588cb108f643fc4ff8a03055a33bc0798241142a0a243498ab902b249fc5ed815d1846070c0ce88491f661a5c64386bb243233a20cec6030ab648d42b6856f06a206720e1c47b0bd218942848ce90ffa48643ee8fb3190d06763fb815908f6196432b81ff01aa11143eb87d50f121d443ac81c9033a04142f8848d077e1f8cb0c877b02e90576658847b21fe180c4ff8a030ab60a2431483bd00c205743ff87fd0dce48d43fb85f10fb215b42b786590cae07242438351040206fe21e93d882bb210c8c1853882b717cc21441218546003c35885cf1961003e50a92fb055a03cc151824110ae214442d87dd23661d1c7d9800f0242078c9ab8cc6824309040ad867f001e125c50a860901e61a4c42c92350ada0d44b16803510ae1f747d9885123661f6415682a30d661ab434281210bd2188c314862b090e057412785990dce06fc57c833f06ee0d340e14377a1ee32921a6c37f2712167410885e1089a0ecc86a90cd08860dda19fc62905465edc6268c1682bb18ac314815d038617a428481550c560a8c1a69219271a2c620e1c2a318fa313457a415d8546070a090c24110b21fdc0798a150c12057432c865701aa48d4b1681ff02b619fc00786930ada0d4401a88570fba3ecc428877d23661f6438182a30ab60a2424387552b7a1d043a7876b0eae1e340e48829077a0ffc19f86dd064212341968195032e03c4090433f848203cc15682a30d661ab434986e709120ff419f8404839307fc0dec1bd03910cfe32c81ff067e5974580433f847a58e4b4e81f103ca5064793415d8482056c33f800f01e6215c3ee8fb310b61d1c3ec88590fee48d415682a3142a1a4c243815d13d6264c4a581bf09d216620aec6090cb2195c06a962d03fe15b41a88035067e1d443eb844509aa0574373448789b65b2c37341c398da0a8c65284e9180506fe15186b30d5a1a1402489eb1326252c1bf93890c864acc963415d8c12196432b80d52c5a07fc2b68351006a0cfc3a887d7088a0cb429a415b801e125c50a860901e61a4c42c92350ada0d44b1680350482215c3ee8fb30fee214419f870305460a2437086e3231a166426d848715f21a0c0df815d02b6458c32b80d50b1e11140e187d713261d420e1c44503861f5c90c89eb0ea1163e37084db2366163c3aac0611359163e32b80d5006a481a0e1c445129648020aec24110ae1f7434980f30dc216640078fb310a246cc15682a31906338c574815c82b70ab442c9235142a182407986930ada003c12088570fba1b8c3708703090e1a0c0ad82d10912166426484972c5a07147d988512366078c31582ad0546070c63e8af52d3a07c4ac18f28838718ac311834d05461a2434284e90782146c22789ed13d22c64214842f0982070c1be80b52d250d3615197b7189a10120f1c2a31906338c274815d8f9a32aa0adca1501e658b40df824115f20a240f187910f0e4f2a007ca150c1203cc3498859246a15b41a6962d006a090442b87dd10a246cc38182ad05460a2435d86e1090e1a0c0df858f0bd218944fa8cab0a1205740ad800e8b1f1a4c50a824110ae1f740798859246a182435d856d0dc2136c264858f049e0d447d9885123661fdc41082ad05461a24342858b06d21d5432b8c83097a32ac28d87cc8eab090435d80f310b220842c583690b1a215c3ee86930dc2132450a923523b62be4b1688510efa0a8c14486890d0a555406480d501a6458c64184c31622046c1848196892f285430480f30d26216491a856d06a258b442b87dd0fee208419f82ad054609041448bd5092e2f3c35d862522f21b8432c865703ee136c06a95548b1f1aecbab42ad93561c0c15680f30546090450a82890d26) (ReplayFast.packedGroup 6 0x3d40a09173243a020460e82fd1a0a379468f93a3079e572a675c83f19a2139c0598ceb1b55372641f8cd109ce02cc0e28ceb038a36ae2b0855f188a0a0c60e911d033e53d47aa4ceb89ce1a1cb264cdd8b460d3441f8cd109ce33740d381431b3d33768a3879699a3334405949e993d2168c4fe4cd18b3e332e2fa85f90cd920fe2cf80b30bf217d441f866c98ef069c9eb483f907e1fd463b80b30b3e17d42fc866b19a2332c6f64cd1844236cc2b494e91bed332e2af856119830bf460e4c778166167c2fa85f90cd608642af85610aca334463b8e010b12370c15b82bd03e609646fa8d67032234ca63bc55f13b6276407482190d16158434383a323fa47d4a6c92509433157c17e8aa4907f09bc16887f5016617d4170883f005e286241fc68b0abe244c4ed921b05f60c2441f8d1e943302cc2cf85f90bea19ac8a880e91e791fd62cf80b30d1617e42af85f50ac21a1c66e8a05140233a42d18cf10cd619b479c86f922a203a491444e78d1615842b282cb104e4fca220d4df1b0510c62fa823704fa0a048c742798d861632059cccb0abe158467582790a5a02cc2eb8eb525561bd436c82e124920e2c1d883a7075a36ac50c8db31c26382c7008df7009204646a781370912139c5a487f10fea071c3b79193088210c250cc0b319d6157c2b092ab075a175c17086f51d6a157c6278e131bee122482c40b399d6286413c8ccb0d161a1c05986f721aa387a059c2e30d1617e42fe855f0ac21a1c4ec89db19a2387c90b84f309d63ffc9288c771c0216241b88dc31826463c22c80b3085928668008cca937b34ec2448dc884f333ac2af85611432175c95586f521a60ec480c8ceb0ac2157c50c85d724924aac1d68dab074e0e2c17086d921a61bd42cf8ccb197626f46608b650c0618947098db31c02071c9af8ccd282621643fb865904f23eb48948d9e9f5b04ec19295c51bea125415c8d669433332c2af8561143232ec9c18cc0943333ac6658e1f1f5a485c66585610abe43546688fad05c22db44ed89d9249236cc264935f19ba504c35088570fb2286479e84ef18ee4b9c23c96df051a123250cc55f14324f4c6cf50d59f5a49246d98569241a37da80cd129285533ae345855f0ac21a1c80c85d71d6a33ac86986fb07664354885c1b528c943fe6d98de30526353a86ac5610abe175c34586870df63b942a18e1ca1a7157c2b0807700ea176a866c55f0ac6567a675c5610abe40642eb868b0d0e33aa80ccccb0d161a1c37c9001ad9e3eb62b08fac9f674ad46ce4fad9f5a16c42d08ce69f5b157c2b0964719b53df632a8dd49e67037cae94dc78d0e0acc2af85611c3e36cc6f18d4f05263112676cdc72a45338e6f68de30652367a665cccb1e662de42af8cd70ac2338c1708cec9e670a246658ab3033e367c50c91329e5315240d84ccb8abe1a2c2b086871996175c75a8f290df5332e2af8cd70ac2338c345868719953ca61d985db28ca01d40d64f27833e362a784c5fd0abe17d42b183a907ee0d92766c005286133b620485a32d9d33ae37d83b32421337e0c481831a6235fc667c0fb2a71332e37c84090b46387a664c3b30bb532de2b0856307fa02bc1b883891a490de62fc85fd00f6115409483790859287e2b085f90bfa157c50f85dd00ee0ec41d392b1085a297c0578d32994f55d4647c3af08e52dd65ba834c8dbb1b5c18a86dc98ff5b4c45e4c59a6923172626c3b109d131165be8b6d0b462dca60ecab7154a168c5564c1989d64eaa60bcb7f157204246314be3955a2adc2d48ab297af18fc8e94bd1ae161dc25bac24f18912d861d7921d0a012d2e1d791fa963718148c44591a36245dc2c84b11849e0d32587d15926fd2c1681090e10a5e4362574d06715d242a257cc02b03de0e0a574c32520412b562f995fe955f34546a7816d1b3d0a6614c870c952f11f497f4a158ba6175403f4a099dd23e740c2902090971a5442549f5a1b6433c2008eea93d7460c8dc925b0cf649ea4f3c63d00a2012c1e091ca935b0ee4a3d49ab8c665e3a4c9c6a9251d252e1de92bc86371a5430286270d72252c4c9831b063a525a4c9c94b0d2a181431386b912d64f9c89288669297181434a93272ac921262e196c090871aa4a5a4829809a0144263481d85ae584a402c621229d1f5612e88548f9b0c44ae34791892a3e823c4c0a90c2a023a3b5c0512b711ab60d390188813329c55786ad19da1024431918323721a5c675876b0eaf0554b0846ad8d5a1d5a3b5d36f18b11d5e5578253035214b49b5937502aa06c49ad46ad86161ab23aad4fb22511cf60f8938d275a473416486e1828a4e7a356d37b1635094e129830f0d5a329c62c873d19d61b845ba88630ee62abc3a1c2f92dc11cf6129830f18b2329cbc386ac8dc3003c62c834d194e0c0c3918bd11a822004129886908130c3c356425399da0d3418a8408849b094c2f5824c8d67187c8ea469785fa1aca204c7250da21a5c3ff87d10dc231fc39e8c1926f61cdc8f58b1b0c46337c6538371015e0ef420446e18da21b7628e87388d674cd438746b183023b32356d1af0e561ca48d486350d82337c60c8b1b235631fa34bcced26d6055439c851d0e7a31fc6538c1908fa59ba341c3c12da10a1e14388668b9f0e8c1c2459d8d822cd221ec6c30879166e0f793dc8b1f11ec975453981b6)))) (q (q (ReplayFast.packedGroup 6 0x182434e870d10b248d42b6859f0b42168c335921704a5455660a8d9aa29f157c2b1808d07d64c94acd4351809a03ec1a84c159bee367ca39807700f6556470c4c0f8abe158460a8c0f0b42169c981512581ee51cc03d8112a1ab1a2c3479059809a0144261501980964d32800c3e50a313ece2af856129c521ee2fa868711ea1c720dbc87b036d35460258d508b9f15842b185ce86a315942b1803906a13eb61068259231d3e661fe83728107020c04e4f5584b64ac2793c0df226537d606c91329bcf1a1c11082b12a51375e88387289b9303140688d229b1f168c2d084089a33363c0bf81811a31371e32c915f09b536fe03c81ac9b570364ae94d8f9aa6062c68e4d51807615942b1809101ee00b266bc6050c12335a682c16d19f933b617d8a3699d7157c2b1868725920d92665cccb1bf132de65b8d9299cf339c1cf839d1c05339e9ed8e1099bf157c2b193e0999738242c48dbe996f36142c48d9c929b253470f49bd8c121a74ae592fa932b1254ae2494d9b86162470048f585424ca2473ce1f1bee15a46d94441888236723d8c6a30f6122164de8dce8b4b353ca7f8d8081674d7c05943e1a832139a1bcc8f502da058c69a427f843613a2059c0b30b4a387a059c0b307c209fc1bc855f0ac208742ee894d076622142188c62910b281476b93df05e502ce1f08a0504fe0de405985f90bea239c66e80e11109239e1f0837905c22dfc924827f0b4a02cc2fc85f511ce4f244ca8dea91cf0f841bc82e505c6281413f80b30bf217d476b82f32ade0894010866f11ce038cabd48e780ee117c05443e186f202cc2d2827f07c254ec2af8561196e08742ee93df00d2239a65bc5f90bea32dc10c866c996f4f7c6f582fd1182239e76b82f287c30de405988e707c2253465b85f90bea3e6265bd47311cd2b8e184921a929b157c2b0821d15c50f86473827f06f202cc2af856305c60b941f08cb7044a567c4a64cb78bf217d43384995844a19b2473c8e7129a09fc05982251995253613f85a5016617e42fa86871bd60bec17e8a37056a088c33648e784fe0de405985f90bea339c78a82ef05e6337c15c85d30dea239c676867091cf1bd405985d305ca087401c868b0bf217f4347856101c219a4afa8f3d226210b44f688e70986253465b899499cf0de413f80b30bf217d467585d30dea339c676c37904fe00e40718f3d086225e2675c3790602539a673c2250ce1337e10e85f90bea1a1ca738c4d056a088c3384ae3875a17723d8c60915c510c6a508d4e84ff0de4059827f086249241418cc0886317d4a7d8283264109fe1bc80b30bea09fc01e806d047608dc180802f239d09fe13f837905a216942af85f50ac210c4170830104760714152950d15722a945568ab728c658b2218c37904fe10c415c85a5016654bc176883f29ce0b9450a819f118110c61bc85a501661a2c2fa921b2ce2539411b843104320b3c0a2807f239e174c66f8df284ff0de4059868b0f620c4c9c68f15243655b413f913306f2169405985fd0abe17d42b08d9d19f634dc10e8cdd0bba0eb41d983b11b1e0fd4a488d95079e2e8266ec2e528a109fe2fc85f504fe2f5c06e86708f63337417b87b099bb0de42fa8d9f19a208e23d8c3790bea1ec46688cc119b7539414f823899a3053cb244cc18bea08da3d8c3790b4a157c2fa85651b3a362c10e830129ce1ec4622c1db046d1ec61bc82e50b4a367410e80b30bf217f42fa82830cd200bc50a91310096239c2168d1d015e25321bcc7b106f23b9250fcd511a3606146b44a19842207ca41fcd6502fe35fa1bcc37909ce20fc34382af223a0a3c51b8b7f05fa37b241fc4e70f620de42d280b30d160bdc112843105920c04176911d107e23f451b48f591ea34da41fc5fd0abe17d42b18f55268619a40cf8ab9107e292cacf83f4907f157c55286090d422b8c53847b18f62139c3fac1432c911ec690780b30d1617e42fa867101ce1ec4a7a82cc8f6317d42fc866d0ce20ec4345855f0ac21a1c3d8821102a21bec2ee47b18bf2157c2fa85610ce219b41d880e7042251442ee437981660de4a9494af19950de641f81c5007a483c2d280b30abe1a1c66082b1188a139c109814101ea1fd48b9827d05060bccae9809106f21ec450f8a191e4e2a9250fd62d0f76215c6688d9d1b160bf450f4cd19a3e0ca417e8a1f1bc11ec65918ab91846067c3d84c45998220fc2d280b319a2085c6228cec99a337846e983271bd53306110883f0b4a02cc0ea8c451f66075411085f90bea13a41d88670988b332cb2b84e8907f20fc059868b0d0e1be401e920f0d1617e42fa86870ba61754a3c867100fe3f64273483f93d220fc60ec54d28c127a634586870df520fe059868b0d0e1be43348ee48b4b1a2c343859f107e1be42d247f5807a084c8ff45a58b3e02cc66585a50fea28644f4855f0b4a02cc41f8cdb09ce307436f8dd704420c046d54c1d8abe15846ee8de705ae0c0462249e98abe1694059859f107e139c0a389e9183a0a0c8fe4c1d8bf217d41d7866a93d30a0405945a58166334414085610b4a339c059859f107e27a466887f5241e139c60e85f90bea19ac6e394c701d20504add4c1d8ac2157c1108cc11bd9169641f8cd109ce15844f487f50d3a182490780b30c9e157c34385a519ba14b46e48ceb2a52088411182130562) (ReplayFast.packedGroup 6 0x636f825302760b446fb8cdf007e157c2b1947306ca01a403d83eb2a261bf43a6805f0eb21e842228df91a161edc6d68d7702da027cae080011a5212546678d5c8f6f058cac846fd806600d401891d519e91b7e6de82bd1ab5194e060914f2a26022cacd40819bee157c48182531bee386466f8e0901a6541c09d8ce70abe158c6ff80490b72344c01887b70e9a017c3ac87a128e60d9403b83cd013e570422280812b5234c22dccdf72a3e38621f0cdf71c32157c2b183e10ca616e4a888d128b7337dc70c83e10ca61a2c34386fd04a6455466f8ce70abe158c1b28903079a0fac6848d0d1a16340c02486df0a5e034c1a6850d0f86506467a803318f237042dc47c39a120124686868b0d1e130c67b8495130e57121f0c68b0bea15842b283e1040e082410181fd1b8a36946db82211bce506489d43e19bc208141008dd31b620f846f3465384a645546fb8e1919be339c32987b704a6032c6fb855f0ac60d9448183cd1bfe012445347b784a637dc0b681631a9a44946bf465384a637dc32987b702da058c69e91251ae11ede6fb8e1919be194c12980cb22aa339c8c78b711bb1194e3db8253019600c434586870dfa45546fb8e1919be339c2af85631996194c6a3947306ca240c03d83cd1bf64ffca0b8d790eb6058c695465384a6032c0188df70abe1b7c63c816302e2240c1a68cdf0abe158ca39836500f60f342868dad0b7201246ad94191a8516e62af856100be48143d087c3089611143298c990b72328467296232e0d3266bd985a10d3e27ec64c4dad9a8a4ffc6bb4c799bee337c2fc85f518f1332e129868b0d0e1bf46fb8e1919be17e42fa816d18f319ac55347b784a645546fb8e1919be339c2af95071b5a54043db8ddd18f2240c6fd4c798412094c0b680cb1bee2dc6024855f0ac60d941e688a68f6f094c6fb8e1919be541c6d6950102da540c29680cb00621a2c34386fd22aa339c01f868f0ac214bc6ed86df0412403c8fe8df90092505c3a6805f0eb61d843db91ff09963c24a398d2900d201f46678b710986332c63c51ff8bf217f4a0284e31aba124c0268ccf085a148a8fed18f1bed403e129816d1bee386466f80cb2a6a403c04280310abe158ca0b875b219a027a6d6c253019600c48aa8df71c32337c2af856328e60d94481807b079a4ffca9a808502c6027c3ad8dad282e37ec2978df89b5b36b410495329aa311948694d2b813e57040428d2b1aa235e28fdc5f90ac2159410781f3226a0adc07492d0a3ab33f4a848d029b5b08241018ddb2a1236b28e7ca6114d20dc452651cd9af605846a451cb9af605946f451c7811609f405b4d0181a2032c68051ad827604b46af4dbd8092011c6de518d861e20f28aac13b027237728a7c0d32a612dc634585610aca07cc12f82ca96df3844a9e8dfe96cf15845b38b711b1e16c45b750cd879a0d9260acfad0d160b3a129c253182a367a7d9c21d227d30566fb8d3322aa50f25b8c56116e22d9a607cfb3069909fe2fc855f0bea15842eb827f0ce12fb633594fc84a737dc2fc855f0ac2158c1298c0f07fa452c60a947306ca567c90683a9219a2fb4a669217154d433670484011bfd37f64a68980982b15841fe914b1b2610046fe4c0f84a630546fb94e90abe158c6fb959f015617e42fe918f085a37fc2fc855f0bea1584607500f8abe240c6fc4c1584a602ac6fb85f90bfa157c2fa856106d2305486694e9085a3824607ca57181e2952784c55f0ac60d9470283cd07d657046854e0f81ce06b26c4c55f0ac236226fed4e91b2936263349210982b0da412980ab0bf217f421a842d182a37dc90683690abe158c6fe959f1b1137f66cb83690d161a3c6a984c3092a293a6c4c56114ae157c52a868b0d0e367465b85a314b60af437e4c158bfa0da42fc80ab086a10b41298df7182a386434585f90d1e157c2b1920d07d643341b0935f14ba46b429f84bd0e6a485c5288a4f01662a5c52d4c159bee094c2fe83690bf202ac21a842d182a362490695b30d161a3c25e856d1dba293a6c4c5fd0bea0fdca8a4c159bee0da42fe85f9015610d4216888b007e490c60a868b01561a3c343888b007e493c0a1855f0ac651ccacf920d149a01dc7849559097a293c70784cd0dee296a60ac3690d161a3c90680f50986293c76e8c150a7e46b4a394c159c1a12546b04c0f8b4219ac52c4bf58c9e176a1bcc0df1829094e6fb8bf504a60de4a8f8d98907b182434e883c86f335a402180ab0d1617e42fe855f0ac61a1c67d803106f2030c0b5920d1b32362c6cb8cdf231e23d48078d95085a364c1b2959f1b121bf420083cd1b3a04f436f8c0e84a72fd40558df70bf217f48a78dfd241a337c8c7842d238e4634a399419239614b429f8edd19d6094a8e5c0771a7d3df670f8f7d1c1546366fb8dfd231a56cc6a581671a21471e8c7920d0d161a3cad984bca31f157c481518d9bee37f4a39807700f655646be514fa29e37da8aac07b28e5453e06f965528e530560a881ac97eb30548aa8bf51bee453c70a4bf59bee2fd46fecf0928e52fd60558df70bf217f42b08cdf085e452c5fa8ceb9c0e10046fe4bf59bee48342b0914b0d1e1a2c25e856d1dba094c2968bed8abe37dc2b191ad06c5094e6fb8cdf241a2fb46758bf505fa094a2b6c143273d094e2fc855f0bea15845f78bf117ea)) (q (ReplayFast.packedGroup 6 0x13434682ce8007000c71f8093008e3dd43c986210c2a186c0208f9f00a60e8c1d08f930b2e24ba029c0930c36185431080431d2a1e4c19e8f8d00a63e4c06e85ce80a71e4c0238f750126185430d80411f3e18840018e3f0b2e0f3c49740038006024c0218e95008e3dd43c980d708263e4c310822f0c2a186c7b880411f3e165c13089c8808308441d385950bb5000e2128093000608c471f4003808e3dd40f381f10e76010c74a825f1f0e09647bb823d0f26000c029805500820c941908f6d1ef603640a7859100fe44c41d183a11f3e3e4c05085970f311646023804910f2164443943a187460e847c983cf1f1910960238f7500863a5412f8f8704b23ddc18e8f8084c315a47c683a10679024e0218e95012603647b680db1eee011c7ba8261056e0cb47bd426180863a5404980d91eda036c7bb83251f0d024e0218e95008e3dd43c98d6304c2024c21288548b2f194c32a8f76812702ec01280230126165cb62838284c3010c74a80471eea1e4c6b182612aba02e2329c64f008e3dd40218e950a73096410685388b9f104c23745b9a88e1d9caad444ba782003cabb43f9962229921f0c1a7260d026e0d6855680b742e420090b28017016c00586530362016a005c05b00160f8404d80c122650f86000834b0bfa17d41f895851c0a03246964355851e10c459e8b3b168a2a5c5a3409b89ce016c00580c101364d7c9fa85130d1617e42fe85f50ac2158c2a4853f2e3a10a4b2a8384813753c469180c91b99016e04f80c100b6026c6ca80c901aa34746c38f551829026e005805b013e57cc6cc405b8016027c6b4805b00ae346202dc05b013e002c01095211b31016e04f800b0d1e365406480d51a3a361c04580570446040402d809f1b063eb46c281bb00b20304144844b2795016e99484e680af00e42b285632031002e68a80cd07c20fe42dc831f0b9e002c6e58d59019a373c24a809f1b0e030469f80cd0186348c0608001069634ec4428a6102ce026c6b7835507fa4a2a005c4e707c23454061809f0182002c7d691291a39002e27385b904a60fe418f85cf07c2027c02b805b00b2030400086fd2252365c6c28cb71b260cec24a83750eda1f0400595528dfb139c1f0809f018244a46a9431f8d161a3c18f84c28b730f8468a80cd019e027c0608d951b9a44a427343f987c20304801809f1b3d0f8668a809f07c20fe42a685471b310fe60678e0a87c33454067868b0d1e0f8426184c10a360dcc70543e19a2a027c1f085b907f21d6437e8d530a9635823accd970a9638321fcc001069617f42fa83f90a96367a37ec52d019a030c04f805700b600042af85610ca634746c38d9304a63eb419d8495196e0dd45d38c750f7a0d4c3f784de8ca7152c70c45b99a2a033c04f8d951c0a14fc70343e19a2a030c06785610ac6173c1c48d290846381a18fc3a329a907d60a49558813f032c06281f52a2633cc04f8cf7063e05fc67c431fac06344204fc0cb03ea027ca8982531a2603146798fad19fe0f8468485890b72012c667831e8b7300042af8561007a270c2b48cfc863f032c0fa809f018a33cca898cf90306341c12d96151a2107d604f80d3018207d48a78225011637949ea831f1bdd112ea1b878483eb03140fa8d3287c3104c1b941f583ea57ccb018e1483eb022c04f81f522e90dce2b085632ba907d60458417013e03040fa8d7c84a70ec46c441f5830602dc12d8df082430cec1b9409f81a2372468080d31b9a523c6e840818eb21d84766809e80130e3c8c940019bee48346fb855f0ac6567c6fb8e190abe158ca888001010207f41f082530896094c00480010102080c1f081f5040e16e432982bd0241194ea8682211a0a34e22dcc5f519b6368a090c5610aca07cc15b8253024236a40c38d54824308849248121154d112e2258db51aae05fc6b68185030e34840e58dba88970af46da82bd1b4208846dc831f057236ea040c00107c2094c2fa808129ca0a7c6f585b904720c7c6f982b91aca20fc0c28d310397036c7aa408184a6368415b82bd1be6061c6b2400980020f841299509029636849ff82bd107e54246d082bd040635540bf8d6a80030f8412980010012052c9ff8d7902fe50646af4009800247f46fd83e10dbe094c6fb8e1919be380c0698e1119ce157c2b1952d1a8e00cca0b874d0eb61d841b283cd07d61f0c68640019bee386466f82530ca6094c00083e11bee386466f8ce723fa1b7c040813b0abe158c0e580330e9a017c3ac87610f3e0d946fb8e1919be47f4129852f1bf2540c296813b007e1a2c34783cd07d6342c0b6900f013e570400280091a5250c40258ccf0996130c7cc85228397094c000852f07c237dc70c8cdf19ce47f436f813b05a2157c2b195012a22052c1b28dad0dfa342c1e6874d0eb21eda000cdf70abe158c8668df71c32337c12986531c3237dc66f8ce707c202048fe80010dbe094c09d82d11206261c37e8d150e9a017c3ac87a10f6e072c6a195171ae9072e66f8b712a12052ca398dad27fe01dc03e844b080235ac68d864f0caa35bc7d682851ada08f40e54b7187fa351469a844b0802195468b928d1a75261ea8f8df6920738646fb8cdf19ce0f848fe86df04a604ec2af856300661d343ac87610f86544468a47c387c2094c6fb868b0d0e05b404f800502160a24a3986f729f1) (q (ReplayFast.packedGroup 6 0x100a2dfc0110d1a1bdcaeb821d25e9160e0d38b13222d112e35c86bf1941110e34a869f18710e8634a86a123210c1e01980311c5908fe0a6844a845f0c0494a41b58c521fdc3e8843925bd02d607395d2812f3cdc0b68e628127024c80583211fe1024e196907480e31884052823680df02d404b406d862646fa035c61f04710156008807f23ea086c37c403f802203a488f91f50df100f630785cd2c0d00ee1658827059900e6008804d246100be0b3955a802b1a7c94c964080272164388401181260154008803b002a167c009806b00de08bc1428011005e0c1c0da806d007a00fc0388039118a24b448a82752826181442c87f72dd210ec48f823f124a160c2c086850d5617cc9c782eb126613f492a423f802200e4117892d0026231413a801500d601bc1428442802b08bc0088015007224b200ac015002206d402a8017007724dc01cc22f0ed9005ebda9412802b004c11783a1002308bc009806b007200fc037801500220a143c94011860e00441178941002609d44634015860e004411789410026231c13a806b045e004c0378285060e08bc0358071079a11bc8314011802608bc00888d5087218a402a88e10c1a0ee40358071060e0f34237802f036a005401e806f047e00ec42c87d10fee100c32b83690b3e005cb7781f311a21624814423f807e42ea01dc60d2821005e009803d007e167c2b488ce802300bc0da822f00aa16fc4f886a1047e10dc4db803b061202bc008851d130649cc4d0401180d601c41178307079a11bc0178011002602ec01c8017007e16cc1c1805b079e38aa01dc5bf047e02bc008806b00260c1c05d822f00de1af4142822f002201ac0098307017601b401d80392d0e22b417681ad033e3c2a35ec039007e3b1c1e78e22847f08bc02a85bf13e206d435087030c6e01ac0388307079a11bc0178011002602ec03780af1a4e49ec42c96c7050a3aec18a823f1d9116fe0358071045e0c1c1e6846f087208bc009806b00de0a1413a9062860f4e54017c02f045e27cc02a8a01002623940da941310b21fdcaed859f00d601bc142803d007e16fc4ec85830d560c1a2dfc02f0026239402a8a01282621643fb95db04ea110e01e803f0d790e863b688c4836b08bc4808013118609d4035806f050a004405b81b511d602bc75f41b5805e243c0da851f074242620dac01300d608bc48088c304ea01bc142806d11e606d492e43a1805e1b44487422f805e0e84a62822e8743015441f405b80b63b52183c22f005f004c035806f005e0a142df830686db180c18686350e5a20bc394430786da00bc009806b007a01bc183828520590c1e221802f13e209d4183436d888600bc4f8830704ea110c01789f1060e004c035803b007a00fc0378713050a0c34796836d12120a54149833107421eb44ea87f70c061af43d047138e26110c4fc806d00de5a1c180890905d60b5c8274713805e004c035806f05090ad600782b4805f00bc30a871290fb18443e1c6a90e3900be22183050c2a1f0c01789f88f87185417b8307088600e401e86b9060208dc484830d270e09bc16b91f6860f110c00988e1060e110c00988e1111e235430887c30026230c01d88bd119621f479b48bd8026110c18288e0911f004c035806f0c9e0a1422188e10b7f00f48bd44438b7e193c3b6844290fb042443e476d802601ac01c803d00de18841428236888722f418685bf088623343b697a312d11db646d8443119a16fc302862712661ae44b592d710c60bdc447876c91b716fcbb6885121de445a466c6950d3e25a2221c5bf06da110c474923b111f2bec2df444386da233443191b92eda23bc221888e919b445c2df48bd8b7e004c46288cb110b5db43dbc7b710a121ce084968a8b7f221401d803d0b7e003c18082b48b7f18542df87c385ee1c4a2dfc7c3119a21cc2df860d117a1c32466c6a111dd21ce3e18013119516fe3e18093110a16fc009830d119516fe30a803d007e21cc30488ef0d42256c91e85810b7e25a42cf895f0d725382439c8ef0d42233497e8872919b1c2435c88cc909318e442448cd8c2a00bc4b448bd90a243bc9c248858f86259243cc69f13f521ce0098039007e4ef459a88c50c665c0446347c38f8621cc43c80938602024a43cc039007e21e4186888510b2214491a90ef277a1ca435c89df277e1b044a189892e024e2484189330b3e44b44e74885807200f4bb6937f05ee0bec50688e890f3004c46d88c305ae0bec43c88c721ba4efa43cc6b90d3e004c01c803f2e022314306976d10ae1f7437196530b3e23349c4898f11a121ce384883f8c2a00ba3e1c01311aa18d4a56869f234622b22dfc03d007e16fa3e0c69f18dd1ede87797aa8f43189c32c479f8c225e023ccc313287d1e4e82d83cf1cb50e8601e803f07411e1617b8f148ceb189c30286748edb024c474428d851a1242183c30701251d9e12b82cc8eb34e348d581f10daa211a3a5cf0f1c9a059c7d546fd8c0a1c42373c60d2549194e0c58f6c8b9f14ec39a45979d663dbc0c58fb08b233e9c7548f64884b1d2c03044138d3e1814b8343a18d564c6219ec621046d09861b8916680ab0c1402a4013a71a004c008815e845f27f44ba806d00de243c1758c7f05ae22f4036806b007606b4b3441e7a55e1b9a050c383098d024e0078aec80ab187c3894053809e) (ReplayFast.packedGroup 6 0xa6e0ba86170c0a189401a80330f761a8417d94131942216442b895910421fdc3d186ab053a0a6c1688681293a167cb2e858d1192077418993ec8f77185c476888d0c2e0bf465083ff12b1185e34f8ccb25a65cca009c60d0fbe185c3e387c90f961eec42c88391932004c31294130e220bdc4ac946911d9004e30686170f8e1eec64c87df00260bec17e88ab12b223b43e2c5cd11ed1ee61d4846e8e5f076439782fd11311cbe44c81d912a200c4019872f033e05f2397c77b10ba4e922b8c1d90ae222ba2c7c69f19961f6442b93a48ae30bf401989a32d761dd43ec89670d3e332a009c60d0026185a0ecc1d924ce259c0ec9267134600c401a82e5126225049b389cc85cb0c148b24245a9361f120ecc9f705ca07644f7817509d6263436184f309ea21d430a848f128a0e1c1b88571217a237c2bc89df050219b433985c50c7610d42a0893513fe0ee4186872f20ba09144c3457988d20a0c339457190ea13d4247894512da13ac4c684790992167c2ea8a150e8a2134a3c863b13fd123e30a8e65142a40d20ecc96d09d6263423c84c902ea00dc0008035006615c44338865246a1f6447d848f13a61a9c48388f703b21ba411f8f248ae305d42b888a5128915c60ba84eb131a1b0c4b684f309ea13241fe8371070e15c42c787db0f72459a2b8c96d006e000434986a30d4e274c48388f70dd255dc2bc42e593ee05d4172896d13ee44544ff87e313a61a8c41989ef0ae220643f08ccb134920ce31686bf006e23ec2d0860306da20443dd88df21de1f94419864b0e5245e432c830923b11f8e3f182e129011f8e48386a7006622cc17c89a519965be43f148fb8d4651722b8c035006e19e431e89d30d464be42b889350b3e5332452d115236227fa172c175114a25744c688fb0d960b9435586f685cb5b7448386c310ea00c401a89d30b4227bc37f896d05a20b941718b4712fa266449a894113492666a6681e30c7e27fc9c388de92fb274c3528035006625f24aec8fb02ea25143178035006625744f7948b0dfe1fa44ff82d10d26003c35f8907061e2cd44bec8650f460a7417c88b292bb23ec0ba85a113a61aac3f449278d96466247dc59f114b25140ba88a513fe1afc31789a512da59ec45948a5914a0c549a748a58a3a263424d89a48e8b18b41b887448af300d401b80331e3e15e47a040f981f25942391c93f138e522c4be849b133119f62bc8fdc8cf31734aaf4617806200dc96d458f806e00cc26484eb091e11e44c64175933a22942c782f718f22784018803305f223ec007967302aa0ffc4e086170e4625744d986a30352332c9e181748c2f163c17c88fb07fe27040188035124e25044ae458f806200cc667895d0b1e1a9c3ba88fb2d7205ea2c7cccf18f227844ae86a31382185c33e86790cee163c9be88fa999f00c4019815902f61dd43ec895d199711ecb564cc38d825c6a650c6091a3e48cc64c40138f92004a63cc99d12ba31e434f847b2d5a1f64b6147df8d3e11ecb5687df0f9200c401b860d25b5326601a803718ff1a742b94c7985fa229263ad0c7079e39c2008c01123f52d2e0088b4a96c300445b04a15802228523b5c0110ed531be00890f48f3b00443ce4c1580224782608c0112ed52dc6008935896d700448934b4780224872589c01124152c4600891f495db0044ab84a0d8022447a500c01127dd27f600893d093f70044926484f8022213a4fcc011249d0d1e008834693e7004480449f180223cf24efc0111ffd2766008922c93ab0044909482580222092426c0111099273e008919c939300448c049c3802245ca4dbc011226900b6008802c80ff004403f49a18c6a206a4c4c0950795261e21e91772edd260e324864103e525d6aa0871c92d300441d791de92cb48bc0c881891edd257e306936492b71b24bbf4009809200222c7c7070b1d02060658080848300d412049558c165b520dfc603037d16d635185b490371b0440d49438d3e5c1a396c6030e5916ee35185ba893718bc24d49418c16330a472c69518211eb609588e481e303c43d6493781ba56b2090c38d024101be1e4806e9267036c9ea475986261d62497c00f0d210abe00782ae8563003c15846b5801e1ad2001c045000524b6007940285531a1c3448685055124960a5814d0dfd247e3099476922b060cb5e490fabda057a484c6bb2929240e309976492031b04966472d8c4a1cb2479d473226d23be007946e91d7183c4aa46518e0e1942474c1592f71086e00883b30436484a472c0ef021523861a0959e8aef003c2bb400981a6002246dd0252156062477548d586063c52468c61d2271233e35392c4919b3f34770818b1f2d232e7ce818b1dd1231e0c08e92918b06240c88f6691871a1434484c2917b04ec09c86e4915b1ae4a4c9314911f3e3c2008f9291033504a43912c907f5dcc73484510c260f0431e85630ac20004ace834b085a5c0443f91c6905f0044bb98e690436114431e83c11e9610a4af280db074e44c4343868f0d1613a42788fd9098116e61e084510c2618f42b0888106fe5ca43c9842c837706ec2dc481f884e107c2ff47ad82d22daa159c00f05651e860a2954d27f91e4e82b84272bc111ce8f1883888db489c05e847325d211b23b6c0112b190d6619d838d06b11c4e1ca803701a604e43a646bd85c64fb22c5c58b103e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b622f5c47b0bd5079e34a82fb05ae079cab248179eb63e9c0c28e9c8e171c2c0c78183031a3a2a385c591030205fc74746538e16194c0bf8e948e173ebc3298eb0801b069c0cf8a2a800b205c2448005001a1c2a493c43518ea42c2491c1b1123e14fc3f1491f8d524d12483d0d91cee0f3c86048fb8402081481648ed887647a246fc6ab182923762758e2491b3181c3fb87c907a24a4432b46a78d4e4dca3efc00f0ac251d23ddc6c70fbd1e2e4e4915a8757053c073876c839b03dc522409d80962d2a02cc3ab0dda1bcc3dd8690800f1eb43b2875d0f16073c0e68059000e027246bc5fd0bf210b2469c021016d23260199400915f125407795b49157054427c48a5801e4c42329c1810ca5227e74d8fa5030a3d6244cd03120e60a4c79d489582363aac0bf81851d3d22364468e3301a638b2446c0cf01963c32444c3c10c8610b243acf5302c24092438c1a126e20564b4d8802907320e4819486fa4da144222cc17302e23c4a229c45908a601fa351c6a30d4e2db241cc6c9097e20e437b837f255507860f090da886f10fc21b8a5890db2a54520843914a521367308f3502da3fe241cc6c92e461bda419cfcf02fe406a2dec569073216f233dd2270bfd140e2f2867b0a0520be417883f2e71206635c979890231a9ca5347e5801e0b8437c47e3862a50323f0c69f278d1f6e10384ba8f97517c9d2433f867e003c03c82152aee0ac23e3c30f0e86056424387708eb303dc0af426d82b206848f4850683e3191418981f1271a1d64b1f809104d91eee1a083628f3b086410a82328ebf0364aa3472f819e5682391c3bb2f291c2eac983cf0ebd185e2af86ab0d2117ae96e81928b7331cc0c9458f83261cac8d78801273915c630d9606897b084c157419390d21cac4348193235d0f5636385c10d561be20c9c3d50a5a1c942b881930a4e0c4c853419387aa14b44348729222e1c949cc81930eb2514a1eac52d10d21ca488b87252732064ca2993b708121b1c31196af0c6618d42f586c10cee158458e8aef11ae234c56b86a906fe4e242cd85c116161a44572848307aa280430e8ac68327064c2c784bd10d2185a0c9c5b9097a21a439487af162e1cac8d7867f0d6e17a478a938d06260bdc0aa81a70a120ccc40182d10f06064a30bc72b235e1b0430b45b990d24e022c7c4bd10d24edc42d870a897b15c44349117276e1ca440c879f235e18d439184bd235e1cac36086b70cee46a478a89d10c6a188c2f1879f15ce2bc446c8b0d15b2163c2dc84510782247a391c86905ee46bc31a872b0d8246a42b8879f276e1ca4296872f0e461f1c0d4938d03625b5a391c8690e5619fc8d785e90a0646cc40382f70c6a46a42b8879f0f5e06a487e853706660cd409e839b086a03541378205293e19cc2cf879910d2445c9db881915ce236446e8b0d225a4c0a2b8c7cb0e461f6c38c82f70f7615c443487290f5e1cac8d7867f0d6e17a431185032366201c3ce8a690fbf1aa42e1877f24ca5abc90f86f7075e054c01f47cb90d215c43e547db8f761c8c2b8886910fa1f2e2968729222e1c94a2991a90e5646bc5f286c115ca46ac61447bb8f7615c443493b70e5230ac62991a9235e2f9c31a91ab15cd1f1e9db872927022c523cec1a92f191cbe3ce8aa88e171cac360870a8e4721a49d78869276e1c8c42d870b8e5246a439591af0cee178c31a870b0ae51c8e434911710b61c8c3dd91a90e5646bc33b85e30c6a1c2c3978617183646ac64047bb90d24eba397cb1d15b64284579472390d246bc434885b0bc61c8c9cb872a8e4721a43948c550ae314b42b885128c2f18d42e1919b21422284b9f457188f621a43958677235e17a428187fd0fb25ab431a86c10d6e46a4391872f222e4edc43e8617276e15c23ceca5b14fa46ac50d45738ae63392391c8690e5e4edc88b84090a5a1ca439294530d8e11ec8d4872b235e19dc36085e90a061ff43ec87228e5f14b418285128b1f17ac31a858e8e475ab430bc6350bd614b42898f150c2e2b5c43e8ad88c2f23442b0852d0b1e2bbc41a83c88b1f21f4b8988dd15920f545864573990a2c7c8d58c1e8ae31ca425ecf15162910ce10596b687931b5432196af232e0dfc9c481ef04220a744fd83c925e610cc1d880dd00fe2154a198f470c3256ba14ed389232e08440f7837f0daa190cb578c6f097a5d140938147139e2d2c219429b8e0e5dc201ac031006a00dc0198f211c5e0fac78e41d987764af2009c1d90ae2004c39741758d9213ac8cc401382ea0a6c14e8013138e22ac3dd82fd0e45004e14e86170c5e163c2cf8013299a18ec2b986bf262a219c91a87bb0f3a227a3ddc035006e182463f4617806a00dc30b85730d7e18b43ce89bd113d1e7617e91c28ae700d401b88bb13ae0bf4304869d0ae61c8e9198d1e8c2f00d401b8033222a222449f82fd0c121a742b996bb0ef220622c7c3fd006a00dc2c786170c121a742b98ca110220bf43f288bb106e522c44a46178e46275a2c7c0350d7e4c5443392352c5a227c17e916a8027004c49186090d3a326440c87e11996246214ec29d05fa185a14ec61700260a743dd85cd0f3a163c43847bb8b1e258a3cec6ab0f3a53343f486230b1e253c4b986c32385185e35588ab10da17343ce87e9117622349918894853b24ac437803d0b9a249c2bc81d713bd) (ReplayFast.packedGroup 6 0xf341ef90cf185243ac8348399040e0344024896d282e1d043a6875b0f7a1dbc1ab8e6f286a3d121abc33b06ae0dd2614c4a118521bcc9fe4d339a66323e24f864f1a8a14446a18d3d07c6103c6474d45893e350c4e64475883211d41f1867a98eb31d49e04d438d92127428986a90d2134fe9458d3daf36409269dd4192e2134e681c82931ea533f607d8a44893f127c0d88d3b1a7a33f469c95429a7b193c95b969718e534ee24f83af0362140469cc1532e3d34d68548f9d03223ba2699c4a71399160e18785829a631a548b147bb8c221eea040c16d01011cf6189873c9a5704aca1d48d791ae3472693c6f52b452576099895c86930f0c1a4468d8d1a08fa60cc143228d260e3648c1883af17440eb420b8416260a01fc3af007d043e019810e8b1718bc2c542998d420a62672cee9204206047e94ae999ca428a24fcd2b0dea2ba424f8cfc95d3386427892691a4e0c545744d27a1ce34ac27892692e561bcc3d084171411127e6958d270d9234ac37989932f0217dc2f9935109de193c348849d093e513a696d04320d1028629380a09a1f058c6874d2ba0fa06c4833832d20412c366ef8d991a922c346d74d298942443a693c6f518e5348e02480431db13486825829320550c8e049832320a9323e06e8c8e9a3b17f42fc842e9367033c4d949cda1b64824834415b846e27340ad4d1ba1ae39d41e790be96d33fbc1938ff8933b26745b44d19a7ea4f3cac283c12dd9345e8118fe50caa4052086c1330219075e0eb85709a273a0c71481671d3d3436011883a980b301480e4d0ba04a3f5c0bf8fa0978f408473b81631fa52da65b48bc69a13241c4fa8a389a0f067c8124c1f983e3f9a04bc0971ff91cce39987e29a0b05c40b78e3a99f3151c235439987320e4c85a4c29826604e4798427798520cb413b8e5d19f23cc2329c6531fad2f967e98f5102ce39da563cac71dfa2f947d44ac7958e2f940b18e32958f2b1c7864d019d8606147bf4497892e3ff24b3c967204d231621b88c493873de40c390548e670c54399936b0a86147cab5896526f64a8a462d09f118a3b7a399c4f726d655ac4e185430a3e340432492a30e662592681c15309f134063628f2299eb05b472d49c3862a1b14aa2489f99ea3d422cbc0a51386456a151c89f0546165a67fc16102de3ef2673cce720d533f62898c7286473f9c191904e99f341dc4a08fba985330a481d4cf78d0e1a3c4fc4a1f9a32287a67ad02102c23f4a679c6210471339e81d858920bd339632a90ac99bf17cca584cdb8e6617fa465c8cb1fa5333e12d9056996725f49158fe70652413a650c0e100a9326664c8fb11ede06348054c9999323f0c0c38f5e9933060c96144ff80d2019427f47d5883e1f5263fc1811d9d31e65c98b811722126c5cc4c75801e0a8437c4c73a1b231be833865521d1314e2cb89e11d4606147af4c2b875e11d2151c32d054530a6023896d1cb6416c8278f2d1f6e07ec4a049e1830205fc74b489f913e27840c0817f1d192786753818b1ec1269606d8054918f26947db489593c222544638eaa962b2c5481045cb8b9601fa60fcf2d02c23eda60acf491ce6059c7e34c059fa205fc7cd4b0b9cce2c2c60240f9925e03e240bd61d1d4a057c4e788169617399c0c38b0a980b3dac0c88eae97cf48345a54bc397863f8a5f2c16102da3902520ca411d052f0e72c816d1e552d2e2fa85fd07e12b6e56d8ffa93871a3c4e14135808a04d203ec07d16952ef603b807309f92d2e03c84fc93c322547ae49d793c2275c5a549838382260a5a5cf7702fe3ed258bc2270bfd274e4e99012962b3fac78081631c6d06ee0b381ba961b0a4c0064b0b9c7a05b477b4af39ae6366246bd45911ad2bc62fa823a95df2e1c6028b8708722ef2573d5cd01512b9680f909102de3d3a56dcfe10caa3fd256cc5f704712b5e2f9823895932b5c5648f1095af397c0b8816f1c6d2b26b3a8e4e933b16c42d48bc290db193c564412f933a04ba21bc64f10da10dc21d8a38959353cc9984387874a0e1a563c1671c9529060b68e28943703acabc49f7939e10b24e6c5f7046d25b60198037006238c2162c9cd058904d6024896c825f04d4778812f1e0d10a64e7842893c33f540bf8f9e93af19544eb4817812210ba2c8c8170b21270e08089c293af3f240bf8f9293a73f8c32a901e939310ac1e383848e1701144e445918b221c2c74c81911ead2676099899c939b159434849c98092011c7b9420d809e083403f49c79fce3afc0c28f78934b3f9c0bf8f7892cb2594767900b030a3e220efc9a503bd270606780d31ca526664cc834c826b04d4099812b1ec526f66ea869093671d943ae95a0934b26940c0817f1cf52696778818b1cfd205e38588170312061c74449a38e6e1492064c9a3134a033c0648e20934b392c0618eac9347032c06980c51c4d1f9636587e4933b04e40968ef2933316a4659498d8c0a1a546e3497d84de25f491549879f96405c0bf8f9492fb0cac9dc49638266258a0efce7d1df6061477741b98372077a4b6c0431d21259e7d181851dd9258e09b812b1ed12576096813b1de91d86813832b212d1c4e3b0871292b3184cbba49518c36253e3559110928b12544c04941872a488249fc5f50bfa0fd249ac935209607fc8174935840208148154931a07a07e4827492b8412)) (q (ReplayFast.packedGroup 6 0xc3c256850309923004850853119450f0e364819304860e6418783c3273630248508e69197e2efc31686bf25390f0e364819304860e6418783bd176e11ecb8d86bf197e1e644248b0706d205721ccc4c90731090e2648243189211d41828c6284870bdc1e1879f047e0c0c28881b11cd2149c2998243151e2d6c0d3848a8a67149c0d88a9b16ca31dc245c1091e25090e2458a5f04862ce2245c4c900c246cc0d388070a663f9421a90430dea19ca1e1c4c9078632c466c8c928787132423d8585199a1a7c2458c0b1cd20f0a245c69f08f647bc43c87fd0c121f6465d848b069648f22c2c4c9034e4a0c4118c231cd25b9c5ed4575986a14c635f930a8a0714d43a39398895b069c98493be894b1c44281870e893f1a8459f4475860229c45a490fd10a64cea0ddc61103750f5e1eb867088333cfc8d843e38c2629d21e2d34b0ce10f0e5e0860d0e1a215c3ec848b06960d4c91e8cba871b0b9c03f433b961e01820e1d185230e1c3a0c9c33b0d92070c11f802f099206c41818193152a0e346214193834e3c5c1e18a6b186e43f4187819287870f0c08496fb16a90f0e5448399861e064c949438d991a1f1c5af433b838600bc6638cab18ba2acc17b8871191231620e1c02f0a2606c40e181b119722a520c9c74703250c1e431858e8487042443841bbaece19c42328a14825f1734af88a14805f04bc1218001069600bc11081bb044a24fa0ddc55f0ac2193c70581bb071a5b3a0ddce0b00020d2c345855f0ac21a1c32784ef09e20cec90888d711ce2bba097c02f0486088460e825300020d2c2af85611c3e239c6cf812f133206a40dd412f84a6157c2b08687025e0c1c028837d929a2712121c305048509768ee825c86eb0dd41fb433b80962692121c33b005e090c36d8427083e2c5a1abc51921cd090e1cc802f05e2090c253896484870cec1cc864f005e0bc4121842b074a12ac254837d044e0894110835707821a0c1fa8cd32e4a43cc26e86f505950e66017839904b6089c3c986da87330cec01782f104860e6425382ed18a50e662158513095628221c6c999087e267205dc3c501750cee289802f05e2090c36d84a7094a149c112838d0e6e1924a11905706750e362898ccf05da22521bac3c32d410d5e28c83499dd240840c490a88677146411f8b0b118909de0c190aa84bf18148e24243805e193c1d7942d14260f041a4864f005e0ebc509942d0782090c20a8b168487193c01783af142650b41e0824304be03a419d83af04ee0c1c280433b80ce014488c828484bf5bb466942438c9e00bc1d78a130486097ca1683c106760d2620c8b16867751844b243078d9213c401f4243983a193c01783af0486284a151c6052bba1bf212fc02f075e03a402684ad028e2c44506825f243e140213bc6a90a01097e12f802f075e051c02680e9041a2c4425682c884bf193c01783af14263064121c22705da103c2898ce4825f0ebc345868709e2004437c402f893e00bc345812f1efa0ebc121864f2392157c2b08c1d1c3e34546a78d9f02da54da121cc752a4d06ee2af85610c9e21b4b67412f805e193c1d98eb521a6442a068d0410486091c75c402f836200ba01ac7170a2500be017864f01a200d41d9954300f2177c0a381530a6100be068849f005e00d4aa181470375024e1bf8888805f03441d980352a4e193caa1969700f2054c0a385df0546314c0978987118e00bc21f8439069a093c5f0809304ea465c12f8ae0805f00bc0d3834d049e2e52097c64f2a86051cb4b95750c3204bc1fa857504ed0a8e01a864f194e127caba8c2b07be0344b4b86190766550c03c85df0c860f042898717045a1612058c33b071a0dd2050ccf51e5900d61cc80d10dde1bd436483b3093e193c050803507c602c42ed82a32c8657b42c9977d060d0a8e06886ef1a52034437a803509e202c404e82a281631b2406886ef042e02c40389642860f1b2416640b1893e00d4327941f01a201d43778d2912b6314a01ac0d10dde13c436483b3006a02c406886ef0d925df406886ef04ef450468540358d920344377977d01a2127c36486ef006a09dc0ddc1bb18a509de0469642837734642894035893e00d46a18d3c806b127c36480d10dde08fc05082770422085c37a89871a16128c01a8f171fe2394c7d88fdf03763f7213bc0912c8504be1e091dc806b342c10b8035042201d409783e92b3e009440f80b8825f1c2c09782768163590c04683568143186406886ef093e02841f5822b0b09028606886ef1a5203442e886ef09e21b2418380d10766170405885d10dde13c436483571a16127425183490d922d8c0504357ac86024450d40b181a2174437784f10d9202c4183c09d1a7a127434840b181a218642e8849f0162314c40f8d0a81631bbc27886c90766350c60895c301d602c40af402f825e0c1c80b8fe71e2e3fc47298fb11ede1cbc10280450eb625043b1900d005e19f2068c49f06ae193c1d780d12aea14040a38ca72b5611d44fc82ed12c927e63278357075e127c8e480d12b56549caba8ca70a0201940a384750a261c5c329849d094a27e223ac3af08e9256e20c83e3288221521ccc511093d0d5e4e6849f094a127428987170d2103460d88c8f094e409424f8c8f0d9203444ad921f0a31034632784ef093e34cc8e48c8f0956129c3648c750926) (q (ReplayFast.packedGroup 6 0x19cc30a81932b4a08da614c0e126be1e221a1c343098527f62ca8a1892bb1b24091493f927e1a422bdc95d0af5267625f805113f9258e342868909811f3e8688f49091242da254c4a90f9d15ee4b1899d02623bc20b6c57b0d6905860b08e3502c63bfa0b0c16d02c2390a05dd14b01760fd403b834284d74d2c13540bbadfe02ec1fa494fa1e22cd23f9c391072e42ba222c39b088a1fcc27243c98ac20f222e5c5c1129d17262e485ca983335cc6c54c1183823432604c793211d048e08c81172782048a272c39b09c92fe627b901a977f0524ab949ab93560182299c2d70d7214ca130c6c304c11eee31c87ba8e4314443904b178c7a0f0443e935f162e39a238dc47d0e352e56a058c34837706ec8344b69962a0bb47334b5d80560e125a9d2f10c2d10a62298428969b0bf49d84b458fba594c5f54b4182de3d4a39ec6d50e790fde230861307ed2cee13e863f2ec52cce17c8b7e88e3142423891a896231a7c59e4b0f8c8a5b02586c2f92f412c2eb888a0b178d26ae400886913552bbe7fe8e6302c63ef2549c00f15252ba673b909302e63d42549c38d0df529d617e81c2948326ac8ab93b09437167c3f24a138d825cba4fcc6cb268e08fc94a49e38c5a1f2a167d64f059d0e761ce965893931b1c32281b58c0e06d24c6c5a91319127e34f849e937f47346cc49bbaa32362a4dbc63f04fa58da43acf371ffa05847de484d9b36352c0b68d108b7b04cc2de46db90ea3f5a194c3290db5116622c884c8eff1dfc849445988b239440b78e388bef17dc2fd866a934b2ba482a4329865241bc1969050933b25744b18f0e81e300cc98e80f0933307ec102903a927f00041a5893e92433fb478882931fb513564908b9109aa2eaa178c2f11d963e140c58fbe85e30bc474f818d1d25134626884d509962d32268cb3b09a22d124cbc79d04660a9417541e183c2409213bc2772049261e91386670cc2578a444c987111258024c3c63d085e58042e189c88ecf5344365876692b7170c50c49578d960b324a0c131026e04f4779432986560ca482646b19282060c35849419f820624750493d8de21bac348492189a2132c5ce49059f623acc0c7900a918b42541959068912b42ac0c38fa091130e9c21548538dfe1bec3559482904701e49cf4811899629f2403ca6d09a229823fdc45508b644fa3ccd02102e239da3c9d01d02de3d323bfd02102de3d423b1c6850595022607193f6810f022404385f08e5f1a7c34e86a116811c6e31396f50a111c4617c97a68e17189cb84438d85d20e32341c68320391b6e5b48fe488bf119422f807e8b7b080c2de4683a1ae14bc86f467d8a4a439a2e8c3bd0ff65d0a097c5d3025d114630a919e885b18f4228842d1cd116467a98e7902da40920b3cfd71cf2059c7a9458f94823aba2c2c0a708ca064a299c30d120a4e1a281c5031e2639440b38fae8a07140c78181631c71140e0b681611c8d13c62fc85f504fe19aa256c4ad059511b606e846c89df18ecb1b44ad82a653eca7c89b7059d0f1686790eb0b124122178c18f03223d720ddd0ab064241fa0dbc3b3075e19ca0c9c6130789015602a80630326400c281405585e2064c9a882f109de064ca3985f90bfa17d434384f10d9214440db8055037506de27881930bea17f427794730a2206dc01793611b3d0bc60c980010abe0bdc25682f10a6626ec4ab89b10c120d4c49089e7127a21e44cb45338a6638640c9457583622c32299c519032612b4277947309e21b242fe85f50d0e14cc02ac87f00a914ce2fc85f50cda19c46a894508a0701340258ea5143d12b60c9855f0ac200bc17b84ad1886331465e8cb50a061a7c304898f016512b60c981b10f2d0bc60c985130362069c6cc4193860a0bc40c984f109de12b42998957078514ce17884ad0a66013c4dd899713c626d491f92a9137d14ce0c984ef09e20f0c256442dabc610b2298cea50b2112b6178802f188632342568503198d12b69d38cc4893b069c187900689173b9c0c08fd085e30c140c982f1034e45a21e1c281050601fa0c9c6c903260f0c31d9245221249ac2b582ed093a129c8a094490d52122a1e1c3c3032600bc2568503805e310c64682f7198a1a7c3878851236601849358c068787064c36483c30d52140c8a091c08a07064c1e1802f095b1b2435483150e6e52fc2f988350e350f0e0c986c9078618ec922910924d615ac176849d094e5124245c6732ece5184937850f11290f0e01782f709920f0c62d8c372526202423ad183237212921e1c193005e132493587e32afa069c1e18ca916aa4c146c843c3834e208c60d8b7710222ac21ccd1b926750c0e0d3830f0a05090e2fb85fb0ce1064e0c984f10d9213241218303073218443cf85110efe39a429383c30aea30c21e1c6110efe06c491b895714ca31045f081bb02b2067c35f863f0f9a2b821ccc4c9073230c40d383c3083346c49c28c3503e22b7a1e1d30918610e661cc8c4707862f848508e69188210645ca43c3988e0bdc0e143038d92064c12183c30f3e08fc1818511036239a42938475246e2a0c5a9819f091511d673485270c221dfc0d8923708ea2ccc3e38a5288eb0c3c23d91ef2e36200c35f877b15261d0c5ae43c38d92064c12183c308ea324418784ad10a243bc9df872917f2428464544ad85ee4dfa23ac4c9034e) (ReplayFast.packedGroup 6 0x26ec1fa89bf197a015428c8c0f15e526fe08984e9029a0ecc22284f89377044c0a683b30dea111434585f90abe17d42b0868712b226d427c8ca100aa19c41578217199125669e0811289d3044c222868b0bf213a45b188fd00aa20fe17689a289d3044c37a8c110226516437a84450d1e17d427484a7197a205441f851317cd20fe08983b30d1617e42fa86872a165614650867121a64fdc05480212aae287a274d4af02261114000834b0bf2157c2fa856128523324338883f169626fc2749660907f17e44ac883f0a45256661485188227266434586870df6256408982e10969044e08989e8854347dc395411392b2044c47a816a850b1a2c34386f7043a0a84953801b029617d44278253271a328ca2882848227256408988f50edb472c6cc411392b2052c34586870dee1db49af81128edb0f94071950b0ed9044e34586870dee08744ac9509029617d4a0c89b511ea044c01089bb01c2514450f950f193125664cc895898230acc11582b0933311140d84959933232ec6088d29137e0d4418f808922a21dfc000834b0abe1a2c34386f70ac21bec95589590bf2336c176873699b711142944cbb982234a44df8001069602342fe8ae719471a2c2fc86870dee51e48694c2ba6be4002608c44526be144a577c001069617f42fa83f50a2d26660cf8d9a927f33ac6974445888a38722cbcd970262354a222caef088a165c29d8c111331165e34586870df624fc0a58597268e04422cbc6870d161bec2cb893e850b434c142493f8d161a1c2228aef0d1e34a429e893f26be145a222c44518564f04aa496729857111460786870d161bec222859791ea0bca222c4450a763862222caef088a30ac29e86870d161bec17a85972b0a0ae450f45978d0e1a2c37d86f70bf217d417982f5044a19c497285f90bfa0ae42cb4445a6be2bbc60c86870d161bec37b85f50a2e11147528ca301c2337410e8cb99e2a45b2651caef1832145c222808d2a421a2c34386f70df649244dd4445879a2bbc60c808d2a420d442bd800b0d0e1a2c37d86f70a5a1b6400080370bf21a3c2af85f50ac20bb4112822b2c4219c4955838b229a1b7c261852b07fa11140cf8d951946360a222c00b1ab2373c6e58dcd092a1112651c1ff2cb131369a39328937717e42fa867121a620ea0b4c9bb2a3235a40b48d3698571a2c2fc855f0ac21a1c37b85590df60ec410e825301c64aacbb1950b227e26fa60cc68b0bf2157c2b086870dee156437d83b104a60224bb192aa82d735cc60c8cfb02d635a24ccc9991b3130466948c0f8d161a1caa495170df52bbe2a192170d0e1a2c37d814f0a8a17e42fa91332c922bba606c14f0bf217d4b2481ad15df19c486949b580360194089478981c20fbc3c449b1869a26c42d189b489d30894694406780d2019c27449999a1e35ea498c2432e9d241625c84b1125d1fce32f8c0c87af184c1eb85fe8e330e6c3f944218602024a0b1cc2b0c7258da049c0930842058c17994ed0362367c6f6816f1a9d10860b18093044a08ac0d885f90bea2abc338866d1b3e539c626800d21fe32e41f28e188127024c179830508411c5e4cc89308843024c0d881632886108404981b119e91a16482818903063a8a210d11d18a5024e0b187190e2e0c14049861f05de1c841ee8cda8127058c38c8717060a291407d961d2be6187ca2185270a4a1c8438e809307ba4c3c34280a722b610849569333007630441664731a9f60c8a38cc5130e2d108629384210a491c5e65181b102c60234a2182ed12ca03ec0af458f9df2061474341638b1e1c5c0d88d151b3e058c6c047178b1e303c88e81b1193206c42c78aef181e163c65d87191a221c5c3984d1183622f1a38cccbb0362303c88e858f178e314c38c881f0a4d32ee2c78c0f03622f1c9c6911d0362314c08a8427232a1462607c58f1a211cfe56b823315b207b40ed47318e625a9a2c7c1b10b1e1cfc557c55f0ac2175c70f8d9f0352303a39fc58f0bea1a1c39f8aaf0e392d8ea868cfb1b1605cc69b4aaf8b1e1a2c17692450a4a2abc88e8111141601ec18f84f0955f06c4557858e8e7f163ca9781b10b1e34cc000834b0a2a5c04176873e8b1f163c0d88cba8b1f163cb0e82ed1a8a1c5c6a385270a4647ac3678b63063212c4167c2cf0595351e6a2858f0e2e1c6417681b1103e351c1e085ff0c8e14944b284b109721a426a3c5110b1d3516289858e9a871e648494095812a057a2c7c1b10b1d34cea778d29a57e3662507c2c7141e07ca2c7d4ef2e21091e123858e96e3008c00c802116e1346630a863b2cc6038ca3c4d11836222d2651c1b129de1dfa43ac65f0cca57b23a5c87519461d2c78b4115817e045405e4d0d8ce219cc31c85dc870b0e14ba74cb980ea01e4a6e44218842230a39fc5232bce149a216d70107821cfc2164aef99722bba682c63b0c7a149a67fc6d7059933d6289889e99b31ae49e686e489cb0e6c90184e4982330440f94ccd8a1a1874b424cbf8d9213ac9bc4cbd8d921aa43e180550df532eea778c8e997332e4ba08fb0997305940b88e48996b447408b93c1023200a437f8c8b00f6170c1c14ca7abe6323a651ccff02d23ec2647c0971a0a394c0b98f168e970594782424b9ea23f4c0b4909282c305843a540d181a2415481d824b1d7d322e36495d7098531d627590329857)))) (q (q (ReplayFast.packedGroup 6 0x14000806700a2013c034853b0a7a13c401f8f7d013a00dc70f8ded04460044553409d8a7a001400080670a7601a4278803f1efa01440278221006d00fe86a800500ce0144026855f0ac226144e589dd1b1e2dba000ce1d000217d4343803e80af00140498b6304460ad2000c001036200040028421000a1e5c1fc403f8e3a0004289400b800a17e42fa866d155e00142fc85f50cda53f2000c0010a7a3872000d4eb26be2bbc000809f0015000604e800b01be17e4345853f0e6a02cc34784c100ae3b5c0028001069644cc158803f1bce0d5202bc00b0a7e3ccc02b409d813a002a04fc1432255027606f8225226600fa02bc68f0d1613042b085630202015c68e83891dba24fc000834b08622f72008cd9f02e23452005caef013a506404e8011013e139c008809d1dae00142fc85f5001619aca7e8d9f1bda05946c0400b8022027404f93290512157c2b282230b2e002c27480050ac2175c42081c6813f17d401f950904690276008809f06a205a4002811304460ad4120827f074e0acc04e8200848300142fc85f517d9044e00280010bf2157c2fa85610ce2175c5538f7d1c2235342448a6a813f0044005828509d2001434585f90bea15842b2811304460ad4120866b04a60a3c89d94cb16ce027c5198d9d02de3532129c2190bf217d41624241856a002c14284e9000a157c2b085650bae0274420828f038d044e0028001069617e42af85f50ac219c42eb8f7d022610c4002855f0ac23142089c0050ac2157c2fc85f50ce2175c3b08dd2813b0014a73401180222bba01fc0050bf2157c2fa85610ce2175c7be94cb081100462ab80050bf2157c2fa8561044a19c42eb8f7d1069001601f8011000900fe12090d500a20134002811300020d2c44b8edd013a14fc2a28b4b007d090600282410023307400882e904a60272174c0111e520012129c0050a863852120d217000a0044345868707561bea008c011242d02760d8800480231a2c34386fb181a0016002801119c500de000834b0abe1584473837c800b0044002803700735524179403785c200442fa8005048208640a9811300020d2c2fe952904a600dc43f8b4b075e0ba4441403784a60904a948011000a086437a81530db22bc4070876b0dbe0c7c1d7809d0072367c0058373285a193c01b43738a8234f218fc241002254a457880050dea17e42fa866b0482004410c8cb885d337b46a782951b65094e12980112a5e09042fa80050022086437a85f907ca0b163358cb8848300446cf86870d161a3c6f6832b137900de00080371b5e35242de8e16807f00042af82408023386400280550d161a1c008814d11ea0b1401f405589d6015201fc4f907661be2008c68b0d0e00441748575007d0ba601f8001069617f42fa822507ea094e1628510840300046cf8e0b1b66353c6c08de304021c4caad403f9dca004600281130d1615842b1868702a61bd4174831f0a8e0ebc008805504ce094c01f88a9113a069c65b4253abe61bd41298cc0863f001437a8253022600041a585f90bfa157c2fa85610aca158c33582c500aa0c7c1338373153a2a7c4a68f7d2c9e3eb411295fb07ea2e1c70543738002492c6d942e9800a0ba42a38055075e340a18fc6f504a6044c18f42e9858a15842b1800500aa099c37a8253022600041a5855f05d20894222894d11ce2a7218fc0010696157c4738a9085d3001437a85f90bea19ac08980010696157c7be8a95153e069c22042c5a9d60012159c76d1f5a36f2129c00106961a2c3478687042a0a7c16240059c324d7c28989e9000a0c7c2c5868b0d0e1bdc1598c1904a60874174884e863f044c000868b0abe17d42b086870a7a1bdc8a882b304a64aac0a2887708c20c7c1b98edd147a29dc1a98a608b171a2c34386fb0b4a00140a582b3886a044c345855f0bea158434386f722a2167c129821d255621dc2308b471152435444b888b110e1b0c1b883b90b150906451889306a6221a002c68b0d0e1bec6268004838f36cc1208dc2813f369c1208db8800b14b400292170bf2157c2fa85610b4a0d4404f82230ce20acc955409f838e14b415a809e8b4b1b642968d9f000216947094597a35a165a3b6c04900863492274c001072a0e5c70144458d16013c7d682bd19ed0a16a968bca838f1a2c34386fb088a071cab6887b044a0a12002c0011c260e5c08986d90002384c7058d4f000a34520e3d347088a14b4110809f82261b6400080370696157c70984311b3e36cc6a78397026e28944488a67013e071c9024445a68e111224dcc3b17d2315424d8c2c888b1a2c34386fb2652044c9af82f700020d2c2fc855f0ac24e4c05984311b3e37545348a6714de0c9441e42b3a29a0e2c08986d900020d2c70984311c02353c4578d668227266408982b3109a1f0c42682b309d2044c2228c2b2a921db2426c1130566053427483af088a20fe02a84f8856713a41598b6302d257cc6f48d9902de35222bac2530df10ace089844509d20ebc02a883f1a0634a411582b30ae920fe41f884d107e23f41768113088a015434585f9134520fe2228c2b09d11f0eaa4816a89d31f0c27487e512b11f0e70e8113088a17d441f80550f86144c3bf483f888a1a2c2fc88d716c620fc47e48d78226111429185250ad64f3c46b44e99c3a13a408986f5088a00041a585fd0bea) (ReplayFast.packedGroup 6 0x17a4220830b2bb609d42cf89150dfe0b4419b4575835e2aca2b9cab508f62ae4558970f10ca218c8f2918300c24dbc52e851b14fe1334480901a8ac30004af5852a8a0b30dcb598ade889b0bf4226946c85670ffc61940bb817607ce18a819dac7a0c5436886dd26f64dac8f58847059e208c0f94171a6f61b149c9936b062a1904b0e88472c9e158205dc0bb0a2e0acc282819d02e2067c1878e251802402c2b98ca906262bfc0578eb327ea333c0b14573a01630041898aff04ea02bc7f390571d65141605d82b3033a05c4187815909263894282880110d2535c9df93850e5215ca05dc19d056616140b888dd18024efc4358749033e0c3c05d900b268e0c4c5ac8aff02fb0be4b5940bb8002155c28b819d056616140b888dd18024efc434878110c61dcc0cf830f18761b6424983cd0a5a20d49a38b5905f204240be8177013205549c682f515fe02bc0cb811b01765a54563857502c11616159819d02e2056446e8505100620043bd8869268e4efc5f48743166d158650c86fe8a0b285c9b78be8856706741598505088615842c2458b824e26722c2c50717fe281c8d145619c4a05c2282c285033913feb9992fb2676325c1ff8b54858b2ff45ef86050dfa1a7c42e898f0e922fecb5982c487db0c3c35f89e2856705c428b819d268e0bf446e855707da20d40ba861324ca0a1427f8505271a067c159977907d622d2282c155061e4d7227fcc33231a30d227cc1590a090fb612f84fe833b05c40ce8cb118c6155c28d8c2300c2200c3bd87830e862dfc000800f1962146c61188e91646067c25786d7271a570c7f992c083f7184c932419d8a2e13e42b081710aae0674657819f05fa2d347fe885d0e921b5c0fd8cab06022d6c40e8b3b2db507ee5a6885d0e92215c3ee82fd2d662c0439e831303f632920cec19d0a3605641f6936f100620043c1885b0d2e2d3461088e916762c821f6c15918c22fac5a69159142d06762b0864f2e6621448d9815926de06720fdd69111c906762b083cd0a5a25cc4bb8c6118ba1814b99885910ae21443fb87dd2366285c5f5921918ae18942d4884b11ca5aac1f68657073604f40fd819c89f3145c0b884f9187a1a7c0cf82fd0b0a5ccc42d885d0ef21d24b598b01268e2d6c08496bf02ed161617e819f11ba300c61e86d909260f342968cab02ea327468f885110b61df43bc934716b604240bb817d02aa02649c682f516020c240578197023602ec9948f0d1e1e15d6446857b09c902ee3099265196a322c05d8e7e89f305c446e934709f1158e04a8a4507e913e60ac84f902ea158c9b7880110b64bec99d8b6c89f3056427c869f26de200442d973326762de227ccc5d0c0a13e22b1c4f90c12313a27cc15917d62d2450b9159257505c628b84f902e1141ea6b9157169913c69a98c9c82e3155c0b884f10a0e30ec63597171959141e27881590a0e158c2ba9737185915d6a44880110d2535a2b1c15908123214b8689b7163d13c629582850886158c22184f1106a39a4137819f05fa0c3c9f1833489e35eb463441718a5613c40b8927689e313c461e8c6d2e2e32ba278c4f109d2200442d86970acb0004af544f18c0a13c4a354563ae662144877970f2f2631a22b0c6950d3e3182283c62702b21c2c61694ab26dd13e600085170aae14ac27c86130c7a49941f7842c89f3145c27c855689ff4d1c28344f9a68e13e441a84ff0ac22d640cf830f05f2586c93e900a8ac313fc0ac870b185a1f1c5a7455f8002510227fccb1190e2dfc60b93e502b20be4b5d932f0a0913e629584f909fe20d4283c7b7098913fe00082fd19561bf442e87492d66510458044f989f2097c41a44f985fa20d437e84f190a246cc274c15926de522461744e78c4e18b4670425f82b2097a262d73328262c42222c72723621b0453c4441a71a06aa1e5c63f2ea5008e0158023079510c69df8a5a87131b8c3ed86e486fb183c337437382b24c7a1aac6b90d2a440455e4351a7c6207218fc2ed05950ba60ac9489142e141c1dd8b82858b07c456842b3a8320454629428f81ee3fca142cabd10024ea20ecca8d1492076453f427f863206aa12ed0570002036c12e42538ca6543c4eb8d168483314c6678c988403000437584e0838f457cb5141afae661a7c34a8a6c831f06bc3588faf031e3ac20d7c6b1200d05c6678967918c505ae00094b482d35ccca0981658d3e2892089c6270c662962059c0010de21e8204fc3090d090276141858480cf3cfc938882a80af258c41c403f8d1216fa01bc391115d00465cb883d1731002e22b852b0aa5001622b852a8003386400080650016018c0d780050001002e9af80010022002c01b4005a1aa00140338051009e01342b08e131ace25344a28e00806f00140338051009a1a2c347855f0ac220a427f8edd131625fc4c085a31c35002e01b80010032002ca90803e806f0004002855f0ac222e445888a3115200dc34a92fb0d76168c26484c4807f0044000800508423a940b54037a1aa00140338051009a157c2b088971162228c45485a316dd002e00880050002019c0348241084200dca938057001500de002806700a201342af856121aa50ac4bd89b116dd0046002800100ce0144027804d0d161a3c2b08011105200dc2a38edd1bf900de00080110d1e1a2c414806500d2001427e85568023)) (q (ReplayFast.packedGroup 6 0x1742a841718e6605c2267d2c922ca1434bb186af044a240a220c43b0ff10e7634d82d719b109de7898e8503023c0a0ecc0752561041e0ec801700ba14ec9bd8bbd204a041cab3964b1fae234c0c08eea83b301742a3853b002e2ef41ce8107177a23c4ac195672c9609dc36d88d303b10e76812938d0626559c44a436d8ce6566469642e38a76017213bcbbd11e2592c469842a84a709dc7eb41d993ea297c40f8a5082d33254630410783b2342a00bc6cb099e017427a84eb0a8e14ec2c887e3047e005c37a86f305c605ac3b693b505ea094c36d8560802f13ac27a86cb047e08bc29d87e30e12145c1e685470a5a1724302836d0b3606ac0b488bb117e2a3c5408a71146e46e483f902521b6250c1698107002e034c1ce436d89d613d4365823f045e14ec38485170c4e166c0d5844106da0c34bc48a608b371b2c11f859b0e96323c9cf93cf1a79166e365823f0b361b6a2e4c7e30ac21b6c8128f530b3605bc84a459ba73e165e17694d08b231b2c02e84f509d60c4c9c6939f098a161637994d0888311045314561956629ec5359323151113c630a9264899f017427a84f30a8e1c2428b83c3013b19ccbd886ef142a05ac470809c88f311e43a244c5a76a169224cc6150b7904fe348922723e1047632192f3296e0dfc2cd8483139d041e08382d503460474267813e8887067c38844318d722caa1f2cbd10e85017602e850d07bf0c14b13861f2c2259844ba832580ea084c42f4113994e1d2a02ec0bb0a7a1f8c089805d151a098e05d853d1a0d07669588d3c835f49bc131867a822702ec089805d017614f421a84310a2e0f7c1f2849903b22a245318a8f1516181431381af10b221443fb90ef0cb65c0c4b5859f0b5216c45438a850da64d4c091832483b302ec29e805d0862145c1f2849907be110c36b812303b222d2221c443089e10d426284f117fa102417e8a4089e3110cb99885121de0b1617e93bf058913166558c03195e1814314973310b21fdc32b859f0b6213c224cc45d08c610d42b0849915122a3c30284c510b21fdcb81859f13e21bfa24cc46308ba15844ae844f13e220b437f8c75024a17241c1917d116910c602e80bb0a7a145c2278d07151229cc5318a8f14a2181434f92fd24bd0766af981d9283203ec24c8c8e83b334f4048815f01ee1642040cbb11a79017605d81131026020455c80bb0a7a14b4558862703b2124c28b83cd07be113c231845d07ca29bc52e89ab00ba165c55a41d994fe0764a2b844f14b9020605d80810227118428b4081902602ec29e852d0226145c1e683df089e118c22e83e5104602042188a6b16362932040c4930db21b242b0812300bb40948718e791ea6430c02e80810fe1044e40980bb0a2e113c4118113103e252c2c2482394e2297c2098ab2903f29349918a4e902702ec28b8463089e14f41f2859102b2506469f8fd68003000448247f380022dc23c4c0010f111f9e00087f28fb7000443a43d780020f5a216c00108591f560008d188953000425447c380022efa07cc00101f11e8600089f88f2f000449e47958002261a228c00108a11e2e00088428edb0004ac3473d8002598a39ac0010fa908b6000822c8e3f00043c5467b800219ea02cc00100b10cfe000833e8e3b00043d043db80020f6a389c001103d1c2e000930e88db0004236468d80021a3211fc001047d1be600092588dcb00048ca46df80025a9a358c0012e511a5e000871e8d230004b0f44e180021382347c001125d023e000808e881f0004207468b800255ca343c0012b851a1600095808ce300048a145c78002171a337c001288919b60008a108bff0004a21438180020e022fec00128990fbe00083ee8bf30004a2445f58002443a1f3c00107cd17a600088548bcb00048ad44af800212ba2f1c001228116fe000890e8b7b00042ff45a580021a422cbc56112b915d63029702864b0c94bbc4573a832342a2b0c6c9152512660af82ed06bb024446d40bb8a2e02ec1ae8a8d03e6298c547844188822144877830f277e1ca48dd8a51150e48645394441a5f64dfc54282fb07fe28a21b6c16922ae5e4a1aec1f30176145c220855714de2ae41ae8ab50ae615844d58a5c86bb29bc55c84991562189c1ae881314b90d760008a6f08f6146c872800106ba51040d5435d9556189ca5488632306219c3fb915314fe4af42f285ef2e121b04187827506da597443089151546167c2c486ab06ba404224cca6f08f62ae430992650ac22aac52e86bf061e5c6a220c5170176110424c85750aad10c623d92ff108a218c218458594f62c6c527457588f64bfc2ba9323108a29f4431851b086115d62ba861324ca158497b86b70d7e466452b85b51539158628d85608aeb211443197ab106912662ab857514da2a5c530851b149a29048c482fb0c1212622bac5750bc617943028609257a29ac533817514c115d68c48a4d11ba2984266d4cf0d421a7424cca2507fe299a220c5170176155c5388441156e12642b0851b14be01842da8801154a216c9d883ff19d9126653888450fce2adc55985750c0a21444a191b314be4dbc28d81551502133441984988883145c05d855714e21a7c22088dd14be0184400885b0b0a4d1c0ba8a3729b62a922c2d73315651106538856108f61a7c55988452e661e543d4883110a246cc9b790f702aa) (q (ReplayFast.packedGroup 6 0x1b2402884c308ee146c2e1803b122e24a448e86bf15c65c6a01dc4eb003a522c0ba859f007a01343648051098611dc2e1803b0612013c92d87ff100248d4434872912c244b44e2404f9336267c4a982870e5100ee01d804d009614c201dc4eb009a014401d8c8a807b24e44bc89af1102276a01dc06322650076032804f003a1b2c01e85d50b9a167c23081fb0c26576401d80d7017601cc26484eb0dde1bd411f842d12061db400b853b09360b2c0348ab914fe297423c8aaa80d3140c176845880770194027801d0d9600f42e985d50b9a11840fd95d900d214fc2a4882f268e1f0c04d807f13e200fc0a189570982027401d876700565874acf8167070d02762309763032618fcacf802b1431026e0348549268e007401e85cd08c2184c07281932aa208da034c01d007a174c2e684610c260dd2032c01d007a174c2e684610c2657648848065017614fc1ba40658c760074365803d0b9a173c481404f809e014e03280630359013e034804b003a118406489e700a2006c00f804d0d9600f42e686132bb20f34327852d0db21bd437882e10aae1b7cacf85630af60fd409783b70926147426180530612013c0b084e5158d013e45c889b11262edc460401d813a279c032806300a2006c00c801d009a026c365803d0b9a11840fd95d9009e15649a380690aae19c41ee9145025e1474261815f00a60c243f3883b05ee0f1445c88a9114620f446043c5878a242c4b889a90f8e28121e2c3c5127625e453a8952878b0f144f6899f0f8e23fa1e2c04b009a077c0848913107a23e2097c6f10036007c2428685137214aa027c09d009e0134365803d09d65664166409d807a5764230809b0baa035c05d807301c2027205dc0bb0ab1035eaec89f313be02ea04dc6cb007a174c2ea85cd0b3e11840fd95d901be2cec04d97631cd218ec06b812f13be00fc03f89f115261f0c0a186fb12ae1a4c50c802b15f2567c40a852b070e430c24d89f5159a2f745098bea80b7016c78d848921950e1e2958833218608365388a61099a298a097c0510036007c026803d00d21bc4097853f2bfa12140b5412f807a019404d976301be1184097965e81371b2c01e85d30baa026c4ec80652c91026e01e80df0d96174c2ea846103f61bc4112806900fe050cb13803a80d301340278956807b118430985c50bee026c1fb83f1007a01a400f836304461aac26e403d8b8a11842fb809b07ee038401e828113be44cc37f403d8b8a11842fb809b07ee184c1f88559041a007c8f98223007908362e284610136156427a84f30785078e59c8b5b10f22d2204dc20d0dfe026c032814f00b9026e10685c50506026c36487e90d1206b482c805c81371714106846105065dcc0f1852b0135083629d84f309ea13ac26484610c2619ac31f85c52ee607ecaec87e501c208341c383c31322238c4a4882913c90e1e2a4853b09d60e1c00b89b5078a3a9436d47e58a9214ecbb9846103f613ac1c384f30c2619ac2e2934b0fca005c00f804f136a0d8c01e822108b20f161e288a88fcb13d441c87e5023120e6bb9846103c613acaec86130cd618fc41985490a7613cc27a85c50a063a941e1483394fe06ac55c8a5d151a4f941868cc2905b0c2cbc546498c921cda415c64b0c8a452a414c3fd015e0dc482b8ee3070e3b6a411c4eb0e65207e02e85528f4f0d34127817c8d2f3f643b642db917a0b6c1994601860a45941ef456b8a7e14ec131449f809a426a1b9c5a50d8a1b24292417d82fa3124b79835586aa2b84623849f2ce22cfc1b98c4305f6504c42e87492d6629921b9c17d1892127c4dc837310ba1d241a6849f2ce22cfc16b8c4706aa2b84185961314c9127e0be831518910dce623837307fe30fc9208d1e86e718041b9417d82fa29921b9cb3f093e503a0bec7a7167e15ac621817d186205641aa8ae1062206c40cf82f90d2e0dcc3cf80928f4f15ac621817d1862056434b861111491a5e618835515c218d430091b5188d15ae2b5817d06aa2b840cf961b05fa5024623456b86aa2b8459f819f05f2586a0becc3102b20d545708311090e1e9c34b8b3f0ad605f4621456b8a22144c61881590ad6218c8c18a170aca2f8234bc35515c20c4461885130c6a46bc43191830d2e13e2409c4070fa243122b5c35515c20c449c387290d7231043dd834c86ab18041aa8b3f0ad6312453287f9188e127c17f81f1131e31023fcc3051e2915ae1aa8a650e7615ac04943558ff20d54624831714ca108439d435591aa1fe4623834d14ca0d5461847f991aa299461887f91892311c300946b10a246cc55e47f9988e003c300966d0d8a29940aa85a508ee30c4a3f946a8fe308fc158474580aa4d1a34bc47708fa1a5c36b8c268e2345844aa467b8c4a263233bc0ab23a5196e0aa85ea8b3716445d6859b19122ca22cdca3d0b362ebc5c887c71745166e2c896f3175916462cd8baf0b2253145d445c980ba15622c8c59b175e16440b88baa8b231724594941310ae1f742c882d72d562e9c0f896a91589172651e85910b362ebc17e84db10ba1d24b598ac506020c5a2cdca3d05fa166c18785c9174a0d045d593e3103a0ffc59443418d9648f430b919906825a222e4c2fd1a3e21448d98abd1745166e5d4859b0cee1afc26d8ba710ba07c43a496b31589166e5c8869f0ce9164634f8b908aa3) (ReplayFast.packedGroup 6 0x9d40d54161a2a609320aec599102104e626590d082675ea42398629077210e4203412d8c6602bc4094129815e5e0a06bc0d716f628cc17e84fa81af180451981e901ae2df2086c53f05c5042e9bd81aa81fb10fc2c1408fa01631fc7e1406f811e01ba07ad2670f4d03c618790aa81db194ca0c827681af024c3f140d3a9de49e2062c60905fa559205fd1ab079102de0af8c52801305cc4644007800e00247f34035806a0dca051c83f0a0102861d389fd0b2a2d72045c41708d9012602a8500801300240d8404781ce44ca004c0d71fce001e0cd8009118e271c00385ff051e0282003c049033600244e38f7920d2231cb019063012205744e1812d0116396c1768ff322fa03b407b8f2d008e02fc003906b021a1d9405183cd079e416cab480b6808f066c00488c7138e3de483490670116396cb019063008e02440ae8045025a229c1e680b987be145a05bd02d03ee02e2003c0bf20d63cb40778e5b016e042c3b280a3079a0f3c062905b205a0eb41b38567000d028e3ae80a2818b0f341e793e920b502de05b906b017f07f405cc2b7207502de8298f2d052a40b41448d272ef633cc9f4408b8012066c2ff89c6809300240cd88c701e2270a023c39b071e0e54832905f20b6108c25192ce801341a40d3800920ca011c24984b720be5064796803301720e44024804d025a066c04584bb2b8a02dc2cc40b981a6032c06290631cb6523c75f408b808e12c405f808b209e1c5c10488fb20d615dc092866c816f0174833408b808e12c40a2871d057a003c81d81fd20d61e5cabf4047817e04a403d804720c6022c20b846d0a7a419a045c0bf0252051405b4047817e04a40a28009008e009404580b79d7e06040c48fb701e24152045d0650a5e034c0a295831e5a00cc039812d0336552c05b80b90c960ff4211808b05820c8a045d05f009206cc11e9065073640ec38b874f08921e3c32781e519ce07b450e4047817e04a4039804d008e41540c181891f6e3afc048960d256207ac0164047801241941cd80d3017e04a40a295831e5a00cc039804d025a0b0481d8717008e1d3c3a8878f0eb6022c75f81811f6e03c60cd82ed1965022e078808b0122396c050952b1f6d03c605b802d047a06e205fc00920ca01340cd80fb1f6e06040c18ebf20aa02fc20b90630a5e0ae416185c901ea00a4337817d0f4e5dec355959f0dfd02fe07d8fb703023afc0cd80f5183e3cb407e80ed004200a40049065009a02e405f807701ba418c297839b01e2124c25c910d20ce5dec02e83630c2e1e9a078c04d26f617242944009825a066c099813920d24154827956b2aae129c7db802101ea0b040c08f2d183e40ec38b8ebf008e057400480bf26f614a429d9066801300cc21384170846107c831905f071e0024078876520a6556c116902c82bb030406980b9082e418a09cc13305724152099c1831f6e55ac834412d827604e4096813320ca413c7bc8f2d01ea560c15f82a909421692097c6150fe5035e834853f20cd03264478e9481371844358404f8612196a01dc023003a00ec02786cb003e48fc5968b5116da0eec93187c10ffe185417b926080cb11a4a3c401f8b9a48f4355801d23325a2479c801f0af2277a027d23f0076008c00e804f0b22019491e85cd0cf256545c78849179e0dc485e815d1595019617d8bc91a3e21448d984e91495013e01d82fb0f8100ee91f869f0e06008c00e8c6d2ec22eec5ad860d05f61c3442c8857246a1f6401d8ca52d1e0d0464e8353051a4be201dcbbb0c1a26bc5ad86390d8e237c64e835325aa2a3a015d6490ce5008e27586c900461fa434490590dfe00ec02784eb0d92008c3f4868920b21bfc4c1801d043200ac0a28b4700c900ae01187e90d1213ac36490590dfe026c1bd802b09e1026e01187e90d1213ac36484c3009e026c20585c68137008c2758983003a019628b8558809f13ac01186ff19a2013a028cb2705f60042027c4eb00461bfc339846708d2151424f89f0807719cc233802b88d227c2011c023003a522c0288bbb0b862ecc31686bf172628fc015804f177100ae011801d00a22e4c0ba85d306ce00ec2e186c909d61aa4308879f197e01742708825226653dc29f974701b200f4380802b17090146011801d02ea174c1b3803b0b861b24275806500a21aa4308879f197e01742708825226653dc29f974701b200f4380934709660ae404d8b81013b0c3c78c409b80b628e43e38b2480a3019401185c309d6007428b805101362f345cf8b8d0d7e1f4a04dc01d0a2e13ac02880650046170c0ba809b013a290c2da8a38813b29d41f68b8881372e0453a8a3a80cb0074a45802302ea2f240328bdb0c122e842758517149601445c782fd10f1019600e948b00462e840ba85d306ce00ec2e186c909d61aa4308879f197e01742708825226653dc29f974701b200f43808b8f005712cc02d4023803a0f7c01d85c30ba605d436484eb003a145c02880230ab200ac332865f01ca59242de803f02860d0a015c5170ba60d9c2ea85c30056037c48340638e5e1c32015c6c900fe2a4c8998143191618541c18025005602a46224023803a145c27580510076174c2ea81750d9211a433486630cba2a4c39e85bd046e008c0ed405188ae5d32027c30f0f9500f636485a4807700740ba859f09d6127ca45803d009a))))) (q (q (q (ReplayFast.packedGroup 6 0x5f40d881a72d020cdc17b826f2c4e08d403581e90a223fb44e8914483d3069c1f18527093a3fbc0f494f905720aec31c972086fb499c30080508683499cb798b4918c20b5c538819f05f20c141a094fb22663fe404980192ea10d067f4906f036214fcba84319860a4dd418c4325acc2589c19281da8633180405243178d9e0c6216dc3c10e150ace0ac912e855f17341be42a38e121462136d1e713d6202212fc1592911075617280a5814a0c1488181b10d5248e43d3415d8f4e057440340a587be0754327830505e623440d8926719124484b1385d727e202942ff815f01f634f44b3809310d907568b28ccd078217943218225089e1434aec864f256e175c63941d3856e0aba0e4c1b5101506964b184111185064e2d282cd038208220b0c2dd03aa0aba037c6d70d1d01460be809303524692008c0511742064c561830d00de2e7c008816112d606920b0c06f173e0c1430f80511742064c561830d002205845cb938b034b499c5ce416190d61d240288ba103262b0c186801104ea0ffc5938161173a2c3451d416180de05820c9c06f0ff22e7a0b8c4eb075901be0288ba1002228ec12f809a80a304a4037873300a205f426a81c880a30c54094806f23d605c42ec805082e304a45ce8011173216a4037851f18f104a60948161a4ce2e7a094c6c5002201bc399864f025205f488a8319158609d40039355284e039408385588253069c296870903621464810406f82520ff4037817d0a3a0044943979d158504a69358b8080df00440378b810876026c1de826d14750316491901680df01bcab18ac280df004413a823d034e14b4327926b000e2e04235941a80a32e740088b990b5231e2008c011298a2e6a008c0c5173201bc561863117362e8435f830d02522e7c59a886b0e920044593805106822e7440e8a3a802303140378ac3174204a45cf830d07fe494c008412980de2b0c5d0830d018a2e640948b9d0e5221943ee8161164e0b5c8ed9367172d0586a698b9a82532e6c182887c80df03145cc806f1722026c9bd8ba10c5a28ec1878159103501be094816101362e6c0118171173e1b243478477090612040378319174101be5cd863f018a2e6435f92ed23621a748c2880d172e2e040aa860f00de074a0b8c611211505860628b99173a1aec0948b9b02c22e8431694d3173e3c5404d82f723850586a4586cf26da0c5c2108a3a825304a49bd8ba082532c9c18780c51732124c5cd863f0252008c0be81a70e5221a43c0830f1e2a4e3417b81551bae0654137867682530c3c35f891912362e7434d82d70e523c54432886b05ee1f743a4979905b60ccc19885ad034e06941c440c5973605840948b27018a2e742218a3a82c32e6c0b094d3173d058600781610da623ac5cb8609018a2e7434a868f08ee026c0b88ba129822e04290948c82e31b4c04d868f08ee4bfa0b0c09b172203145ce8695298a533c5d040c5818a04a6a628ba0818b1eec5cf88492b2a48f45cb869d018a1644a67809a818b18e424c83b711422b0c31a884906d242845c081292709026e5318171191205c40b0967311de07441ff8c3318760bf4062809b1a3e21743a483dd187a1b1434782090a0a18ec24c40c582e2026c56f8c39054630f435c938710c646e40c98c3b018a0aca151c16126e9064e644817182c205c49ba8c3c82e3067c59e82f902c2026c56f85331872064c61d887d2c3630da0b0c161187a064c1e4416181362b7c0b08c39060a30ec1858301167a298c1cc881c82c3499c91f816102fa05c461b82a3087649ac5ef42a39876026c56f82750c560bdc1514171862a1b44aa2816182c21b740b8416198720c5417b809b15be05841e4c305187505860b08c252b1e522c28e8bdf186e16cc31b8275131a30d204dc3e71e2a07c461a86bf061e026c61b8e6b060a5a0c4318c3b15f62cf204dca63033e0c3c0f88c350d7e18b49c6961d032630ec46a809b167a08243c58c39129e4f120b0c193187a531461b816107920c6c1f3d37b187905862498161032630f20b0c695272a2b7c61b8bdf015e0c2c18a86d104ea0f6417a84db108e21640ee81608793167c2d48b9487330e643d44193a2e21c241e4411d86fe146c0c9811d097d0f761e4917118750f261e4885121de10621e4cc3b1a3e30cc531933b27621bf459e8c390f8a30da127c24f06a90f162cf940b0355064e28d837f0325043613a80068033006408643c38032207a1d6c0190aa1041e00c810680bb006402e40178032005a1d5c01907550e3e00c89f6871b00643fd438780320e321bdc01908bd0dd600c83c286e70064b1d434780321c7a1a1c01908a50b8e00c848e807f006401f42c1803225a210dc01904350afe00c8fb2857b00645b041d38032074a154c01916d50a7600c8b46851b006490a428780322bb213bc019141909a600c8a00842300644fd420980320d1a0fec01913e107ee00c89de83ef00644ea41eb80322092016c019005901fe00c807e83d30fbc1f3868283cb1a7c4af4113a9725592029c1130efd006602980188373438c3c890ce816f2314812404da146100484e404b8c7e09a200dceb70802411a00cc01b0032012c02680b683274e248cb82110da6190cb578d8d053a02fc24184ed085104769c491970422127c09284530239062675e840120c104ce057813282eb) (ReplayFast.packedGroup 6 0x33e403440679046017200bc01714ba019c9338a5a80cf019c00b8a5d14be32240f18a2280cf005cb798a5c802f181c00b8a5b00ce04e452f81bd0c561cec0d541bd802e296c0ea85b1037a29520eac1b3002e296c303813914be195c41891b907b243ea0dec1b3002e296c303859f0b5223dc52b8a23282621640bdc7f702f504e6313831b2f560a542d888671446295418083be802f005c0de8a5e802f06cc1e6864f002e11ac52982a3036252f200bc017250e06ac0d981e51499005e362806703660f34327873302724a242f980170a9e154c07387b908de15f452a92971499005e00b854b21b504e63998a4f0e1206cc1e6864f08d6294c28c81391499019e0d98a5100ce297c0ea8a4f0a3a09b452941d5a4c649cc3ff86a10d3a1f245118a552bd20d2c98d41b3836610e4528843903aa293c42891b324c5075621c823514be075438483cd086e10d414c851d054d0a661e68437087208d452f851d03aa13242758a5b10964bbc52b41b383aa10e40d942958f6e504a11ac439037a07520f4c05d0ab1075621c81d514b9078e35c97ab10ca1f74bcc85b126ce29520eac3cd0c0210da0dec7b703675db4526417b8cae5ba41e2417781ea2a6208bd40b1555028e0a88543014500565528015151d02960528a80819f191c37240a799a6509cb24805d01d21562052c7252f56219c3fb80cf0b36181c21f96e90356029405340cf819e1c940ea40cf94fe1814187911710c646e4a2a8a60814f2a04313844510d21d1c07e91e70b3610ec2af8a4e814b2a0432297ab10ce1fdca0581b30b3e0e9ca3e859b227a1792034c54b00b900b613e835a802b00b40348ab90c1206f400a85670d46033c55c847b0aca530452f4069a4ce00b455b81bd019e0b9407a85992c22055463b96f0805b005406785670aca01a414080a50a4e06c4053830524ce5844b13837708b230245ba917d011a57cc0ed8789005a18e407d884103c24ab467f84f6814f06c42938116814b06f42b386a30c0201c40528609214a1c32052cb7f02b20a62038c2fd166501a600a80cf0ace01a400e846100e219cc0b182170456589c0ed4071802a01a43008567019e007435a84610aca184c11a823700e20bdc05386730486029400c852b15ce23842fa40a58ace033c00a801d0d6a118405697630ce6029431c83eb02ee595c0d680790bb905de1d6941d1a5901a600a80cf0aca149c0d8806922f6045e2898c77203901a60d88015019e1594293856702ee076c01396272c7a045c115806882ef06c400a80cf0aca149ca92821502ee0c1419441778a4e144c3c980a4815b4f049a080ba814b06f47a69731182e18240f14015819e06f40f480a502f600540568621053502b60de80a503d205ec14a852d02ee1b6400a847b0ace1a8c4ff8a0316462ae460b827505f205640cf96bb06161ddc3ba87710ef2454c3ec91b30f5e5224284832f0bde0b4c16a95d1015a5b3214dd41310b61de43a1941310b21fdc17d860303561cb4556913910f2297a14ac0a50a2606c463b9020814b05dc0f480cf2bb202946638ab318b20c140d482f906ee10120bbc01503d206f40bb817b0c060a545918cf1157218ac13a85b105ae0be40cf8338852b504c42c87f7052a06acb178ab6852b0a6ca09417b99de2acc304831882ef07a40de80cf02ee042417c88710c022dd20bbc1d5156500563fc81e9037a159c35180cf052a0b6c30496bf08f60cdc52f810925760bfc96a887110ae216c00a834b18161f643bc83b7091a05ec0bb85e5099202640cd805d19bd0cde1de938d1e2a055417b801485b707a40de938d02aa0a661f28ab8852b157c06741e9837a033c5bc81e9052a2d9414c861d034e0b6c59c88ed00c10a665bc81bd16fe326c42891b326e228da14ac1e916f2180c0de80cf052a57645bf8f1505ee21e42af8b38852b2de45be85b103d2180c2b381bd0d46033c2af8b39052a14340f885d721d10a5623d94c116fd07a65bc80cf158228dc0ea844d16fd06f60288c630c122d240678a71257621440ac91b3142e2fac2af856515d6113462e40cf819e07a400840cf837a0d4c1dd847b019e1a941a087ff0ffa200491a87d910b64be414c8491052a136419b8ab8868335040de4337860a187c93041bd88f606f42cf80cf149605641a080610a1252245c783b7175e11449c483368683200c3bd8742866f2f3c2d08bd4853311ec35341bd8532292c5d081bd0c06033c1ef8bdb06334aec14dc85b0ef21d0a14cc88103d3033c0f4805118c507a653881590d4a0bfc37341bd819e1a940de80110c1607a463182fb0e1a21448d982b314e107a602881bd819e22045ea81bd149607a4101c3df17b507a608486a50c1200ec17d8bd90e1a0b5c42b82990fba1a04bcc41bd91022f5406781bd0b322f645e0851114961e7c0848bdb05fe21c20dec88108f6033c3528a4b021212348eb9370819f2cb43058b4906a60eec48689110ab6350444091ed2f5e1ffc3fe88010b3e080c1cf87c90fb2216c1e892db0b7610d406781370e9a1e1c0de829b0ca2188c5bc81e925f62dfa0f4c6110cd5014664483192de6014462e8b4324ce10242218a6a80a3499cb7981e90c02149402884f7036205f40ae86ac83d31804933837d14da0d0435c8a2529ae21943ee90f909925e642cf886b0e920b5c18786112de6)) (q (ReplayFast.packedGroup 6 0x1074ac2815b293e452210dc6150c7a086c51a82350dca288211aca29048a08d406b424583aa28dc35c869524f6528c428421b88ae18f4ba39751099e4adc112821a846b007433c802314421cbc9398a26843741e44838a2083c7008c0f141d58e4a531451881d5043653145189395002e288451189930489086ea628a31272a005c510821b144e288c399824700ce06c400682352035091e2868245946a28942098a28846b132c512421ba4d6288c10d8235146228a40068067144a078c06b8599250508d610d806724d6288c21d8a29084a289210dd48b14624a1c0d582750a3a1c940038cd303aa13acb2483c283eb18144a18a2483c707ac28981e283d748fc3dd8a2f144a28dc35f81eb14461f4c51441eb8f3e2c5c28841e58db22fe20f1c00d16ad075651b80d70da24e4c9ba831504fe190417b8a2f04ea530c33d8a348393292400b8ab0838f4cac16c41bfa9ae317a0dec61510ee13bc29541b5978e17fc62941b386a60d3ca8e4183ab9234d20bfc00f0d0a0ac20bdc0bd0c7a17a20bbc139048e2f0a09ccb691591036e21380da826702c468940f98d1a03e2095c0190a2501a62a380688243009c07d82ce822f052c4cb40db81b61cd207ecf51052241f207ad759156d032e10d82770a9d02c62ff8bc71b562f9204bc6c900aa1bea045c0751b7d017e02f80b1092e508404b405fa12a025c29681330196421c02f81b1248d017e099908d01623e0c2968117082e4fd40458e6307520ec4b93805e8197025c09980b11f06032c7fe92472c0603f2065c097084614b406c95b70ebe552c7318f431f7a032c1d1808a8197422484980cb105616f41f49594819704cc0588f83022e3cdc09590852e4e0f3c07a4097819602c40908097092d048684990950a7e0482065d0930196019c29f90948197032c099c133212a14ec8494097822e17fc04b413383623ff4096c19f034e019a090c12d0a26003c3548092822f045c0588f8302423ef409c80d9026504e6849811703ea4252099c18b1d890486a8281178242045c849812d001e53ba08bc11700ba02c484a81170ab2580c24b412d90de144a090cfbd1ffa02c40bf8f82822f3ff40588f832a9203f60bf8fbc8163425405895b32125030e0a1943c8163251c7fe80b12ad63ef406190710302060caab8ec521020084499832d000d030e058956b018502c605880ca8187030c15c90808197424c02e806681873ff40c18fbc816350643a58cfd191d017e0988495210a425c1c98031008a045c82980cb06b21ecc3da87a50f7a02c409085870b1216bc1fe903f0186017a065c045212e421424a8131022e414c264839300620da409687bd0fde138c63285b70e82032c07e8ffc825b045c8298393006202c409085870b12168c2d383fd207e4d8c061d06d01863b1208bc39300620334103874d0e824d8c3b787bd06b2168c05840fd899207ac1da80fd27d5042e2a188aa81fb152c84940f593664fe2024c0f50a9a054402440f5875e153445540f384b257d2062c12b006601141c8899481331e9c91f926700ce02640ac8c9101e6323204cc513018a02640d88e8106160c5480240c5818a03ce04c844d00cd031604c8067191a06c40cf82fd06164e4460380cf0a2a03ca04cc09926f62c0c91f87a68133026418b80f5160d0266033937b0c0a2bdc0ac946b10a246cc50b926b15a5019e0338a9b0da209fc0bb8099152a019c54d96b11456504c42c87f72bb6167c13a831526ea47ac00391d1044215c41fc4099813206ac033937b1535019e07a817715060c3c033409981322a6c18580f502ee019c5414099a47e0fe2033d39b06a9005e0338099018a005c31481b30c0e03f455c8ab52f56219c3fb86572f5206ac2cf85a9022d03f600b81b301fa042cbd5886710c61fdc8dc81bf0aea5db42cf8a6711ee0a54512410b81fa03144428a6c81fb026453880c50132193c00b86290366181cbb680fd10b205ec5f140c580ce005c08580c514de462c53140c5802e042c0338629018a04b4555830f0d7e4a74546412d910a042a062c10b018a1b2400b81b3077204b40d58645036a219cbd5410b80ce02640d98133002d031600b809900ce0ee40d98133025a06ac062810b14fd03160d9801700ce026409983b90c525eac43388630fa21fdc8dc84030aea5db41b4859f018904ce3038ab914e2142cbb680fd154a21642cf87c92e762542085c3b924be26b40968867155627240d540fd8c0e071cbb64099802e04cc0854067802e06cc3848067060a026407e813902ee06f4b758050837b1c2409c81770c0e06f45338909153a1b3432081c9222506f6384813902ee0ee40ea4139a24204e45428a67037a21b432092ef237a00643998c7114ed06f630396a3253620c209ccfb900a103f61828067002e06cc3038a8b22422a8409c8a6c81330c140338017036602645458a6d224201843888aa081330c1400b81b301fa0ee430397ab10ce1f243fb83d3236e0264137806a81fb448407e413986a60914aef40fd954a3ee4538406780ce247a062cb0f239d019e0d983cd0c9e04e4033801921b5019e384817700ce005c0d980fd0e1205dc06287c90379031630395df03c6031455241e387721c240bb81d58c5223640dec80b23cd03161a98a7080cf1c240d983cd0c9e248c033846b02ee069c062413988d6) (q (ReplayFast.packedGroup 6 0xdca064c08b2c3a076c19e40c5acae022c14680b783622f9400c8166815b2d4c1b3409dacae022c1468059013a4ca40b3409d80b2595c045828d023206c400c8be480b306c404582eb035a039c3659657051a5ddc02c917d2c3a015404e8019015a00461f98010815b0064365835f06c6508c3558687068d027604582eb0d96016402a81ad01ce595c1469649013a45f40d886cb2cae153c1af836307d21aac30b823727f61bda04ed61d00b206c404582eb05da59240d680e70d960364b2b828d013a02e4135934b068e188419e81210b96076a04ec6cb0a9e015602a86f3098900464838b0900210166b24808b2cae0a34bbb81b100b2011a035cd0507ad016600c8ae880af011c7938058808f011c04e9375262633cc0358ad915ae52cc02b80ad016e3074217805901b21e740fd40b7813a011c0568233296601ac679931326ea015c05b8555050e085402c40b799e601ac28b40ada96601ac679931326ea0274023805715b22b5c05b8c1d2b1610ba02bc4c900ae33e402c9407139a1464275854902ca316c5e98cd523da32a202bc05700b3017c062800680af1bb4a0386f300b20bbc17985a50612055423b805708d613ac9da4057939a346c5da8b8b267a11c45ea404780ae08cc05682f3008e0eb40f0880f191e019a056ccb300af06c40238cf300d60a9a023c09d015a1bfc02380ad013a1bfc04e9375262633cca5982ef057203242a9846b00ae19f2064ccf300d60322056d375262633cc0358ad915ae52cc11982170762176c072846b289e0dfc05640e5813a52cc119821707624c4c2ed86c707860eac37d96271259032602e8518813b001c02f809d018b0c9c83f40b385f6017a056c5190cf90276a59823305de4c4c56b809d05760bbc15b82ac813b045c98994b305e60bbc3ce8ad915ae175c15d809d029e3c541758715001e02b415c96572266039c217972124a227d40dc89cd17e502b66798ad915ae52cc60e842f0362595c2a4917d15d20d841c18d08813b33cc3ce82ef05e60ae408b82bb013a457400786871fe634f204ecf15191e34f45d883ad0a222c1403340639f3a40845048187039642a202dcb2116022b2c57a92751645012e127834c806f076439f401b8a7e008c00e80130f3e1bfc2cf85c30b9a1b2c37d800f0a56006c01b81290136126c159860d1002216c17e8062806f0074009853f0d961bec007879f015a214c584401b8a7e004c36586fb001e1bfc011852b006e1c943cf80ad003a214c2e194250b9a18544db81bd0faa097400d803b03d629fa00dc6d9003604a201bc63b00ca53d200dc01b239e249a015c20d14dd006e86887cf1f22431c01b8f488027052c011801308ae44cc07280d90ce624c444485c30de2567400c80b3068a45f434282f08027052c0a781ad013a052c07280d903ea152c100804b0ce61bc401186eb0d2e1b642e18013284a5ec40608019221200ac00e80ef026a167c00c852d2196032478d813100b6071c10d8189018a07e400d421ba0ba432482281f9073657120e3c62f06e220dc76d864d032221942ce405b803214b4865948300b61c646178aeb240a0dc4138905c81df02742ae814b01ca03640fa854b0402012c339859f2f620064884819b003a008c0778add14be2fdc5c78c130c621b0c305830b18061c1c174815907761ffc0e385f1104209242c640ef813a1afc0a580e501b207d42a58201009619cc37880230dd61a5c2e194250b3e5ec406f801d01de166c5678bef270e182c433861504720d6c91a81c5053e15bc3528b3081df00640dc409d8296039406c81f50a96080402586730de2008c37586970db2170c00994252f62030403a80192212053c015801d0a5a02740dc8bf0813b027458c95cf18f9027609a86d92196032478d80ef0262027417086852ac2016c38c92050ea6125482e81f9208908060a581f50a96039406f97b105c245241ad41f58296008c0fa846901ca03642a7867301661e5c9da88ca83eb44cc0a5c1f503d100ae01581e908d2119c1c393288057052c994820105ce0a7401541f588d2119c0fe41eb835629745558a49154602bc1b883531da101360268ece83c714ec2a3854900460db427984f506e9075601080270dae162a0b2c1070aa9056e10d80d703c6059451a95d902b6288c51481d5146e28940f580611462200443497aa82cb28a40b28a3102b607d451141658436059406b421b9452075451b86b902b6288c98a88632306018451241e383aa28dc0f180d70d72056c5108a29144618cc8bf8a2483c7056c5108017146205960b281e3144d05960ad8a2914460ef40ea9797146d056e0b2806703aa28dc514815b144a144c18787570bd505960ad806914520594518863d043628d4308850d0cd62894510859f046a289c6a088810ffa28b43ec87dd0d5e19e434c80d6846b056c10d8a350a1a28840b28a31144a07545148a37004610c406b421b82ca28c40ad8019046a20bc51041658436218c8dc816484370754bd58a3682cb056c10d8a3502ca5cca10dc1d5145228dc2868a21144a5eac43191832c6258420adc15b0d6628d20adc16502b628c40ea8a370f6e5cca0adc5651452288410d806703aa28dc0ad8a352e5a16e4512415b83aa28dc51486150aca2884ac48f3f24e20c248d88727145e18d40d5869123e209f48df840f083e) (ReplayFast.packedGroup 6 0x32c20e9c0271951071e0138ce0837f009c5bf41b9804e2f4a0d6c0271545060e0138c5a819b0334911413188c611740fe412b804e04aa07ec2b92b060ac205dc31305950136013851d0a3615ac29681ad009a02ec2a28543030603f467e81b881fb009c0c1805f017657240aa84931f3a438477490d903220e6c0dc81cd2b2e3c9c07e8f51056204c49b78b0910020f6c4348623235e01c2098c13109be489469541b9aa0a2ba20c1c0bb03060004069c143016d02ee0d7805f05da06e469d9711051e2592026c027035a146c2b5804d01a606bc02f82ed037234ec58589652c0602ea0dcd3f519fa25920d7c2f7035d034e01380d3009a147465881ad004e02745ac80b708860be40a18cad00be1b2418f404d804e146c0698c010a3a32c40d68155001e12bc187819f277e21a43c08195015606e402f82ed26b6151402641b9804e146c0698c01035a067c0aa851d19620c3c9df88690f020654057878515fd06be3cc81cd0efd034e01381ad0a3a15ac0dc81af01a62d6a0d7c1b9035e146c0df886323724cec28380d68373009c0d6851b0ad6000417e819f00be40840c1c2ed0305034e069809a835f009c0d6851d0a3615ac01184eb01361a7c27f885121de0b149a394ef24f22d6a0d6c027035a15ac05888ca835b009c2b58117028650648958be4832733f408b417fabea1cc20aec42b095634f20a6c0b709da4cda046c08d05da011a0a5c66f2c9504b6883872a819f103c0d740618362014609685252049009e9338601004e187c1828720809f08243ac817e804f013c3008c890126009c06b82f90362052c1828ff8804f32240a6814b0c0206c401387a709a20792027c04f029a32240ad404f9516014452d804f156e009c53e860100ce29b40ae80610ffa47941308aa90d9a033c29191c0819f11042044051809e033c55b404f8c02013c033403dac3a057c07d899c804f5bcc64486010326120c01e802700ce056c0a68ab7009f013c54540279912052c30081b10326120c013861f01261b5c0ea81270bea048c2639333255a55d43b581012a821d8c67f917b05da3c5466988272cc208ec31c83ef2039013e18282ef00a2013cb0841938326584201ec6a90079064e30f961d02be0c1404682390476084c4ba4189825a4092089c1470225061609691a4812f0b4404b41658a2203aa0a9c10902f9053636c86010f4e1b641448601034e05343aa92ad203618042cc8050829b069c30081b105ae3fc20a5c6010259050683f82b91a1504a622b90352f0a269a08cc0192049044e365876c819715542a782430bee054406540c182860302075c1b1025a4082073c15925325222071d6570116177a041c895204901ae39493bf193e04745fe4045aba60ac201cc60502250026327960a800b001402280090072534c0f487a7160a0784035851480f72d0402f404b9dee06147414045801206dc00282f305de19cc121800f2a920ac4acc85e3095247e400786851e2a046424192a3148a03aa01cc005001219cc9a386e90dea1fc2004c2f3001200e407b93ff124a1f6c0af4039801200e40028045160a07a4a69804a808b00140f494d30a250026a6296732ce2534c002804503d200249a3807b0a4e159428b407b960a1e9a004c009056101161588045001e072c2f182b91a790116158800f276a1a12004c2b9039634f2002c12900f6531407380090cc2199c3ca82ef05e6011415882b9010600141e140838a4a34f2022c0f70b7d002607394c500f604a4659808305de0bcc00482a52c51002665982b9051215ec0a0867d00be001caf9832b0ec2406c78b8f6f1ca6081c1cf8045019a0022041c0e719660ec433180dd02960a94659828900be001c029832b063a3c5c759900b05723dbc3d687650eba020c72980e30231020e06380828297198c06e80e7196608741d894c500f60ad4ac182bf071a11a42948d3c81cf039c89980b50561037691380dd0d6205ea0a0c46908ce0462002c0050a4901fe206898880f74dd403d846508b611a4a69852706ad01eea69807b0dae0cfc1bd829d00fe143c22a972a827b23bc179407b80e601ec00782ef05e6050409e81190dae074c1588193039a171c989413d80f601cc09e814185de0ae40a082b0826b580c0488937097d04a6094929502520ac40a982b5042a0af2094c14d026a0af4a258075029a04a41d78119196504f608c8cfe825304a416041358d9608fa094c2190979046616e82df00fd005e14e834305522acc00b8a4a81a30c2c0d5409f84ca03440d5408f813e023a08bd419113d03be1ba9636813b053c04e40e580261bfa06cce3b0526395a064ce770362006473c40c5aa1e096c30a86f8816f0464b2b808b051a0274b2481b1016e41f400c907e816f02dc00381b1018a006402382ed0375031657482ed064242a2060c6d70595010608482d71e61006e9338119035a595c045828d013a592406280c90a2e06c404e965701160a34062801b09d6559c2cb8ae8803703140d680e701b206c4b2b809d2c921bfc2a7917d0082090c01185c3070a006a020c09d2c921b2c06295d70c2e022cb0e81db035a595c14680c9036224d4429896d01ce1bfc0aa86d901b2030429690e104660bb4a6882c9273e01042498d230e32571409e81371e5d032636580e701921aac30c868701ca3ca437d40e5ac3a)))) (q (q (ReplayFast.packedGroup 6 0x53c02c403f807e01ac62e806b14d607cc07581a1018d03ae035817c807f03ac01f828500d629aa075c09b00d701ac0d3852d036203ac41a902481ab1a7c020870f10b61d1c0d3853509ae14dc42e8749066a0ccc10280d5029901ae0358109023600fc34f8041276646ea035c10900d6046c01f93a718cd030605787cd01823b9a084c1f30211047e02081590e861dc43bd91b310ba1f8208dc06b007e320c655811b16f215843a1932f04bd046e01f8cab00d6320c2b0803f00821a7c07383ff19ad01ae08d806b1956046c035803f00824dfc42d877900be2acc3a1830116f101ae01f93a702120c3c020869f0e1e2144877806a82371b74084c067007e323410c81b10082067c0b4967116be042478894ef223a06d201fc21d007e091c0d880eb106a4ae201fc11b0dae00fc204815703e61a3c0f08477023e535a0abc11b0dba00fc106840903c2110c10e403f823613ac9a3821d009a0f0c27586c9007d047e4319183045d046e0e981f908fa087408d81e103e6091c94284cb0305046e187811b02aa07e4b86881b03d607c413f411b82364dac0f0411b83a6055c0f681f9023e218c8c182d9077606e41db811b0c86179208fc11f275e07e20abc1d303f2047c0e3872910c6460c23e822e8237046c0fa411f8e4a076208dc63303f21b041878b3510d21e0443287d904b64e340f580af2ce608741068443033e10240ca81970d96055c08d81830212233c123811f03ba0b34994809d03be3c4c9e7821f80325c4208fc0af0c661b041878b3510ce454cadf8255049a0dac1b7821f04e609c408f422f83a613e410e41ed82b2087207fc0fb01fe0b1c3b195a6820b095c8a483d5086501fe1d8975d00fe104420a81ed07f50266275851b078500d62c78f168003000436293a080034d3c36287370c8e17cc32489b9033a08bc253800109620bbc2fa936b036200d435580992c7a33f40828b05282a08da117c6c50c9247acb1e82ce827b1b5c2aa813d03d108ae22b851b0aa9006e02684eb00360f0a108c49312de09e20ecd38d03b1082e17b82ee83ff072c02340db81b60972047c9652ad6023a0c8d0ab1dd606447d040a38362150c05141d983c20c340f541d580820f820e8c22105e503060cd810680271bd4009401b813a030400d41cf808211d418341b791b606ce048815f01f6020a0d4c6d7102e120c07d81d50d1e12b200fc6cb003d010e187885d0e92216c3a388510efa43bc42b87d90d3e01040d383032f564e148f38333066a135c269872b01aa081433f827b2d5a1e6c02185aa829b11d44048537073605343c1869f26fe4c5c19d8857088e1f643eb8ccb0ea2010eb048043032d05a67fb965a818f06c4063414d90062174252413d894e12b209bc04100bd01be037813d03a20842094c16917b1010617e812907b20bec0ad9671061259cc0aa83ff029a010454586b9026d0536b3883092ce605541ff880d029a214497d8aa1276e2a920a6d671061259cc0aa91b3090e4dbc53841378e564cfc4319791150904a617e82fb02b6003c17b86cb05c21fc437d41278916407207cc00f268e1b2c07c822e8247181430181ac8233185413e8876821f0864075410b8c36075c8b740d78626192c12486e52ce2166c06b860d257621448d982b318d1041610586bd03b502060408d0a80cb185403285e90251037e95182f4808b082417d815b05ee037c002828319a2011206fc20905f6056c17b83ff05de037c07ac3130355037e55980f504de2adc104862b1a6101de348827d136e489c5eb404180762a3a005c023001607a201dc0df2842324c020803b009a1b242759347007f02dc0a6965700e600fa01dc1d905fa026c9bf885d0e925084649804103361b2c03b803b016e02746558143105a02ec58040778d96003c9a384c50a9201dc1bc8be48083076404d82fd195e4ec402f88570fb20104636887306022d6a020c1d901360bf465794211926017c36b8041060201345ad812324f1010604d804d0a920754a1c810516b60274020410583b20bf4180805e81bf037c0cf81192041037e64981a9018f086481040a9824e0b2a03bd5d300ee446c08580a38a92439a024cfd71f42062c775403388562b541348266804b2f9444f80df01520094ac282ab049608ac11280071fa63d4477490370066031c0ff82890092028c8708137021e1d3c584878d06ca159c0e740a3913e3d441258be5045640dc1448225000e07fcac28ee9018e00cc06f80a9004a0aac11896892182028c1d781b70766436463790e90b0215a46258bc5020a06ca051c89f0496028c873404987160d7c8608397072a0122144c2890526027483e4049a1b2012487040bf823a02fa02dc6fb07561bda013c02700b500ae013802a8393009c0e4428f804e20ca143c0270ad5098e013826284ff009c2734071804e01c20b6c02702d909de01382a684db009c971426b804e31ea132c0271d01098601388b284b7009c4f74259804e2afa127c027156909260138c84848f009c6624245804e2a32121c02714fd08fe0138a6e8477009c5554239804e297211ac027149108760138ab08437009c45b4219804e144a106c02716ed08260138ab8840f009c58f4201804e33c20fec027164507ee0138ce883f3009c64041f5804e306a0f5c027163907960138c2283c3009c67741d9804e) (ReplayFast.packedGroup 6 0x2e431088f1085617fcb7f9617094217d40b68d3880c700bc0138313000a018c227806900d60f0c0408193161501ae05a8279004a0bb402b4063804e0c4c00280632cfe02dc13c80730286273407182570daa190c05f861b059a17a4050842a80c700bc013800507864f04030d0250db60bb403d402f800200bc0304037956e553c104402f830a00bc20a86e502c900be00281850126019c0d8802f2c3a00dc0958b052ad6282201bc02705da0c4c00285ff039600da017c005030a024c03381b105e60864582802f094e05f43898c5280730bb42ff81fe804f001417a8063004e08f401c81b100d605fc95840398072009c11e82f500da023436b811d0a3604841ae815e811b01b403182f5011a0a1c04889650bfe3fcc07b9710812300e4013823d00c60bd4002911d01f64e7c67e80951fe605dc0ed824c811b01b403182f5011a559c1318552811b020c036c027047a018c002967f011602dc0a1963d141d01ae0d8806c8073001417782f5004e00e4031806b033e18d411e815505ee0234b3f808b0ada283c16382cb03821adc9c3947110c609bc13a877302f209a2046c3110afd01ae11e80df00d601b402688da80db024c46d4039804e018c002803900d6067c185900a80d71b5cb3f80b7024a0b2a01cc027000201ac0f2830b007101ae013806300020014185803918422fdc59c82d7103a2d143d54039847a037c0578ece804f009c0318005007200ec0318027050a00e417782f7000a0c3c57e8351157500ee12c8443040d00e6078806300720a1400283a103e20bbc17b8421089619d40468196807307c403182f502aa0bbc17b800101e21084026826b030e067c1879301025a21a4137878123425d2a013c0630002001401d802700d600e40df820105ae067c812967f20fd00e6031800100760bbc17b800507421c3c42891b305ea055450b885b0ef200e459c874317d500e6031800100760bbc17b800507421c3c42891b304be215c3ee81f100722d4406b8c7d05ae1aecb5586e3027e167c13e40398c96157c17782f7000a0e84031800100761c3c42d877903e20bd40aa81a9086a04fc0368039025101b65b9874318ad01ae56081fd023e2baa013c2ef00c610840268001030e00ec17a815505ee0014013806b03e2157c03681bf03f6080410182d70d365aac3f682b280db0e8430286e701ce166a035c1fd16422bd405480ea804f0bbc0318421009a00040c3808d03c2065c013406380da018c03380c30032000417a800501225ddcb3f85430a8a595c04580cb0c4259140af806b01fe157c29540cba2fa565c065409180320d22036c06300ce030c00c82f50002001404895b100da14acae4813c80db018c03380c305ea3fcc07d80f7012256c42ff801922fa1c4c310806d0a86595c065c35f0021023617a8ff3003258740be806f0e260232061c2f5000a032cb3f80fd01860b1c07981ba81fb032c002967f03221fd40dd40cb91b606cc17a408d8bf605f42ff800521da097413882372bf20832037c24d03da037a031c00105ea14b40d881b70a5a06c417a82ef0a4a149c031824d005e01bc07d8ff302560d22037c12b12ca04d45824063812a107c07d8964809f053c05c80ca808b0c0417796732c3a013a002c301000a0114023ccd12c92052415840458602001404581b12cae0ffc02b80190a8a01140be8272808b022cb2b815718e50016002804702560112023c005060259cc17781cb008e04ac69e4047857250641584005800a439a022c30105de59cc04680471e2a01bc9e780fd1a79001618081611e2a001402f82ef06120ffcb398045000e06bc0ba40459e2a001402f800104de08c40ed8d430356048c022862b235e219c3fb865910da1f7caa6806284b705f40bd80dd04b5090623e85ed0e3505beb2e81aa807318942d4803880972b9412089d302de012a120d05315b61954680415182a202da0c3c527009a14aa05ecd211e5501b68108f9d030e42a201fcd0b0032314c64c8023007e0adca7d824100da02f2115c2d70f461f7414b868121f1029e11e810d0c9e029a01fc22b007d01fe327807e803f007c01f4013802600fa005c00b007d042e327810a80ef01dc01f406580ca00fa08cc119007d09f61e5803e84f7193c29c42798c9e599a071c64f01c509ce686803e8197032c01f4005800a00fa072c0e5007d037606e803e83c7078c01f40ef81de00fa0bdc17b007d06f60de803e84e35e7c01f41c98c9e0722134c35b007d099e157803e805b00b401f401d803a00fa011c023007d04fe09f803e84b726dc01f412f825e00fa12bc64f2d31058e0b1803e84ab256c01f424d88a200fa125d23f007d092633c803e848f0b8c01f42318c9e45b2036c06d007d08be424803e843b42f401f420daece00fa0fcd749007d07d6327910483db1a4401f41eba21200fa0f0c565007d077e932803e83b7193c66941d98c9e509a0e9d035007d071e732803e837321dc01f41a79caa00fa0cbd1f1007d06562e1803e830718f401f417d8c2a00fa0b4c27d007d055e32785e0829f115c01f414d850200fa08dc66b007d0426339803e81531a6c34a825880030c549bd9671033a02a436881ab0002024c39c40eb8c0a039a063d61d03b502a69ca823d03e60c549b581b1254608641a4405b8a9a016a037c30100dd01ae36b80a880b3)) (q (ReplayFast.packedGroup 6 0x90412240218002005c10497ab10ce1fdc00283ff02460c4c0d58a1b2cb9005e09b8301002e04dc01082ed00060064184804102b6504c42e8749271a06ac13a978b000e066c11380db19c9008600a8001009229c434f973310ba1d240208017000a0bd401081ab01a209d4bc580a7000e066cab395f512c9008600a8001000a01240108a710d3e5ccc36582f5108e077442c882103e22ab431286c3042245e421e859f154a297c4a8861b0afa157c0564021802a00040248a80802f00540008067014a0124033800103aa29c200ac015000a1b2408784eb002e192c28d8099007e000c01e854b0042205a00bc0170002181409b802f151e29c44a18a5e807f13ac364851b0132153c045965700b62c4c0d240158356001401f80f9009621743a48001000a005c00a830b0d56010409b8275012e0cc2025c001002e1814a2a8a70807f005c01f802f00bd00fe02080178002043c00282092f56218c8c184eb014e06ac122823f2d7e4dba005c5410a8a0064002800b007e09bc2a2801712fa0bb41914017800a04c401c800100321514b01803f04de012c00b81451411012e044820f0f3a0bb404f40178686005c0e48049805e04da01fc0050a82151400c803f001707cc005403fac0615042a28019000e03a40ec8313069100e601d82ed0a8200149a3854500760ddc01c403bac06151401d941912c900ee0ce804d00760224227852a8077151410f403985da014a01bc037003255242ac403780321dfa012c03705da5874002803900760094002801905da0c24119873f00f2085410b81110272054437f403b803201340449597039a4fdc2ff8cfd01c24ed402585f90ab100e600280370002061c00c82ed22fa5874372855f089e20142139423039a33f401c96050446042c1b14039abde57e4025815100b21bfa012c019061200e4114803b004a04e201dc2ed06ed00e617696610446084c002803700320c248be8025027212d45058111020a07a403f86fe806f0bb40f9818703c200140be8249064900ce0b480e504aa255a018c6cb059a02ec050402f852a0c040ad402d829a031c0e84029822e06d2007c00f1f163f140c58ed2801f23342448ef71d06062c7804003801e000c0a194192cae022c1468167030a003c01480030286592417a80071c1e13240168005003a09da016c27501e9000e0018fd71f42063485540038092003c2ff8dab02ce003c04580c521ce3f5c00785ff019202140148df51b562504001818500d2001c83f82050062436c1cd80cc8053438c051800f830a0f0c00781270fc602e40c28069001e194c016802f2c9610ac56a8029074a0e02017c185001e03b4081818f005a041c9c68061051d00b60178184801f15cc0c2800f005a00be2758004805b00b40c280690aa500b6007818502e20012007cd0b001e061400282f50aaa01740f1964b0bfa008449989cc801f003c2ff818500d2489c58a815b05ea033c2f982f3005a0ae41168227017a2484196907a805b06140348c04801f06140178553005e003c5de8d0b005a592a007c00f02263012017cd0b030a0174007814b0586094a016d38d11a5009e0d0815280130bb4180817d000a03742ff806f0bf600240bd95f500ea099c0638268801305a401681f904ce4522002c001001200140d885270311001601c80050002009c189800900660bb4951830902aa00bc01b8187007e1fac01d82ff050a2aea01fc039000a00040138313001200cc176830902aa00bc0c390e729de02e47a9806102e659fc0a88e7920fe0fac14890c3165d00e6013803305da017a01bc07100bd00be0d5802f026e0822017c15b005e093c5458a5b0082070a017d38510c646e42968037007208e4017933880731ae49c288690f02218c8c188650fba02bc3e68199027620641cf80390166091201cc3bd26de174416c84df08fe1da201bc635073900ce00480270626000400282f305ee00e40ad81ab006617fc6678f4324de001c0f48175099209a40b18109038a167c01b938510ca00fc52d869b045500fe01f824f1516462c523403f8d3622b201bcab70412292c30681e6806700040048039004e0c4c0d5800502b60bcc17b8309009e14ac01980af00c62adc01b82d71d8253ec89982b9007d018e0008039004e0c4c0d580050612002417982f702b600cc0578ea300c6093c0e18a8a80c70b5c2998ec105722782019ca5f006608e2027ceeb1fae02bc0c08a5f0a66296a01cc009004e0c4c0008005030e00e402780b702860122027c0050002009c18980090072061c329911d0db500e62ff8f43022a22d2019d38110c646e40ad82f7267100be0208238802309e402b4009805e009c1898001000a00cc28d8019002200e4310844f100a44e40278c7304f2076c00484fd03d1013e07181f500fa07a201cc309007240840cf815b035600dc9c288632372504c12182450e4608d201cc279000e05d4012c0b7029201cc01293f705da2ba2008c03302fa093401c802f029e060cb2b80ef03c2071c39e81490a860f1c00c88f3002100e6019817d0e2600bc0a781830032146c08d81e9076613f40a38a08806700bc019824d03c2013a019c0270626018c0d5803304f20432019c02f004e0f0c873806900d600e4b0e917d1a7a057407d803280d700bc1e1800521ce4f04034802700c6056c6858141028e) (q (ReplayFast.packedGroup 5 0xda005c00305de002c1bb80608017000c3d040098012000c3d08004800f0bcc001c005001a002ca64800b001a000c36582ed108e06c400380030362236c041827b0dc20c8a006c00d0026150c9a3809d2bae1b2c3e180d329a20bb4080800b0dfe00c437d86ab059a02dc03981f30a8a0064b2b808b030e0ff40078bf503de164c058838e801f02742a28543003a096c0de8853001e0894736809b026630543df81591c89004e006800b00060bb42b68301013a5342006c00b0d96003400182ed0786559c02a94d0801b002c00682f5007607a49da95670b0a05aa006c01905da00a2005c7450016013400182ed0035002e3a2800983620864014902129de00340138f50800f002446d4001800e0014000800b04960822005c00b000e09140028001002609340f0841b046a08bc11d86bf0c5a45fc11f40138002001c12280050472004c01194570485004e8d3800b800e09140038001000a07ac104800b0046007412182350d8211f492d87ff1002208443493870356087408c859f032a08e441b823a8017001c13291a4800f004c0d880070e4a002c02840138002002c002801d02fa001c3928077035600541888183029e091c0e3812f049a09240dc81d3034e077c27a825b008a0f1c1b0802d002601940f4815b2a7e00640a48143113200ac176800e802b001c0d5831100161c94295801500061b040aa92a31342030452840158016001c539859b2316293a005c00700820004002802300ce002c04d804326fd002e003800b00ce0c3c0e7400b8002008c0024007800e03e4002400780020014125800502b61a840208001000e008c00e8a811496183438688570fb2007c5388aa506a61ec4986859f09920392003c067000201dc0688a8f01aa29c2000c0150002005c1218209000a1b04187800704da082c85586cb05ea002c42390a30042167c32a89a5025a09ec0cd808f03d1008600a8001002e082400382432f560bd400286cb10ce1fdc410830f0c4e42b4108823b0b8207c4091816e800f0054000801704125eac43387f722a60c3c002862706261b2c0d58275000e09e4010965d0bce048c12886ab0c2e02ac34b802e8043005400b8313035609d40038279000a1b2c01a8123004206b201ac6ab0c36075c30b86970df200be9da8c5280430054000801704125eac43387f7048600840ad831303565ba400286cb04ea001c0ed868b04f20c3c36086270e0a098410d855b0d4a00bc17b8221044a04b415080d91382068c043892b224500be00b80150002082400282432f562194010815b0d960c4c0d58275000e076c34582790d821c1402f82f302aa072c9cf80350516) (ReplayFast.packedGroup 1 0x4002800900063c54005808b2cae001c02b80112c4e011c66881f701a600ca003c00b000e002400182ef0a864d1c012400b800e0024001800b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34584 : (runProg 6 (evenMask 217) (s34584,get4 s34584 0) p34584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u85 := (R u117 (R u93 (R u86 Z1058 86) 93) 117)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have good : Claims4 f s34584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7454,(R u1 Z4 1)⟩,⟨(R u4 Z984 4),Z4730,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z5730 u109 109),Z1984,Z1984⟩,⟨Z2753,(R (R Z6650 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z175,(R Z3984 u78 78),(R (R Z7740 u64 64) u128 128),Z175⟩,⟨(R u86 Z1221 86),(R Z4875 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2123 121),Z5812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6893,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4298,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R Z5291 u109 109),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R Z2294 u106 106),Z5982,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3104 u128 128),(R Z7064 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4604,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1813,(R Z5653 u106 106),Z1813,Z1813⟩,⟨Z2609,(R (R Z6290 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3465,(R Z7254 u47 47),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u86 Z1113 86),(R Z4787 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2020,Z5751,Z2020,Z2020⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6716,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4026 u78 78),(R Z7784 u47 47),(R Z251 u22 22)⟩,⟨Z1326,(R Z4891 u78 78),Z1326,Z1326⟩,⟨Z2219,(R Z5829 u109 109),Z2219,Z2219⟩,⟨(R u57 Z2953 57),(R Z6929 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4488,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1611 32),Z5311,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2444,Z6050,Z2444,Z2444⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7091 u46 46),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4634 u109 109),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1848 68),(R Z5671 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6350,Z2667,Z2667⟩,⟨Z3560,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R (R Z7604 u64 64) u128 128),Z88⟩,⟨Z1132,(R Z4842 u78 78),Z1132,Z1132⟩,⟨Z2046,(R Z5769 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2843 117),Z6773,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,(R Z4048 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),Z334⟩,⟨(R u91 Z1384 91),Z5207,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2238,Z5846,Z2238,Z2238⟩,⟨(R u57 Z3011 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4538,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1694 65),(R Z5376 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z6134,Z2485,Z2485⟩,⟨Z3325,Z7145,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),Z4673,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),Z5692,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2694,Z6442,Z2694,Z2694⟩,⟨Z3649,(R Z7367 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3881,(R Z7675 u47 47),(R u68 Z159 68)⟩,⟨Z1174,(R (R Z4859 u78 78) u106 106),Z1174,Z1174⟩,⟨Z2070,(R Z5787 u106 106),Z2070,Z2070⟩,⟨Z2895,(R Z6845 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),Z4246,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u91 Z1424 91),(R Z5270 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2265,Z5864,Z2265,Z2265⟩,⟨(R Z3073 u64 64),(R Z7027 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z653,(R Z4572 u106 106),Z653,Z653⟩,⟨Z1761,Z5400,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6218 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z7190,Z3413,Z3413⟩⟩,⟨⟨Z940,Z4701,Z940,Z940⟩,⟨Z1963,(R Z5710 u106 106),Z1963,Z1963⟩,⟨Z2718,Z6526,Z2718,Z2718⟩,⟨Z3713,Z7424,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7459,(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R Z4772 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),Z5736,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2758 53),Z6666,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4005 u78 78),(R (R Z7758 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1288,(R (R Z4879 u78 78) u109 109),Z1288,Z1288⟩,⟨Z2151,(R Z5817 u109 109),Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z6901,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1553,Z5297,Z1553,Z1553⟩,⟨(R Z2320 u46 46),Z6002,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3158,Z7072,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z713 15),Z4610,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1817,Z5658,Z1817,Z1817⟩,⟨Z2623,Z6306,Z2623,Z2623⟩,⟨Z3491,(R (R Z7264 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7495,(R u65 Z32 65)⟩,⟨(R u86 Z1118 86),(R (R Z4791 u78 78) u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2024,(R Z5757 u106 106),Z2024,Z2024⟩,⟨(R u53 Z2809 53),(R Z6727 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4032 u78 78),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1330,(R Z4895 u78 78),Z1330,Z1330⟩,⟨Z2223,(R Z5833 u109 109),Z2223,Z2223⟩,⟨(R u121 Z2973 121),Z6937,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4496,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1618 32),Z5354,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2452 u79 79),Z6078,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3233 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4644 u109 109),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1857 68),Z5676,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,Z6366,Z2671,Z2671⟩,⟨Z3615,Z7301,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3862,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1141,(R Z4847 u78 78),Z1141,Z1141⟩,⟨Z2055,(R Z5773 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2847 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4213 u106 106),(R Z7820 u47 47),(R u4 Z341 4)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5255,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2242,Z5850,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z7003,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4548,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1706,(R Z5381 u106 106),Z1706,Z1706⟩,⟨Z2493,(R Z6154 u46 46),Z2493,Z2493⟩,⟨Z3339,(R Z7159 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R Z885 u22 22),Z4679,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1913 117),Z5697,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2700,Z6462,Z2700,Z2700⟩,⟨Z3675,(R Z7385 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1178 u85 85),(R (R Z4863 u78 78) u106 106),(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨Z2076,(R Z5793 u109 109),Z2076,Z2076⟩,⟨Z2904,Z6854,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),Z4266,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1436,(R Z5275 u106 106),Z1436,Z1436⟩,⟨Z2273,Z5868,Z2273,Z2273⟩,⟨Z3086,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z658,(R Z4578 u106 106),Z658,Z658⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨Z2576,Z6234,Z2576,Z2576⟩,⟨Z3422,Z7197,Z3422,Z3422⟩⟩,⟨⟨(R u91 Z952 91),Z4706,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1967,(R Z5715 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2728 53),(R Z6554 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,Z7434,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R (R Z7473 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z4776 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,Z5741,Z2008,Z2008⟩,⟨(R u117 Z2781 117),Z6682,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4011 u78 78) u106 106),(R Z7764 u46 46),(R u65 Z212 65)⟩,⟨Z1300,(R Z4883 u78 78),Z1300,Z1300⟩,⟨(R Z2161 u46 46),(R Z5821 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u125 125),Z6910,(R (R u121 (R Z2945 u89 89) 121) u125 125),(R (R u121 (R Z2945 u89 89) 121) u125 125)⟩⟩,⟨⟨(R Z487 u78 78),Z4311,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u15 Z1573 15),Z5302,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6018 u47 47),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7078 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4616,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1827 4),(R Z5663 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z6319,Z2639,Z2639⟩,⟨Z3500,(R Z7279 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R Z7535 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1122 86),(R Z4795 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2028,(R (R Z5761 u106 106) u109 109),Z2028,Z2028⟩,⟨(R u53 Z2819 53),Z6740,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z311,(R Z4040 u78 78),(R Z7799 u46 46),Z311⟩,⟨(R Z1337 u89 89),(R Z4899 u78 78),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨Z2228,(R Z5837 u109 109),Z2228,Z2228⟩,⟨(R u121 Z2979 121),(R Z6943 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4501,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5364,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6094,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3256,(R (R Z7127 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4652,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1863 68),(R Z5680 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6394,Z2677,Z2677⟩,⟨Z3619,(R (R Z7306 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R Z7649 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,(R (R Z4851 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2059,(R Z5779 u106 106),Z2059,Z2059⟩,⟨Z2865,(R Z6790 u47 47),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z351 4),Z4234,(R Z7833 u46 46),(R u4 Z351 4)⟩,⟨Z1394,(R Z5260 u109 109),Z1394,Z1394⟩,⟨Z2248,Z5856,Z2248,Z2248⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7009,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4557 u106 106) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1726,Z5389,Z1726,Z1726⟩,⟨Z2502,Z6170,Z2502,Z2502⟩,⟨Z3353,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u86 Z895 86),Z4683,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1945 u46 46),Z5702,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2707,(R Z6482 u47 47),Z2707,Z2707⟩,⟨Z3684,(R (R Z7392 u46 46) u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3934 u106 106),(R (R Z7696 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u32 Z1187 32),(R (R Z4867 u78 78) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,⟨(R Z2909 u128 128),(R Z6865 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4275 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z5282,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2278,Z5872,Z2278,Z2278⟩,⟨Z3093,Z7038,Z3093,Z3093⟩⟩,⟨⟨Z666,(R Z4584 u106 106),Z666,Z666⟩,⟨Z1782,Z5409,Z1782,Z1782⟩,⟨Z2584,Z6250,Z2584,Z2584⟩,⟨Z3451,(R Z7212 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u91 Z961 91),Z4714,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1971,Z5720,Z1971,Z1971⟩,⟨(R u53 Z2736 53),(R Z6590 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3726,(R (R Z7443 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7480 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z4780 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2013,Z5747,Z2013,Z2013⟩,⟨(R u117 Z2785 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R (R Z4017 u78 78) u109 109),(R (R Z7775 u64 64) u128 128),Z228⟩,⟨Z1311,(R Z4887 u78 78),Z1311,Z1311⟩,⟨(R Z2212 u47 47),(R Z5825 u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2949 57),Z6917,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4473 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1597 91),Z5306,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6034,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3204,Z7082,Z3204,Z3204⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4625 u109 109),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1834 4),(R Z5667 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R Z6334 u46 46),Z2660,Z2660⟩,⟨Z3546,(R (R Z7286 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3831,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 (R Z1126 u85 85) 86),(R Z4838 u78 78),(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨Z2033,(R (R Z5765 u106 106) u109 109),Z2033,Z2033⟩,⟨(R u117 Z2833 117),(R Z6745 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4044 u78 78),(R Z7805 u47 47),(R Z329 u79 79)⟩,⟨(R u91 Z1373 91),(R Z4903 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2234,Z5841,Z2234,Z2234⟩,⟨(R u57 Z3000 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4512,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5372,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6114,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7137,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z811,Z4666,Z811,Z811⟩,⟨(R u53 Z1874 53),(R Z5685 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2690,Z6410,Z2690,Z2690⟩,⟨Z3637,(R Z7349 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,Z7661,(R u4 Z153 4)⟩,⟨Z1161,(R Z4855 u78 78),Z1161,Z1161⟩,⟨Z2065,(R Z5783 u106 106),Z2065,Z2065⟩,⟨(R Z2881 u64 64),(R Z6825 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4241,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u32 Z1412 32),Z5265,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2256,Z5860,Z2256,Z2256⟩,⟨Z3052,(R Z7018 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z603 15),(R Z4565 u106 106),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1736,(R Z5395 u109 109),Z1736,Z1736⟩,⟨(R Z2506 u128 128),Z6186,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩,⟨⟨(R u86 Z908 86),Z4690,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1954,Z5706,Z1954,Z1954⟩,⟨Z2714,Z6506,Z2714,Z2714⟩,⟨Z3696,Z7402,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3971,(R (R Z7726 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),(R Z4871 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2086 57),Z5808,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4292,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1512 32),(R Z5286 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2290 u106 106),Z5966,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3100 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4588 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1796,Z5414,Z1796,Z1796⟩,⟨Z2602,Z6274,Z2602,Z2602⟩,⟨Z3456,(R (R Z7237 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z976 4),Z4722,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1975,(R Z5725 u109 109),Z1975,Z1975⟩,⟨(R u117 Z2742 117),Z6630,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,(R Z7450 u47 47),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z7455,(R u1 Z8 1)⟩,⟨(R u4 Z986 4),Z4731,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),(R Z5731 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),Z6654,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3986 u78 78),(R Z7744 u46 46),(R u1 Z176 1)⟩,⟨(R u86 Z1224 86),(R (R Z4876 u78 78) u109 109),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2125 121),Z5813,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z6897 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,Z4303,Z440,Z440⟩,⟨(R u93 Z1533 93),Z5294,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5986,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7065 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4606,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1814,Z5654,Z1814,Z1814⟩,⟨Z2610,Z6294,Z2610,Z2610⟩,⟨Z3467,(R (R Z7256 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3791,(R Z7486 u47 47),(R u65 Z29 65)⟩,⟨(R u86 Z1114 86),(R Z4788 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2021,Z5752,Z2021,Z2021⟩,⟨Z2806,Z6722,Z2806,Z2806⟩⟩,⟨⟨(R Z254 u22 22),(R Z4028 u78 78),(R (R Z7786 u64 64) u128 128),(R Z254 u22 22)⟩,⟨Z1327,(R Z4892 u78 78),Z1327,Z1327⟩,⟨Z2220,(R Z5830 u109 109),Z2220,Z2220⟩,⟨(R u57 Z2954 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z523,Z4489,Z523,Z523⟩,⟨(R u32 Z1612 32),Z5312,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6054,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3209 u125 125),Z7093,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4637 u109 109),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1851 68),(R Z5672 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z6354,Z2668,Z2668⟩,⟨Z3566,(R (R Z7292 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3859,(R (R Z7611 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R Z4843 u78 78),Z1134,Z1134⟩,⟨Z2050,(R Z5770 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2844 117),Z6774,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u91 Z1386 91),(R Z5248 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,Z5847,Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z6995,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4542,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1698 65),(R Z5378 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6142,Z2487,Z2487⟩,⟨Z3331,(R Z7148 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R Z859 u85 85) u89 89),Z4674,(R (R Z859 u85 85) u89 89),(R (R Z859 u85 85) u89 89)⟩,⟨(R u117 Z1903 117),Z5693,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2697,(R (R Z6446 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3651,(R (R Z7369 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R (R Z7677 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1175,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1175,Z1175⟩,⟨Z2071,(R Z5788 u106 106),Z2071,Z2071⟩,⟨Z2897,(R (R Z6847 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z373 68),Z4248,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u91 Z1429 91),(R Z5271 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2266,Z5865,Z2266,Z2266⟩,⟨(R Z3074 u64 64),(R Z7028 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z654,(R Z4573 u106 106),Z654,Z654⟩,⟨(R Z1762 u106 106),Z5401,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6222 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,Z7191,Z3415,Z3415⟩⟩,⟨⟨(R Z941 u27 27),Z4702,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1964,(R Z5711 u106 106),Z1964,Z1964⟩,⟨(R u53 Z2721 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3715,(R Z7430 u46 46),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R (R Z7460 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z4773 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2004,Z5737,Z2004,Z2004⟩,⟨(R u53 Z2759 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4008 u78 78),(R Z7760 u47 47),(R u65 Z202 65)⟩,⟨Z1294,(R (R Z4880 u78 78) u109 109),Z1294,Z1294⟩,⟨(R Z2157 u46 46),(R Z5818 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2936 121),Z6902,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z461,Z4308,Z461,Z461⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5299,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R Z2321 u47 47),Z6006,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7074,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4612,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1818,Z5659,Z1818,Z1818⟩,⟨Z2634,Z6310,Z2634,Z2634⟩,⟨Z3493,(R Z7268 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7508 u46 46),(R u65 Z33 65)⟩,⟨(R u86 Z1119 86),(R Z4792 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2025,(R Z5758 u106 106),Z2025,Z2025⟩,⟨(R u53 Z2810 53),(R Z6728 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z4033 u78 78),(R (R (R Z7795 u47 47) u64 64) u128 128),Z281⟩,⟨Z1334,(R Z4896 u78 78),Z1334,Z1334⟩,⟨Z2224,(R Z5834 u109 109),Z2224,Z2224⟩,⟨(R u121 Z2974 121),Z6938,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4497,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1620 32),Z5356,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6082,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7114 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4646 u109 109),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1859 68),Z5677,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,Z6370,Z2672,Z2672⟩,⟨Z3616,Z7302,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3863,(R Z7639 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R Z4848 u78 78),Z1146,Z1146⟩,⟨Z2056,(R Z5775 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2848 117),Z6787,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4214 u106 106),(R Z7824 u47 47),(R u4 Z345 4)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5257,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2243,Z5851,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7005 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4551,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨Z2495,(R Z6158 u47 47),Z2495,Z2495⟩,⟨Z3341,(R Z7160 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R Z887 u22 22),Z4680,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1919 u109 109),Z5699,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2701,Z6466,Z2701,Z2701⟩,⟨Z3677,(R (R Z7387 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R (R Z7687 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1179 u85 85),(R (R Z4864 u78 78) u106 106),(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨Z2077,(R Z5794 u109 109),Z2077,Z2077⟩,⟨(R Z2906 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z384,Z4270,(R (R (R Z7852 u47 47) u64 64) u128 128),Z384⟩,⟨(R Z1446 u96 96),(R Z5276 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨Z3087,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z660,(R Z4579 u106 106),Z660,Z660⟩,⟨Z1770,Z5405,Z1770,Z1770⟩,⟨Z2580,Z6238,Z2580,Z2580⟩,⟨Z3427,(R Z7198 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u91 Z954 91),Z4707,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1968,(R Z5716 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z6562,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3721,Z7436,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7475 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z4777 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,Z5742,Z2010,Z2010⟩,⟨(R u117 Z2782 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4012 u78 78) u106 106),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1302,(R Z4884 u78 78),Z1302,Z1302⟩,⟨Z2189,(R Z5822 u109 109),Z2189,Z2189⟩,⟨Z2946,(R Z6913 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4312,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5303,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6022,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3183 u46 46),(R Z7079 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4619,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1828 4),(R (R Z5664 u106 106) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,Z6322,Z2646,Z2646⟩,⟨Z3505,(R Z7280 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 (R Z1123 u85 85) 86),(R Z4796 u78 78),(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨Z2029,(R (R Z5762 u106 106) u109 109),Z2029,Z2029⟩,⟨(R u53 Z2820 53),Z6742,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z317,(R Z4041 u78 78),(R Z7800 u47 47),Z317⟩,⟨(R Z1338 u89 89),(R Z4900 u78 78),(R Z1338 u89 89),(R Z1338 u89 89)⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4502,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5366,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z6098 u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3257,(R Z7133 u46 46),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4653,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1864 68),(R Z5682 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,(R (R Z6398 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3620,(R (R Z7319 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,(R (R Z7651 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1154,(R Z4852 u78 78),Z1154,Z1154⟩,⟨Z2061,(R Z5780 u106 106),Z2061,Z2061⟩,⟨Z2871,(R (R Z6792 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z352 4),Z4237,(R Z7834 u47 47),(R u4 Z352 4)⟩,⟨(R u32 Z1405 32),Z5261,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2253,Z5857,Z2253,Z2253⟩,⟨(R u121 Z3039 121),(R Z7012 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4560 u106 106) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1729,(R Z5390 u109 109),Z1729,Z1729⟩,⟨(R Z2503 u128 128),Z6174,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3355,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z899,Z4685,Z899,Z899⟩,⟨(R Z1948 u46 46),Z5703,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2709,Z6486,Z2709,Z2709⟩,⟨Z3686,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3955,(R Z7701 u46 46),(R u68 Z168 68)⟩,⟨(R u32 Z1190 32),(R (R Z4868 u78 78) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2081,Z5801,Z2081,Z2081⟩,⟨(R Z2910 u128 128),(R Z6870 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4286,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u93 (R (R Z1498 u85 85) u89 89) 93) u125 125),Z5283,(R (R u93 (R (R Z1498 u85 85) u89 89) 93) u125 125),(R (R u93 (R (R Z1498 u85 85) u89 89) 93) u125 125)⟩,⟨Z2285,Z5954,Z2285,Z2285⟩,⟨Z3094,Z7042,Z3094,Z3094⟩⟩,⟨⟨Z669,(R Z4585 u106 106),Z669,Z669⟩,⟨Z1787,Z5411,Z1787,Z1787⟩,⟨Z2585,Z6254,Z2585,Z2585⟩,⟨Z3452,Z7220,Z3452,Z3452⟩⟩,⟨⟨Z966,Z4718,Z966,Z966⟩,⟨Z1972,Z5721,Z1972,Z1972⟩,⟨(R u117 Z2737 117),Z6594,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3727,Z7445,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R (R Z7482 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4781 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2014,Z5748,Z2014,Z2014⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6702 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z243,(R (R Z4020 u78 78) u109 109),(R Z7779 u47 47),Z243⟩,⟨Z1313,(R Z4888 u78 78),Z1313,Z1313⟩,⟨(R Z2215 u47 47),(R Z5826 u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2950 57),Z6920,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,(R Z4475 u106 106),Z493,Z493⟩,⟨(R u32 Z1607 32),Z5307,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2432,Z6038,Z2432,Z2432⟩,⟨(R (R Z3205 u125 125) u128 128),Z7086,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z758,(R Z4628 u109 109),Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z5668 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,(R Z6338 u47 47),Z2661,Z2661⟩,⟨Z3547,(R (R Z7287 u46 46) u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 (R Z1127 u85 85) 86),(R (R Z4839 u78 78) u106 106),(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨Z2038,(R (R Z5766 u106 106) u109 109),Z2038,Z2038⟩,⟨(R u117 Z2834 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z330,(R Z4045 u78 78),(R (R Z7807 u64 64) u128 128),Z330⟩,⟨(R u91 Z1374 91),(R Z5200 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2235,Z5842,Z2235,Z2235⟩,⟨(R u57 Z3001 57),Z6976,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4516 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),(R Z5373 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z6122,Z2481,Z2481⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7141 u46 46),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4668,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R Z5686 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2691,Z6414,Z2691,Z2691⟩,⟨Z3641,(R (R Z7352 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R (R Z7666 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1163,(R Z4856 u78 78),Z1163,Z1163⟩,⟨Z2066,(R Z5784 u106 106),Z2066,Z2066⟩,⟨(R Z2883 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4242,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u32 Z1413 32),Z5266,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2258,Z5861,Z2258,Z2258⟩,⟨Z3060,(R Z7019 u47 47),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z612 15),(R Z4566 u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1744,(R Z5396 u109 109),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6206,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩,⟨⟨Z914,Z4692,Z914,Z914⟩,⟨Z1957,Z5707,Z1957,Z1957⟩,⟨Z2715,Z6510,Z2715,Z2715⟩,⟨Z3707,(R Z7407 u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3981 u78 78),(R (R Z7727 u46 46) u47 47),(R u68 Z172 68)⟩,⟨(R Z1205 u22 22),(R Z4872 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z6884,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4293,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1513 32),(R Z5288 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2291 u106 106),Z5970,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3101 u128 128),Z7053,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4596,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1799,Z5415,Z1799,Z1799⟩,⟨Z2606,(R Z6278 u46 46),Z2606,Z2606⟩,⟨Z3458,(R Z7245 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u4 Z978 4),Z4723,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1976,(R Z5727 u109 109),Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z6634,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3735,Z7451,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7457 u46 46),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z4732,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2000,Z5732,Z2000,Z2000⟩,⟨(R u53 Z2755 53),(R Z6658 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3988 u78 78),(R (R Z7747 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1233 u96 96),(R (R Z4877 u78 78) u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5814,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2930 121),(R Z6898 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z453,Z4304,Z453,Z453⟩,⟨(R u93 (R u86 Z1535 86) 93),Z5295,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5990,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7067 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4608,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1815,(R Z5655 u109 109),Z1815,Z1815⟩,⟨Z2611,Z6298,Z2611,Z2611⟩,⟨Z3488,(R Z7261 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u86 Z1116 86),(R (R Z4789 u78 78) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2022,(R (R Z5753 u106 106) u109 109),Z2022,Z2022⟩,⟨(R u53 Z2807 53),Z6723,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4029 u78 78),(R (R Z7790 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1328,(R Z4893 u78 78),Z1328,Z1328⟩,⟨Z2221,(R Z5831 u109 109),Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z6932,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4490,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1614 32),Z5352,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6074,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3211,(R (R Z7094 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4641 u109 109),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u68 Z1853 68),Z5674,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z6358,Z2669,Z2669⟩,⟨Z3613,Z7295,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3860,(R Z7615 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R Z4845 u78 78),Z1135,Z1135⟩,⟨Z2052,(R Z5771 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R Z6775 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4206,(R (R Z7817 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u91 Z1387 91),Z5249,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2240,Z5848,Z2240,Z2240⟩,⟨(R u121 Z3026 121),(R (R Z7000 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4545,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),(R Z5379 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6146,Z2489,Z2489⟩,⟨Z3335,(R (R Z7151 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨(R u117 Z1907 117),Z5694,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2698,Z6450,Z2698,Z2698⟩,⟨Z3671,(R Z7373 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R (R Z7681 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1176 u85 85),(R (R Z4861 u78 78) u106 106),(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z2072,(R Z5789 u109 109),Z2072,Z2072⟩,⟨Z2898,Z6848,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z377 68),Z4250,(R (R Z7848 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u91 Z1430 91),(R Z5273 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2267,Z5866,Z2267,Z2267⟩,⟨(R Z3075 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z655,(R Z4574 u106 106),Z655,Z655⟩,⟨(R Z1763 u106 106),Z5402,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6226,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,Z7193,Z3417,Z3417⟩⟩,⟨⟨(R Z942 u27 27),Z4704,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1965,(R Z5713 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2724 53),Z6546,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3716,(R Z7431 u47 47),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R (R Z7467 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R (R Z4774 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2005,Z5738,Z2005,Z2005⟩,⟨(R u53 Z2761 53),(R Z6674 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4009 u78 78) u106 106),(R (R Z7762 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1296,(R (R Z4881 u78 78) u109 109),Z1296,Z1296⟩,⟨(R Z2159 u46 46),(R Z5819 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2937 121),Z6905,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z462,Z4309,Z462,Z462⟩,⟨(R u32 Z1562 32),Z5300,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2388,Z6010,Z2388,Z2388⟩,⟨(R Z3180 u64 64),Z7076,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4613,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1822 4),Z5661,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6314,Z2635,Z2635⟩,⟨Z3495,(R Z7269 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R (R Z7511 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u86 Z1120 86),(R Z4793 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2026,(R Z5759 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2817 53),Z6733,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4034 u78 78),(R (R Z7796 u64 64) u128 128),(R u15 Z289 15)⟩,⟨(R Z1335 u89 89),(R Z4897 u78 78),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2225,(R Z5835 u109 109),Z2225,Z2225⟩,⟨(R u121 Z2976 121),Z6940,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4498,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1623 32),Z5362,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2454,(R Z6086 u46 46),Z2454,Z2454⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4647 u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1860 68),Z5678,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,Z6378,Z2674,Z2674⟩,⟨Z3617,(R Z7303 u46 46),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R Z7640 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1150,(R (R Z4849 u78 78) u106 106),Z1150,Z1150⟩,⟨Z2057,(R Z5777 u106 106),Z2057,Z2057⟩,⟨Z2857,Z6788,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z346 4),Z4218,(R (R Z7826 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5258 u106 106),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2245,Z5852,Z2245,Z2245⟩,⟨(R u121 Z3036 121),(R Z7006 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4552,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1720,Z5387,Z1720,Z1720⟩,⟨Z2498,Z6162,Z2498,Z2498⟩,⟨Z3351,(R (R Z7167 u46 46) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R Z889 u22 22),Z4681,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨Z2703,Z6470,Z2703,Z2703⟩,⟨Z3680,(R Z7388 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3894 u78 78),(R Z7693 u46 46),(R u68 Z165 68)⟩,⟨(R Z1181 u85 85),(R (R Z4865 u78 78) u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2078,(R Z5795 u109 109),Z2078,Z2078⟩,⟨(R Z2907 u128 128),(R Z6859 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z387,(R Z4273 u106 106),Z387,Z387⟩,⟨(R u93 Z1476 93),Z5278,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2275,Z5870,Z2275,Z2275⟩,⟨Z3088,(R (R Z7036 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z663,(R Z4581 u106 106),Z663,Z663⟩,⟨Z1771,Z5407,Z1771,Z1771⟩,⟨Z2581,Z6242,Z2581,Z2581⟩,⟨Z3430,(R Z7199 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z956,Z4708,Z956,Z956⟩,⟨Z1969,Z5718,Z1969,Z1969⟩,⟨(R u53 Z2731 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3722,(R Z7440 u46 46),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7476 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z4778 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2011,Z5744,Z2011,Z2011⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6690 u46 46) u47 47),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4013 u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1305,(R Z4885 u78 78),Z1305,Z1305⟩,⟨Z2198,(R Z5823 u109 109),Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R Z6914 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4470,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5304,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6026 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3201,Z7080,Z3201,Z3201⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4620,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1831 4),(R Z5665 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6326,Z2649,Z2649⟩,⟨Z3538,(R (R Z7282 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R (R Z7545 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 (R Z1124 u85 85) 86),(R Z4797 u78 78),(R u86 (R Z1124 u85 85) 86),(R u86 (R Z1124 u85 85) 86)⟩,⟨Z2030,(R (R Z5763 u106 106) u109 109),Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6743,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z323,(R Z4042 u78 78),(R (R Z7802 u64 64) u128 128),Z323⟩,⟨(R Z1339 u89 89),(R Z4901 u78 78),(R Z1339 u89 89),(R Z1339 u89 89)⟩,⟨Z2232,Z5839,Z2232,Z2232⟩,⟨(R Z2998 u106 106),(R (R Z6958 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z560 4),Z4505,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5370,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6106,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7134 u47 47),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4656,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1865,(R Z5683 u109 109),Z1865,Z1865⟩,⟨Z2680,Z6402,Z2680,Z2680⟩,⟨Z3632,(R Z7340 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,(R (R Z7659 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1155,(R Z4853 u78 78),Z1155,Z1155⟩,⟨Z2062,(R Z5781 u106 106),Z2062,Z2062⟩,⟨Z2878,Z6797,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),Z4238,(R (R Z7836 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u32 Z1406 32),Z5262,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2254,Z5858,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7013 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z599,(R Z4562 u106 106),Z599,Z599⟩,⟨Z1734,(R Z5393 u109 109),Z1734,Z1734⟩,⟨(R Z2504 u128 128),Z6178,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3357,(R (R Z7172 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u86 Z901 86),Z4686,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1949 u46 46),Z5704,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2710,(R (R Z6490 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3690,(R Z7395 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3966,(R (R Z7704 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),(R Z4869 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2082,Z5802,Z2082,Z2082⟩,⟨(R Z2911 u128 128),(R (R Z6878 u46 46) u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 (R (R Z1499 u85 85) u89 89) 93) u125 125),Z5284,(R (R u93 (R (R Z1499 u85 85) u89 89) 93) u125 125),(R (R u93 (R (R Z1499 u85 85) u89 89) 93) u125 125)⟩,⟨Z2287,Z5958,Z2287,Z2287⟩,⟨Z3098,Z7048,Z3098,Z3098⟩⟩,⟨⟨(R Z674 u46 46),(R Z4586 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1789,Z5412,Z1789,Z1789⟩,⟨Z2600,Z6266,Z2600,Z2600⟩,⟨Z3454,(R Z7224 u47 47),Z3454,Z3454⟩⟩,⟨⟨Z970,Z4719,Z970,Z970⟩,⟨Z1973,Z5723,Z1973,Z1973⟩,⟨(R u117 Z2738 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3729,Z7447,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R (R Z7483 u46 46) u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4782 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u117 Z2787 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4024 u78 78),(R (R Z7781 u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1314,(R Z4889 u78 78),Z1314,Z1314⟩,⟨Z2216,(R Z5827 u109 109),Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z6923,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4484 u109 109),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u32 Z1608 32),Z5308,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2433,Z6042,Z2433,Z2433⟩,⟨(R (R Z3206 u125 125) u128 128),Z7087,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4629 u109 109),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1837 4),(R Z5669 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z6342,Z2665,Z2665⟩,⟨Z3550,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R Z4840 u78 78),Z1129,Z1129⟩,⟨Z2040,(R (R Z5767 u106 106) u109 109),Z2040,Z2040⟩,⟨(R u117 Z2835 117),(R Z6760 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4046 u78 78),(R Z7809 u47 47),(R Z332 u79 79)⟩,⟨(R u91 Z1375 91),Z5205,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2236,Z5843,Z2236,Z2236⟩,⟨(R u57 Z3002 57),(R Z6979 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4528,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R (R Z5374 u106 106) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,Z6126,Z2482,Z2482⟩,⟨(R Z3263 u125 125),Z7143,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),Z4671,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1885 53),Z5687,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2692,Z6422,Z2692,Z2692⟩,⟨Z3642,(R (R Z7361 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R Z7670 u47 47),(R u4 Z156 4)⟩,⟨Z1165,(R Z4857 u78 78),Z1165,Z1165⟩,⟨Z2067,(R Z5785 u106 106),Z2067,Z2067⟩,⟨Z2891,(R (R Z6838 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z367 68),Z4243,(R (R Z7842 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u91 Z1422 91),Z5267,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2263,Z5862,Z2263,Z2263⟩,⟨Z3062,(R (R Z7021 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u15 Z614 15),(R Z4569 u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1750,Z5398,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6210,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R Z7184 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z917,Z4696,Z917,Z917⟩,⟨Z1959,(R Z5708 u106 106),Z1959,Z1959⟩,⟨Z2716,Z6514,Z2716,Z2716⟩,⟨Z3710,(R (R Z7410 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3982 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u86 Z1212 86),(R Z4873 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6885,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4294,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1516 32),(R Z5289 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2292 u106 106),Z5974,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3102,Z7062,Z3102,Z3102⟩⟩,⟨⟨(R Z678 u46 46),Z4597,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1802,Z5416,Z1802,Z1802⟩,⟨Z2607,(R Z6282 u47 47),Z2607,Z2607⟩,⟨Z3460,(R (R Z7247 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u4 Z980 4),Z4726,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,(R Z5728 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R Z6642 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3737,(R (R Z7452 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R Z7458 u47 47),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4768 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),Z5734,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2756 53),(R Z6662 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4004 u78 78),(R (R Z7753 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z4878 u78 78) u109 109),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z2138,Z5816,Z2138,Z2138⟩,⟨(R u121 Z2932 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z456,Z4305,Z456,Z456⟩,⟨(R u86 Z1544 86),Z5296,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5994,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7071,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4609,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1816,Z5657,Z1816,Z1816⟩,⟨Z2613,Z6302,Z2613,Z2613⟩,⟨Z3489,(R Z7262 u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R (R Z7488 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u86 Z1117 86),(R Z4790 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2023,(R Z5754 u106 106),Z2023,Z2023⟩,⟨(R u53 Z2808 53),Z6725,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4030 u78 78),(R (R Z7791 u46 46) u47 47),(R u86 Z270 86)⟩,⟨Z1329,(R Z4894 u78 78),Z1329,Z1329⟩,⟨Z2222,(R Z5832 u109 109),Z2222,Z2222⟩,⟨(R u57 Z2956 57),Z6934,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4493,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1617 32),(R Z5353 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6077,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7096,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4642 u109 109),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1854 68),Z5675,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z6362,Z2670,Z2670⟩,⟨Z3614,Z7298,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R Z7620 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R Z4846 u78 78),Z1137,Z1137⟩,⟨Z2053,(R Z5772 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2846 117),(R Z6776 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4210,(R Z7819 u46 46),(R u4 Z340 4)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5254,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2241,Z5849,Z2241,Z2241⟩,⟨(R u121 Z3027 121),Z7001,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4546,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1703 65),(R Z5380 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6150,Z2491,Z2491⟩,⟨Z3337,(R Z7155 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z879,Z4677,Z879,Z879⟩,⟨(R u117 Z1909 117),Z5695,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2699,Z6454,Z2699,Z2699⟩,⟨Z3674,(R Z7384 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1177 u85 85),(R (R Z4862 u78 78) u106 106),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2073,(R Z5792 u109 109),Z2073,Z2073⟩,⟨Z2901,(R Z6852 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z378 68),Z4252,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1435,(R Z5274 u106 106),Z1435,Z1435⟩,⟨Z2268,Z5867,Z2268,Z2268⟩,⟨(R Z3078 u64 64),(R (R Z7031 u46 46) u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z657,(R Z4577 u106 106),Z657,Z657⟩,⟨(R Z1764 u106 106),Z5403,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,(R (R Z6230 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3418,Z7196,Z3418,Z3418⟩⟩,⟨⟨(R u91 Z948 91),Z4705,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1966,(R Z5714 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2725 53),Z6550,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3718,(R (R Z7433 u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7468,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z4775 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,Z5740,Z2007,Z2007⟩,⟨(R u117 Z2780 117),(R Z6678 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4010 u78 78) u106 106),(R (R Z7763 u46 46) u47 47),(R u65 Z208 65)⟩,⟨Z1299,(R (R Z4882 u78 78) u109 109),Z1299,Z1299⟩,⟨Z2160,(R Z5820 u109 109),Z2160,Z2160⟩,⟨(R u121 Z2942 121),Z6908,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z464,Z4310,Z464,Z464⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5301,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6014 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7077,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4614,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1825 4),Z5662,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2637,Z6318,Z2637,Z2637⟩,⟨Z3498,(R Z7275 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3826,(R Z7518 u46 46),Z35⟩,⟨(R u86 Z1121 86),(R Z4794 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2027,(R Z5760 u106 106),Z2027,Z2027⟩,⟨(R u53 Z2818 53),Z6734,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4037 u78 78),Z7797,(R u15 Z301 15)⟩,⟨(R Z1336 u89 89),(R Z4898 u78 78),(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨Z2226,(R Z5836 u109 109),Z2226,Z2226⟩,⟨(R u121 Z2977 121),(R Z6942 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4499,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1627 32),(R Z5363 u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2472,(R Z6090 u47 47),Z2472,Z2472⟩,⟨(R Z3237 u47 47),(R Z7124 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4648 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1862 68),Z5679,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R Z6386 u46 46),Z2675,Z2675⟩,⟨Z3618,(R Z7304 u47 47),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R (R Z7642 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R Z4850 u78 78),Z1151,Z1151⟩,⟨Z2058,(R Z5778 u106 106),Z2058,Z2058⟩,⟨Z2859,(R Z6789 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),Z4230,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5259,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2246,Z5855,Z2246,Z2246⟩,⟨(R u121 Z3037 121),(R (R Z7008 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4553 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨(R Z2501 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3352,(R Z7168 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R Z890 u22 22),Z4682,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨Z2706,Z6474,Z2706,Z2706⟩,⟨Z3683,(R (R Z7391 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3926,(R Z7694 u47 47),(R u68 Z166 68)⟩,⟨Z1182,(R (R Z4866 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2079,Z5797,Z2079,Z2079⟩,⟨Z2908,(R (R Z6862 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R Z4274 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 (R (R Z1495 u85 85) u89 89) 93) u125 125),Z5281,(R (R u93 (R (R Z1495 u85 85) u89 89) 93) u125 125),(R (R u93 (R (R Z1495 u85 85) u89 89) 93) u125 125)⟩,⟨Z2276,Z5871,Z2276,Z2276⟩,⟨Z3092,Z7037,Z3092,Z3092⟩⟩,⟨⟨Z664,(R Z4582 u106 106),Z664,Z664⟩,⟨Z1776,Z5408,Z1776,Z1776⟩,⟨Z2582,Z6246,Z2582,Z2582⟩,⟨Z3433,(R (R Z7201 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z958 91),Z4713,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1970,Z5719,Z1970,Z1970⟩,⟨(R u53 Z2735 53),Z6578,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,(R Z7441 u47 47),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R (R Z7478 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4779 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2012,Z5746,Z2012,Z2012⟩,⟨(R u117 Z2784 117),(R Z6694 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z225 u85 85),(R Z4016 u78 78),(R (R Z7768 u64 64) u128 128),(R Z225 u85 85)⟩,⟨Z1310,(R Z4886 u78 78),Z1310,Z1310⟩,⟨(R Z2210 u47 47),(R Z5824 u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4472,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u93 Z1594 93),Z5305,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6030,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3203,(R (R Z7081 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4624 u109 109),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1833 4),(R Z5666 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z6330,Z2658,Z2658⟩,⟨Z3540,(R Z7283 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 (R Z1125 u85 85) 86),(R Z4798 u78 78),(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨Z2032,(R (R Z5764 u106 106) u109 109),Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R Z6744 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4043 u78 78),(R Z7804 u46 46),(R Z328 u79 79)⟩,⟨(R u91 Z1372 91),(R Z4902 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2233,Z5840,Z2233,Z2233⟩,⟨Z2999,(R Z6968 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),Z4506,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5371,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6110,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4658,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1871,(R Z5684 u109 109),Z1871,Z1871⟩,⟨Z2681,Z6406,Z2681,Z2681⟩,⟨Z3633,(R (R Z7342 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,Z7660,(R u4 Z152 4)⟩,⟨Z1160,(R Z4854 u78 78),Z1160,Z1160⟩,⟨Z2064,(R Z5782 u106 106),Z2064,Z2064⟩,⟨(R Z2880 u64 64),(R (R Z6805 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4239,(R (R Z7837 u46 46) u47 47),(R u68 Z361 68)⟩,⟨(R u32 Z1407 32),Z5264,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2255,Z5859,Z2255,Z2255⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z601 15),(R Z4564 u106 106),(R u15 Z601 15),(R u15 Z601 15)⟩,⟨Z1735,(R Z5394 u109 109),Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z6182,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩,⟨⟨(R u86 Z903 86),Z4689,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1952,Z5705,Z1952,Z1952⟩,⟨Z2713,Z6494,Z2713,Z2713⟩,⟨Z3691,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3967,(R (R Z7711 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u32 Z1200 32),(R Z4870 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2083,Z5806,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,(R Z5285 u109 109),Z1500,Z1500⟩,⟨(R Z2289 u106 106),Z5962,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3099 u128 128),(R Z7049 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4587 u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1790,Z5413,Z1790,Z1790⟩,⟨Z2601,Z6270,Z2601,Z2601⟩,⟨Z3455,(R Z7235 u47 47),Z3455,Z3455⟩⟩,⟨⟨(R u4 Z973 4),Z4721,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1974,Z5724,Z1974,Z1974⟩,⟨(R u117 Z2740 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3732,(R Z7449 u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R Z7484 u46 46),(R u65 Z27 65)⟩,⟨(R u53 Z1036 53),(R Z4783 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2018,Z5750,Z2018,Z2018⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6710 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z250,(R Z4025 u78 78),(R Z7783 u46 46),Z250⟩,⟨Z1325,(R Z4890 u78 78),Z1325,Z1325⟩,⟨Z2217,(R Z5828 u109 109),Z2217,Z2217⟩,⟨(R u57 Z2952 57),(R Z6928 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4486,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u32 Z1609 32),Z5310,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2435,Z6043,Z2435,Z2435⟩,⟨(R (R Z3207 u125 125) u128 128),Z7088,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4632 u109 109),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u4 Z1838 4),(R Z5670 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R (R Z6346 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3555,(R Z7290 u47 47),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R (R Z7596 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1131,(R (R Z4841 u78 78) u109 109),Z1131,Z1131⟩,⟨Z2044,(R Z5768 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R Z6761 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4047 u78 78),(R (R Z7812 u46 46) u47 47),(R Z333 u79 79)⟩,⟨(R u91 Z1377 91),Z5206,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2237,Z5845,Z2237,Z2237⟩,⟨(R u57 Z3010 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z569,Z4529,Z569,Z569⟩,⟨(R u65 Z1692 65),(R Z5375 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,Z6130,Z2484,Z2484⟩,⟨Z3317,(R (R Z7144 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z819 1),Z4672,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1891 53),Z5691,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2693,Z6426,Z2693,Z2693⟩,⟨Z3644,(R Z7366 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R (R Z7672 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1172,(R Z4858 u78 78),Z1172,Z1172⟩,⟨Z2068,(R Z5786 u106 106),Z2068,Z2068⟩,⟨Z2892,(R Z6844 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),Z4245,(R (R Z7843 u46 46) u47 47),(R u68 Z371 68)⟩,⟨(R u91 Z1423 91),(R (R Z5269 u106 106) u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2264,Z5863,Z2264,Z2264⟩,⟨Z3072,(R Z7023 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4570 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1760 u106 106),Z5399,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6214,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,(R (R Z7187 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z938 u27 27),Z4698,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1961,(R (R Z5709 u106 106) u109 109),Z1961,Z1961⟩,⟨Z2717,(R Z6518 u46 46),Z2717,Z2717⟩,⟨Z3712,(R (R Z7422 u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3983 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1218,(R Z4874 u78 78),Z1218,Z1218⟩,⟨(R u57 Z2102 57),Z5811,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z6886,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4296,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1519,(R Z5290 u109 109),Z1519,Z1519⟩,⟨Z2293,Z5978,Z2293,Z2293⟩,⟨(R Z3103 u128 128),Z7063,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4600,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1808,Z5417,Z1808,Z1808⟩,⟨Z2608,Z6286,Z2608,Z2608⟩,⟨Z3462,Z7251,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z982 4),Z4729,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1981,(R Z5729 u109 109),Z1981,Z1981⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u125 125),Z6646,(R (R u117 (R Z2752 u85 85) 117) u125 125),(R (R u117 (R Z2752 u85 85) 117) u125 125)⟩,⟨Z3738,Z7453,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34584 ok34584)
