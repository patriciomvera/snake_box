import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s32892 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 11342766243) (lf 819749696624312364) (lf 11342766243) (lf 11342766243)) (node (lf 15638077641) (lf 1035947767908532314) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 1153030365653811212) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 9060515845) (lf 1812045835) (lf 1812045835)) (node (lf 11879637135) (lf 837768493180338228) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092016033906830) (lf 1022421578413490188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419117745) (lf 1153043560733065242) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147925139) (lf 100063611633671) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 927841586850152502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967257) (lf 1022418280818081818) (lf 8120967257) (lf 8120967257)) (node (lf 2056411) (lf 1153035866164822072) (lf 2056411) (lf 2056411))) (node (node (lf 990879889287708812) (lf 1144034161180262490) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564855) (lf 9371981919621785370682) (lf 1564855) (lf 1564855)) (node (lf 12986944728738332016672) (lf 140749837393976) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 918828888426643500) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 9372026973210245202010) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194605) (lf 1153030365788028942) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988683) (lf 94566926254124) (lf 11610988683) (lf 11610988683)) (node (lf 7583703085) (lf 8486430114392524308532) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595529) (lf 1022408384407977998) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056439) (lf 1153043561135718432) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 1035930177937129530) (lf 3825410071) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 1144014369366769718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1022431475360464928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106334) (lf 1153040265016705092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819062935) (lf 126450683117573) (lf 12819062935) (lf 12819062935)) (node (lf 4765294659) (lf 981896877006602316) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 1022439174357893188) (lf 65427989127239) (lf 65427989127239)) (lf 3227943))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 1417387) (lf 981879284820557868) (lf 1417387) (lf 1417387)) (node (lf 121510062301381) (lf 138546787582048) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 8117396136133673811988) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 819754097288069172) (lf 3288473615) (lf 3288473615)) (node (lf 12550856883) (lf 1035926877187637300) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1022405086275698708) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 1153025969352065062) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 112159112495180) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 8855355991966666555450) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353243) (lf 1044959919126413348) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 1153043565162250332) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 126452897874022) (lf 6509830169) (lf 6509830169)) (node (lf 112163609419908) (lf 9371981929517390020684) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129454243913) (lf 140752723771472) (lf 62129454243913) (lf 62129454243913)) (lf 3490115))) (node (node (node (lf 1253511) (lf 3473785) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 9372026947921477763116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 61029271347279) (lf 1135033558257041510) (lf 61029271347279) (lf 61029271347279)) (node (lf 62129454063665) (lf 1153029266813255702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 1135006071070359604) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 837769592691966006) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577716441) (lf 1022405086409916438) (lf 16577716441) (lf 16577716441)) (node (lf 2023655) (lf 1153029268558086192) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 113258758340686) (lf 12550627475) (lf 12550627475)) (node (lf 8389091381) (lf 981886981401952314) (lf 8389091381) (lf 8389091381)) (node (lf 1827023) (lf 1022435874480783408) (lf 1827023) (lf 1827023)) (lf 3162383)) (node (node (lf 55528894341157) (lf 1144052852743716988) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1035941170838798414) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110232232) (lf 1152999579327774732) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359)))) (node (node (node (node (lf 286727) (lf 3473755) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 9371765739143089799212) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 1144034160576036954) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 1153042460281896972) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 810742499986800684) (lf 10403029131) (lf 10403029131)) (node (lf 12819194023) (lf 9297996781644673400884) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434573) (lf 1130517865075179532) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107209818288) (lf 8117360113933724549152) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256632912558071889926) (lf 1144014369970962486) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957927) (lf 981884781036519478) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564262040) (lf 1130517866014703642) (lf 14564262040) (lf 14564262040)) (node (lf 9445872513900345131228) (lf 1153043562746331192) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017686156) (lf 126450683084805) (lf 120957017686156) (lf 120957017686156)) (node (lf 516153) (lf 1135009369001230394) (lf 516153) (lf 516153)) (node (lf 811075) (lf 1022431477373730878) (lf 811075) (lf 811075)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 9371864818334892130348) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162629) (lf 126450683117664) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 1153043559927758862) (lf 8389501005) (lf 8389501005))) (node (node (lf 7527046280383705464964) (lf 1035922479140667397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 981883681256456244) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118984) (lf 1022424877082640398) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056419) (lf 7231952429390097743908) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 8120639543) (lf 9371981917422762115126) (lf 8120639543) (lf 8120639543)) (node (lf 6510321755) (lf 1044959918857977888) (lf 6510321755) (lf 6510321755)) (node (lf 9408965512754617893054) (lf 1153040265150922822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841499) (lf 131950455947364) (lf 14966841499) (lf 14966841499)) (node (lf 14161584323) (lf 1035940071327137868) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522869))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 1400995) (lf 1035922479141093420) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 126451891093604) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 1153030366190682132) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 927840484519739399) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 8855473082258443518004) (lf 12550824083) (lf 12550824083)) (node (lf 6241853509) (lf 1022418280415428628) (lf 6241853509) (lf 6241853509)) (node (lf 958517) (lf 8560262118987189125158) (lf 958517) (lf 958517))) (node (node (lf 1270046982567772170) (lf 1144026463994478597) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3959840795) (lf 8043708259921224646714) (lf 3959840795) (lf 3959840795)) (node (lf 53332690034767) (lf 1022421580158320678) (lf 53332690034767) (lf 53332690034767)) (lf 3178761)) (node (node (lf 1319057) (lf 131950321795184) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 1135019264605880396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1022439175700070488) (lf 62129454227529) (lf 62129454227529)) (lf 3162439))) (node (node (node (lf 1253509) (lf 3375485) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 6863008549512073887796) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1144046255204139120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 1153042460952985622) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1543675923) (lf 837769595309211702) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 9297996782744185028662) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967005335) (lf 1022418280549646358) (lf 14967005335) (lf 14967005335)) (node (lf 66527500640313) (lf 8560262124484747264048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 1144027564110495822) (lf 14698373275) (lf 14698373275)) (node (lf 1024045) (lf 1035930175722487866) (lf 1024045) (lf 1024045)) (node (lf 53332690051153) (lf 140754334122032) (lf 53332690051153) (lf 53332690051153)) (lf 3326223)) (node (node (lf 99517413499043) (lf 7527082324569524437036) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 1144027563506303054) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1153006176397639692) (lf 909421) (lf 909421)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 837764095133827116) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1135026961187111002) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 1153006176531857422) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 837764097616855084) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780697633505422) (lf 918833286473154612) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750395921) (lf 1044959917515800588) (lf 53331750395921) (lf 53331750395921)) (node (lf 958547) (lf 1153022670414479392) (lf 958547) (lf 958547))) (node (node (lf 1253527) (lf 981886982408585274) (lf 1253527) (lf 1253527)) (node (lf 101717107859607) (lf 100062269800502) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 140754333941786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703836) (lf 1153035866567475262) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14966595739) (lf 8926462048) (lf 14966595739) (lf 14966595739)) (node (lf 4228325409) (lf 8855365009061525962828) (lf 4228325409) (lf 4228325409)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (lf 3359011))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 8486430109994477797420) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 139646433263712) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 1153006176934510612) (lf 16175177933) (lf 16175177933))) (node (node (lf 1216014781417381894) (lf 1080958477629521964) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 3691421747) (lf 9298140896832749518900) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 1022435872199081998) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 1153030367264423972) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 981896878013235276) (lf 10268893333) (lf 10268893333)) (node (lf 94300641405253634983526424) (lf 1135007169977974838) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389369947) (lf 1022413883442593828) (lf 8389369947) (lf 8389369947)) (node (lf 17249059068) (lf 8117540284307098763344) (lf 17249059068) (lf 17249059068))) (node (node (lf 14966841487) (lf 138547391594596) (lf 14966841487) (lf 14966841487)) (node (lf 1613893) (lf 1144026463994642508) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 140752723689542) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178809))) (node (node (node (lf 204817) (lf 3391859) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1144008871808598060) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1135039055815114852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 1153043560330412052) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 98964972765236) (lf 9731956877) (lf 9731956877)) (node (lf 3557187605) (lf 9298239976024551850036) (lf 3557187605) (lf 3557187605)) (node (lf 12544308438262711205956) (lf 1022431474555158548) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8121147495) (lf 7231952435987167510576) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269907) (lf 981897977524863054) (lf 1269907) (lf 1269907)) (node (lf 1126004372998078618) (lf 8855364999165921312826) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1576312652513886286) (lf 1022435873809694758) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3293449)) (node (node (lf 11208532131) (lf 1144046255673950320) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 8855419053356566134862) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 1044959922884509788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293511))) (node (node (node (lf 1384593) (lf 3473789) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 819754094939258932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1022398488668962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419363537) (lf 1153018271965249562) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 100064618610742) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 918834386253217846) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16577519767) (lf 1130517865746268182) (lf 16577519767) (lf 16577519767)) (node (lf 13872496543862660726840) (lf 1153049059767681072) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094669) (lf 119855827943514) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 1144016568389992506) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 1022431476971077688) (lf 53332689952801) (lf 53332689952801)) (lf 3277077)) (node (node (lf 810740302977712260) (lf 810742497637990444) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13490512069) (lf 9371981930616901648462) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 7969786150348663422988) (lf 909387) (lf 909387)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 837764096744439852) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 9298194960918998990938) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 1153018271159943182) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 927836090164428844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731336846) (lf 9371864822732938641460) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461164236816) (lf 1022399588314824718) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056437) (lf 1153030366995988512) (lf 2056437) (lf 2056437))) (node (node (lf 1499287) (lf 102263641899066) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651925158) (lf 1035927976699265078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 1022418281220735008) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902398014) (lf 1153049060707205182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819112079) (lf 138547525812320) (lf 12819112079) (lf 12819112079)) (node (lf 401441) (lf 981896875395989580) (lf 401441) (lf 401441)) (node (lf 107598678076773038304280644) (lf 1022425980218163268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 981879283209945132) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1144040757645852768) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1153018271562596372) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695887) (lf 1135001673158066220) (lf 1695887) (lf 1695887)) (node (lf 12282405043) (lf 1080962874132398132) (lf 12282405043) (lf 12282405043)) (node (lf 1794259) (lf 140752723230734) (lf 1794259) (lf 1794259)) (node (lf 8389599349) (lf 1153049058962374692) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 1035940071326973957) (lf 12416393365) (lf 12416393365)) (node (lf 101717040857256) (lf 8043699252721969889338) (lf 101717040857256) (lf 101717040857256)) (node (lf 68725987057741) (lf 1022431475628900388) (lf 68725987057741) (lf 68725987057741)) (node (lf 3187075) (lf 1153049061915164752) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619568782) (lf 1080990363332509798) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 97926681079912863791333380) (lf 1144026463994675276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 1022439175163199568) (lf 62129454243941) (lf 62129454243941)) (lf 3350935))) (node (node (node (lf 598041) (lf 3375481) (lf 598041) (lf 598041)) (node (lf 3288703013) (lf 1144008871808630828) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1144052852273938532) (lf 1695823) (lf 1695823)) (node (lf 2089199) (lf 1153012774138593302) (lf 2089199) (lf 2089199))) (node (node (lf 10805715085) (lf 1035926879268028468) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 9372080995515052818484) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711091220) (lf 1044959918052671508) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7986798647) (lf 7969849220534656024624) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1035941173053407310) (lf 12550627475) (lf 12550627475)) (node (lf 483381) (lf 981886979791339578) (lf 483381) (lf 483381)) (node (lf 1827035) (lf 1022418282294476848) (lf 1827035) (lf 1827035)) (lf 3244301)) (node (node (lf 8338730055520019054755) (lf 138546787581959) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 113256409333838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 1044959923018727518) (lf 132506789404873) (lf 132506789404873)) (lf 3440973))) (node (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 11879669927) (lf 9371765743541136310324) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 1022407284762116108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057660081) (lf 1153030366593335322) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 1080963975053443126) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 9371864823832450269238) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004269683425430) (lf 140754333909014) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1007707) (lf 7969876246530466807864) (lf 1007707) (lf 1007707))) (node (node (lf 14832378005) (lf 119855693889626) (lf 14832378005) (lf 14832378005)) (node (lf 12819325111) (lf 1144016568390025274) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 1022439173552586808) (lf 53332287299617) (lf 53332287299617)) (lf 3227927)) (node (node (lf 10847144904496058220550) (lf 9371756731943835041836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 1135020364117508174) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 1153025967607234572) (lf 614443) (lf 614443)) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 12282306727) (lf 819749696892747820) (lf 12282306727) (lf 12282306727)) (node (lf 15638143177) (lf 1080983764853325914) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 1153035863212032012) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 126452897726469) (lf 1812062219) (lf 1812062219)) (node (lf 16040468647) (lf 837768493448773684) (lf 16040468647) (lf 16040468647)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 1153049058291286042) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147957909) (lf 1135007170581987382) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 9298086854736732602422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 1022424877887946778) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 8117540271112959230008) (lf 2056379) (lf 2056379))) (node (node (lf 120957017735316) (lf 8926298208) (lf 120957017735316) (lf 120957017735316)) (node (lf 17114325175) (lf 1080966173204283450) (lf 17114325175) (lf 17114325175)) (node (lf 12986944727638820388896) (lf 140754334187576) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195163))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 918828888695078956) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1135026961187274842) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1153035863346249742) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 94567060471852) (lf 13758472331) (lf 13758472331)) (node (lf 16174686381) (lf 927840487338524724) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595473) (lf 1022413881966198798) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 1153012775078117412) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 1080966174210916410) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 8855473083357955145782) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 1022435873407041568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 1153042464039993412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966546583) (lf 126452763508836) (lf 14966546583) (lf 14966546583)) (node (lf 97322144410151951708749891) (lf 9298140910026889052236) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 1044959921273897028) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 9298140892434703007788) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 139646433427552) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1153022669609173012) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 12282388643) (lf 1080962874132430900) (lf 12282388643) (lf 12282388643)) (node (lf 6241853523) (lf 1022407285298987028) (lf 6241853523) (lf 6241853523)) (node (lf 1024117) (lf 1153029267886997542) (lf 1024117) (lf 1024117))) (node (node (lf 1269787) (lf 112159246712908) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 918836586618650682) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 140752723410980) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 1153049062720471132) (lf 3416479) (lf 3416479))) (node (node (lf 6509830161) (lf 1135033558256893957) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1080976068808933452) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 140751448006736) (lf 66527500755017) (lf 66527500755017)) (lf 3195205))) (node (node (node (lf 1384583) (lf 3506553) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 1135001672419835948) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 1144040757646000230) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 1153030366324899862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 1135006071204577332) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 837769592960401462) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967054487) (lf 1022407285433204758) (lf 14967054487) (lf 14967054487)) (node (lf 16577781943) (lf 1153030368069730352) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1135020364721520718) (lf 14698111123) (lf 14698111123)) (node (lf 8389091373) (lf 9298140900131284402234) (lf 8389091373) (lf 8389091373)) (node (lf 2089183) (lf 1022438073504071728) (lf 2089183) (lf 2089183)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 1144052852273938439) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1080977167783592014) (lf 7047028807) (lf 7047028807)) (node (lf 128108541313192) (lf 8117234002149041668108) (lf 128108541313192) (lf 128108541313192)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 7527109346167288709164) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107553867) (lf 1035947767908565082) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 1153043559793541132) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 819749699107340332) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 9371783757939645825076) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 1022435872064864268) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464106941382832) (lf 1153018272367902752) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1252013892092182534) (lf 918836587625283642) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105015777091751) (lf 981884782378696758) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1022435873004388378) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 1153049060304551992) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805797015) (lf 126452897726560) (lf 10805797015) (lf 10805797015)) (node (lf 516145) (lf 1144016568390189114) (lf 516145) (lf 516145)) (node (lf 811043) (lf 1130517868430622782) (lf 811043) (lf 811043)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 8043708252224643252268) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 131948912345184) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1153049057485979662) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 1035922481355735084) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 981883681524891700) (lf 132503030833297) (lf 132503030833297)) (node (lf 941365585509941392) (lf 1022425976594284558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 1153025969217847332) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 1144016568860000314) (lf 3825475609) (lf 3825475609)) (node (lf 8120639541) (lf 1080963974181027894) (lf 8120639541) (lf 8120639541)) (node (lf 53332555817037) (lf 140752723378208) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304359002353) (lf 1153042464174211142) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12819030159) (lf 8926462052) (lf 12819030159) (lf 12819030159)) (node (lf 13624729795) (lf 1080976068271931468) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1022438074980466758) (lf 128108608413863) (lf 128108608413863)) (lf 3359031))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 1532075) (lf 1080958476085887020) (lf 1532075) (lf 1532075)) (node (lf 130306960629901) (lf 1135033558256894052) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 1153035863748902932) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 927840488345157684) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1035926878395613236) (lf 1482805) (lf 1482805)) (node (lf 6241853461) (lf 1022421578950361108) (lf 6241853461) (lf 6241853461)) (node (lf 16980549813) (lf 1153040263003439142) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064574753816586) (lf 1144026464464650316) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3959775259) (lf 927843784262795322) (lf 3959775259) (lf 3959775259)) (node (lf 69825498701915) (lf 1022424878693253158) (lf 69825498701915) (lf 69825498701915)) (lf 3211529)) (node (node (lf 2617548835) (lf 131950456012912) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1144026463994839116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 1044959922616074328) (lf 66527500738633) (lf 66527500738633)) (lf 3211591))) (node (node (node (lf 1384581) (lf 3391869) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 7600878312461798129716) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 9372081028500401651824) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312604388730732592) (lf 1153043560464629782) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 918834388602028086) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 9371783759039157452854) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14161600663) (lf 1022424877619511318) (lf 14161600663) (lf 14161600663)) (node (lf 13872496543863466164312) (lf 1153040263674527792) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797013) (lf 119855693693018) (lf 10805797013) (lf 10805797013)) (node (lf 1423205655862738988) (lf 1080966172667281466) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 53332690051105) (lf 1022421581366280248) (lf 53332690051105) (lf 53332690051105)) (lf 3178773)) (node (node (lf 99517413531813) (lf 7600869300864496861228) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 8855473096552094679118) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 1153009474932572172) (lf 893003) (lf 893003)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 837764095402262572) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1144034160576069722) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 1153009475066789902) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 837764092583575559) (lf 1155085) (lf 1155085)) (node (lf 1071961176731369638) (lf 918833286741590068) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553310987325458780586000) (lf 140752723214348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 8117423164328507850784) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 102263507648570) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 100063611977782) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1022407286104293408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 1153040264614051902) (lf 2089087) (lf 2089087))) (node (node (lf 10805764239) (lf 9060679776) (lf 10805764239) (lf 10805764239)) (node (lf 4228259873) (lf 927853681478058060) (lf 4228259873) (lf 4228259873)) (node (lf 59930430971973) (lf 140750239850558) (lf 59930430971973) (lf 59930430971973)) (lf 3178789))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 927836089292013612) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 1080990361923141728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 1153009475469443092) (lf 16175177901) (lf 16175177901))) (node (node (lf 1216014781350232070) (lf 94566926450732) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3959857203) (lf 9371927873127721943092) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1022438071222370318) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1153035864822644772) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 112159246516300) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974313) (lf 1144014369366933558) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725718605901) (lf 1022418281489170468) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304291885296) (lf 1153040265822011472) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 855771900466610318) (lf 138547525812324) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6778560579) (lf 1035940071327170636) (lf 6778560579) (lf 6778560579)) (node (lf 9076843046387410583718) (lf 1022435876628267088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803))) (node (node (node (lf 335889) (lf 3424627) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 1035922479141126188) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1144046255204073572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 1153006177068728342) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 98965106982964) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 9372026952319524274228) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200349672228290580) (lf 1022435872601735188) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8121147447) (lf 8117396151526836600880) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 113258623926350) (lf 1269899) (lf 1269899)) (node (lf 1126004372998013082) (lf 927843785873408058) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1576329145255452750) (lf 1022438072832983078) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3326217)) (node (node (lf 11476967587) (lf 1144046255808168048) (lf 11476967587) (lf 11476967587)) (node (lf 13893165251) (lf 981897976518230094) (lf 13893165251) (lf 13893165251)) (node (lf 108807751456828358694338600) (lf 140752253116508) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342663))) (node (node (node (lf 1646737) (lf 3506557) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907596) (lf 8486322028001467220020) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131406606508239) (lf 1022399588180606988) (lf 131406606508239) (lf 131406606508239)) (node (lf 132507191877809) (lf 1153022670011826202) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 100064484425782) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8486421108292781178934) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060294) (lf 1022435872735952918) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 13872496542763149099064) (lf 7969849224932702535736) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14832328853) (lf 1035947767908483077) (lf 14832328853) (lf 14832328853)) (node (lf 8523341879) (lf 1080966172667314234) (lf 8523341879) (lf 8523341879)) (node (lf 53332555800657) (lf 1022435875017654328) (lf 53332555800657) (lf 53332555800657)) (lf 3293461)) (node (node (lf 810742502000967812) (lf 8486313016404165951532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399367) (lf 1080977168320561230) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 1153018271025725452) (lf 909355) (lf 909355)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 9297996777246626889772) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 9371981937213971415130) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 1153022669206519822) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797121270128132100) (lf 927836090298646572) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176328683662) (lf 8043708256622689763380) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858317001) (lf 1022401787338113038) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007267) (lf 1153035864554209312) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 1035930175722176517) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 1080963973644058678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 1022421579755667488) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544365527102) (lf 1153030369411907652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966595727) (lf 139646903238752) (lf 14966595727) (lf 14966595727)) (node (lf 3825606689) (lf 981896875664425036) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280612) (lf 1022431477776384068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 3020251171) (lf 981879283478380588) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301387) (lf 131949449314400) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7010591491709087449108) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1144008872278605868) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 98964100350004) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 140754333843470) (lf 1728707) (lf 1728707)) (node (lf 8121131109) (lf 7969786164642314584102) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 1035940073541779532) (lf 14563877013) (lf 14563877013)) (node (lf 101717040857240) (lf 918836585008037946) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369933) (lf 1022435873675477028) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 1153042465382170712) (lf 3195139) (lf 3195139))) (node (node (lf 999903581619536014) (lf 1080990363466727526) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 918844288368394372) (lf 8855473095452583051340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 1130525566220091472) (lf 66527500755045) (lf 66527500755045)) (lf 3375425))) (node (node (node (lf 598057) (lf 3408249) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 8855473077860397006892) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 1080990362460094566) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958095) (lf 1153018271696814102) (lf 1958095) (lf 1958095))) (node (node (lf 11879456909) (lf 1035926879402246196) (lf 11879456909) (lf 11879456909)) (node (lf 3557072917) (lf 7527109351664846848054) (lf 3557072917) (lf 3557072917)) (node (lf 14967054547) (lf 140752723279892) (lf 14967054547) (lf 14967054547)) (node (lf 17114783975) (lf 8117423173124600873008) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 1080977169192976462) (lf 12550627467) (lf 12550627467)) (node (lf 483373) (lf 981886980059775034) (lf 483373) (lf 483373)) (node (lf 14967070927) (lf 1022421580829409328) (lf 14967070927) (lf 14967070927)) (lf 3260685)) (node (node (lf 1351717) (lf 138547525812344) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 113257751511118) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 140752723886174) (lf 132506789404841) (lf 132506789404841)) (lf 3457357))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819243179) (lf 7527109350565335220276) (lf 12819243179) (lf 12819243179)) (node (lf 8781587041621250719886) (lf 1022408384273760268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419314385) (lf 1153035864151556122) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3556941843) (lf 1080963975187660854) (lf 3556941843) (lf 3556941843)) (node (lf 31339772698647) (lf 8043708257722201391158) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568620961942) (lf 1022405086678351898) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1007675) (lf 8117450199120411656248) (lf 1007675) (lf 1007675))) (node (node (lf 14832377997) (lf 119855828107354) (lf 14832377997) (lf 14832377997)) (node (lf 1564859) (lf 8855473085556978401338) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517712) (lf 1044959920468590648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277079)) (node (node (lf 88859811120682653817520134) (lf 7527091331768779194412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 1144027563506466894) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 7969876222341210996748) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 819749698234925100) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 119854821277786) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 8117540246923703418892) (lf 1941675) (lf 1941675))) (node (node (lf 2885804043) (lf 8926461959) (lf 2885804043) (lf 2885804043)) (node (lf 12819243151) (lf 8855274923874838855732) (lf 12819243151) (lf 12819243151)) (node (lf 44535523156041) (lf 1022425976460066828) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464107210014896) (lf 6789194540624220913696) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 810731505810817156) (lf 1135007170716205110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 9371873831031705026614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 1022425977399590938) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 1153040264211398712) (lf 2072701) (lf 2072701))) (node (node (lf 120957017735308) (lf 6711672839) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114325175) (lf 9298239979323086733370) (lf 17114325175) (lf 17114325175)) (node (lf 827491) (lf 1022424880303865918) (lf 827491) (lf 827491)) (lf 3244315))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 918828890037256236) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 1144034160576233562) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 1153040261392826382) (lf 7315693645) (lf 7315693645))) (node (node (lf 11611021453) (lf 94566926286892) (lf 11611021453) (lf 11611021453)) (node (lf 16174686377) (lf 9298086853637220974644) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 1022418280012775438) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 7969786163542802956324) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 102263642062906) (lf 2214797333) (lf 2214797333)) (node (lf 3825655861) (lf 1035927977907241014) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 1022438072430329888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 1153043563551637572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819062927) (lf 126452897726564) (lf 12819062927) (lf 12819062927)) (node (lf 13356277955) (lf 9371927886321861476428) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 140752723673156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244331))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 9371927868729675431980) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 1144052852273938528) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 1153025968144105492) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 837768490630152199) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 98964100382772) (lf 12282388627) (lf 12282388627)) (node (lf 5973368901) (lf 1022408384810631188) (lf 5973368901) (lf 5973368901)) (node (lf 958565) (lf 1153030367398641702) (lf 958565) (lf 958565))) (node (node (lf 50031738707987) (lf 1135019265209892940) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341803) (lf 9298077849736501100602) (lf 4228341803) (lf 4228341803)) (node (lf 138553297944780) (lf 1022413883576811558) (lf 138553297944780) (lf 138553297944780)) (node (lf 3514795) (lf 1153049062854688862) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 1135033558995271782) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630151028807) (lf 9298239989218691383372) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 140754334384208) (lf 66527500754985) (lf 66527500754985)) (lf 3293509))) (node (node (node (lf 1646727) (lf 3187075) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 1144008871808794668) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 9372081023002843512934) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 1153035863883120662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322458773) (lf 8486340043499488362550) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564253847) (lf 1022408384944848918) (lf 14564253847) (lf 14564253847)) (node (lf 2023607) (lf 1153035865627951152) (lf 2023607) (lf 2023607))) (node (node (lf 12550627467) (lf 1135020364117164039) (lf 12550627467) (lf 12550627467)) (node (lf 434221) (lf 9371927876426256826426) (lf 434221) (lf 434221)) (node (lf 17114587343) (lf 1022439173015715888) (lf 17114587343) (lf 17114587343)) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 1144052852877934716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 113257751543886) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 1153002877862707212) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 15503646887) (lf 7600896322462261133356) (lf 15503646887) (lf 15503646887)) (node (lf 6107521035) (lf 1080983764853358682) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 1153002877996924942) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 819749699241558060) (lf 13624270987) (lf 13624270987)) (node (lf 12819161231) (lf 7600977391653600460852) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 1022438071088152588) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818463007429755056) (lf 7010591498306157215776) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1252030384833748998) (lf 927843786880041018) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 105015777091735) (lf 9298140897932261146678) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189211) (lf 1022438072027676698) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153060609606975708) (lf 1153029269497610302) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805797007) (lf 131950321729632) (lf 10805797007) (lf 10805797007)) (node (lf 516129) (lf 9372080998813587701818) (lf 516129) (lf 516129)) (node (lf 1892579) (lf 1022438074443595838) (lf 1892579) (lf 1892579)) (lf 3244321))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 927836087681400876) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 8053882976) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 6789077440436839301140) (lf 7315497005) (lf 7315497005))) (node (node (lf 1215980696489771014) (lf 1080958477495304236) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1080961228892078224) (lf 8855419039062914973748) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360118928) (lf 1022431474152505358) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056371) (lf 7969876235535350530084) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 1144016568994218042) (lf 5972959257) (lf 5972959257)) (node (lf 8120639529) (lf 9298239977124063477814) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 140754333990944) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304291885296) (lf 1153043563685855302) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14966513807) (lf 8053882887) (lf 14966513807) (lf 14966513807)) (node (lf 14161633475) (lf 112158239883340) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1022439174492110918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (node (lf 1400971) (lf 94566053838892) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132676) (lf 1144040757645852772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 1153040261795479572) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 981883683739484212) (lf 5436088337) (lf 5436088337)) (node (lf 3825639475) (lf 9371981916323250487348) (lf 3825639475) (lf 3825639475)) (node (lf 5973254165) (lf 1022424877485293588) (lf 5973254165) (lf 5973254165)) (node (lf 2023543) (lf 1153042462026727462) (lf 2023543) (lf 2023543))) (node (node (lf 1270064576834265106) (lf 1144026463994478599) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124557991190806554) (lf 927843784531230778) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 1022425978204897318) (lf 69825498701903) (lf 69825498701903)) (lf 3227913)) (node (node (lf 2886000675) (lf 1135039056419192944) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 9372081008709192351820) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738601) (lf 140752723837016) (lf 66527500738601) (lf 66527500738601)) (lf 3227975))) (node (node (node (lf 1646725) (lf 3416479) (lf 1646725) (lf 1646725)) (node (lf 792728653582860428) (lf 8043600170231632674868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609573945547) (lf 1144052852273938552) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419363561) (lf 1153049058022850582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 927841587856785462) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 8043699250522946633782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966907031) (lf 1022425977131155478) (lf 14966907031) (lf 14966907031)) (node (lf 13872496543863466164280) (lf 1153042462697816112) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797005) (lf 119855827910746) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 102262635233338) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1022424879901212728) (lf 53332690018385) (lf 53332690018385)) (lf 3195157)) (node (node (lf 6641602578041397330052) (lf 8043591158634331406380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 1035941172046774350) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 7969732107153134878732) (lf 892971) (lf 892971)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 8486340038001930223660) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 8855473103149164445786) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1153011674090078222) (lf 2056363) (lf 2056363))) (node (node (lf 9887652990688889487364) (lf 837764097751072812) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071953479747289230) (lf 918833288083767348) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553901283135817486237712) (lf 140754333827084) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 1153025968949411872) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237139) (lf 102263641866298) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 1135007169977778230) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 1022408385615937568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529118) (lf 1153042463637340222) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819112087) (lf 138547391594592) (lf 12819112087) (lf 12819112087)) (node (lf 466993) (lf 9298086866831360507980) (lf 466993) (lf 466993)) (node (lf 59930430971941) (lf 140752723623998) (lf 59930430971941) (lf 59930430971941)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 9298086849239174463532) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 126451891093600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 7231862348601457147924) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171595) (lf 94567060668460) (lf 1171595) (lf 1171595)) (node (lf 3557187619) (lf 98962758172724) (lf 3557187619) (lf 3557187619)) (node (lf 745555) (lf 1022439170734014478) (lf 745555) (lf 745555)) (node (lf 9224480056518695862450) (lf 1153040262869221412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 112159112331340) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 9372080996614564446262) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 1022421580024102948) (lf 6510321741) (lf 6510321741)) (node (lf 17249059056) (lf 1153042464845299792) (lf 17249059056) (lf 17249059056))) (node (node (lf 999887088542466190) (lf 139646903238756) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6778593349) (lf 1080976068271964236) (lf 6778593349) (lf 6778593349)) (node (lf 9076870067985174806694) (lf 1022438075651555408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875))) (node (node (node (lf 598033) (lf 3506547) (lf 598033) (lf 598033)) (node (lf 26941055131661) (lf 94566053871660) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 138546787582052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958119) (lf 1153009475603660822) (lf 1958119) (lf 1958119))) (node (node (lf 11879456911) (lf 98964972798004) (lf 11879456911) (lf 11879456911)) (node (lf 3825639461) (lf 1135006070466347060) (lf 3825639461) (lf 3825639461)) (node (lf 12544308438262711205908) (lf 1022438071625023508) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8523800679) (lf 1153022671488221232) (lf 8523800679) (lf 8523800679))) (node (node (lf 1532059) (lf 113258758144078) (lf 1532059) (lf 1532059)) (node (lf 1126002723126591642) (lf 9298086856935755857978) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070927) (lf 1044959919260631078) (lf 14967070927) (lf 14967070927)) (lf 3178765)) (node (node (lf 11476983971) (lf 138546787581957) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 9298140911126400680014) (lf 15503777987) (lf 15503777987)) (node (lf 108807751488355205487591464) (lf 140752723869788) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375437))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 1062944631225090188) (lf 819754096281436212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609573945487) (lf 1022401787203895308) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419347177) (lf 1153025968546758682) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403111059) (lf 1035927978779656246) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930803) (lf 918834387595395126) (lf 34638441930803) (lf 34638441930803)) (node (lf 999917878626533526) (lf 1022438071759241238) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1024123) (lf 8117423177522647384120) (lf 1024123) (lf 1024123))) (node (node (lf 14832328845) (lf 1035947770123173978) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705591) (lf 102262635266106) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800609) (lf 990893079735795768) (lf 53332555800609) (lf 53332555800609)) (lf 3162391)) (node (node (lf 1368103) (lf 810742498980167724) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 9298239990318203011150) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 7231952416195958210572) (lf 811083) (lf 811083)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 9371783753541599313964) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1080983765390327898) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 1153025967741452302) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797121270329483268) (lf 981879285692973100) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 927840485727911988) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1022405085873045518) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 1153040262600785952) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 1035930177802911802) (lf 1677910037) (lf 1677910037)) (node (lf 9076626847213796245654) (lf 100063612010550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675210) (lf 1022424878290599968) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457101795695841518534718) (lf 1153035866970128452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966841505) (lf 139646433230855) (lf 14966841505) (lf 14966841505)) (node (lf 1441185969377509408) (lf 8486484170782192386124) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076771388835266596) (lf 1022435875822960708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 8486484153190006341676) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1135039055815114848) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 7231952420594004721684) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 1144008872412823596) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 1135006070466150452) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 1022399588717477908) (lf 1728659) (lf 1728659)) (node (lf 991349) (lf 1153018272770555942) (lf 991349) (lf 991349))) (node (node (lf 12416458905) (lf 1080976069681348684) (lf 12416458905) (lf 12416458905)) (node (lf 833265998702641304) (lf 918836585276473402) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139103053766861) (lf 1022438072698765348) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 1153043564893814872) (lf 3227907) (lf 3227907))) (node (node (lf 999903581216882830) (lf 126451891093509) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 109964384813188) (lf 1035940072535146572) (lf 109964384813188) (lf 109964384813188)) (node (lf 57731273498665) (lf 1044959922079203408) (lf 57731273498665) (lf 57731273498665)) (lf 3547567))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288702989) (lf 9371981911925203976236) (lf 3288702989) (lf 3288702989)) (node (lf 52232238784583) (lf 9298240003512342544486) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 1153022669743390742) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 1080962875676033076) (lf 14026940557) (lf 14026940557)) (node (lf 93091568007182266614972436) (lf 7600896327959819272246) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564352151) (lf 140754333892628) (lf 14564352151) (lf 14564352151)) (node (lf 2089207) (lf 1153025970023153712) (lf 2089207) (lf 2089207))) (node (node (lf 14698111115) (lf 1080977169327194190) (lf 14698111115) (lf 14698111115)) (node (lf 1024059) (lf 8486484160886587736122) (lf 1024059) (lf 1024059)) (node (lf 17114587355) (lf 1022424879364341808) (lf 17114587355) (lf 17114587355)) (lf 3293453)) (node (node (lf 55528894275619) (lf 139646903238776) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528773) (lf 1135020364117311566) (lf 4899528773) (lf 4899528773)) (node (lf 131957033582792) (lf 140754334498910) (lf 131957033582792) (lf 131957033582792)) (lf 3490125))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 11879669903) (lf 7600896326860307644468) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125297806) (lf 1022413881831981068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314353) (lf 1153040262198132762) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3556974613) (lf 100063611633669) (lf 3556974613) (lf 3556974613)) (node (lf 34638307680295) (lf 927841585239539766) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568218308758) (lf 1022407285701640218) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2072827) (lf 1153029269094957112) (lf 2072827) (lf 2072827))) (node (node (lf 14832279693) (lf 1135026961187028997) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 1035930176930496570) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517664) (lf 140749837197368) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293463)) (node (node (lf 10847144912192706764806) (lf 7600878308063751618604) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15638012101) (lf 9372081009808703979598) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 8117450174931155845132) (lf 1958125) (lf 1958125)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 12282290339) (lf 9297978762848117375020) (lf 12282290339) (lf 12282290339)) (node (lf 5302231115) (lf 1135026961187078234) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1153040261258608652) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 810742499852582956) (lf 9597722763) (lf 9597722763)) (node (lf 16040583345) (lf 837768494790950964) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412365) (lf 1022431474018287628) (lf 53331750412365) (lf 53331750412365)) (node (lf 8892402629997261095088) (lf 7010555469509138186272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 1144014369836744758) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 981884780768084022) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987383320) (lf 1022431474957811738) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14020088513050675347548) (lf 1153042463234687032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120956615032972) (lf 9060515936) (lf 120956615032972) (lf 120956615032972)) (node (lf 2089151) (lf 9372026955618059157562) (lf 2089151) (lf 2089151)) (node (lf 843875) (lf 1022425979815510078) (lf 843875) (lf 843875)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 9298077842039919706156) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 9372081016405773746266) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 1153042460416114702) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758734477) (lf 94567060504620) (lf 13758734477) (lf 13758734477)) (node (lf 16174686353) (lf 9371873829932193398836) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 1022421578547707918) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 1153018272636338212) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 9298194941127789690934) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 1022439171941974048) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 1153035867104346182) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966546575) (lf 131950321729636) (lf 14966546575) (lf 14966546575)) (node (lf 13624713411) (lf 112156897706060) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1022431477910601798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861))) (node (node (node (lf 1171591) (lf 3441009) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 94564711661612) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1080990361923141732) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 1153029266679037972) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 837768495797583924) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1144013269855141940) (lf 12550824099) (lf 12550824099)) (node (lf 5570600981) (lf 1022413882368851988) (lf 5570600981) (lf 5570600981)) (node (lf 7852564533) (lf 1153035864956862502) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707979) (lf 1135019265344110668) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341787) (lf 9371864826031473524794) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 1022418281623388198) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 1319065) (lf 1144040758250029158) (lf 1319065) (lf 1319065)) (node (lf 12027628456416746422278) (lf 9372026965513663807564) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642341) (lf 1022438076188426328) (lf 66528037642341) (lf 66528037642341)) (lf 3342661))) (node (node (node (lf 1187973) (lf 3219847) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 9372080991117006307372) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1135039055815180400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 1153040261929697302) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 1144013270459334708) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 837769594302578742) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577667223) (lf 1022413882503069718) (lf 16577667223) (lf 16577667223)) (node (lf 66528440295513) (lf 8117540266714912718896) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698111115) (lf 1135020364855738446) (lf 14698111115) (lf 14698111115)) (node (lf 1024053) (lf 102261293056058) (lf 1024053) (lf 1024053)) (node (lf 53332690051161) (lf 1044959919931719728) (lf 53332690051161) (lf 53332690051161)) (lf 3260687)) (node (node (lf 88255274414891845003001860) (lf 6862999537914772619308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1135020364117344334) (lf 5973286981) (lf 5973286981)) (node (lf 131957033337000) (lf 1153003977374351372) (lf 131957033337000) (lf 131957033337000)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 8043618180232095678508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893214411) (lf 119854821310554) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 1153003977508569102) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 837764092583575557) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 8043699249423435006004) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192781) (lf 1022439170599796748) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 8117396142730743578656) (lf 974965) (lf 974965))) (node (node (lf 1252030384766599174) (lf 981886982274367546) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 135802505339063) (lf 9371927874227233570870) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 1044959918455324698) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910172) (lf 1153030369009254462) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12819112091) (lf 131950455947360) (lf 12819112091) (lf 12819112091)) (node (lf 4228325425) (lf 8043708269816829296716) (lf 4228325425) (lf 4228325425)) (node (lf 1859779) (lf 1022439173955239998) (lf 1859779) (lf 1859779)) (lf 3277089))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 927836087949836332) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 138546787418208) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 1153003977911222292) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961593089371192508422) (lf 1080958476085460999) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 981883682867068980) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 1130517865209397262) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859795) (lf 8117450188125295378468) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 927853682484691020) (lf 5973155865) (lf 5973155865)) (node (lf 8120639513) (lf 9372026953419035902006) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 1022408385884373028) (lf 6241869901) (lf 6241869901)) (node (lf 141304291885296) (lf 1153049061244076102) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14966841495) (lf 9060679780) (lf 14966841495) (lf 14966841495)) (node (lf 8338874188302428700867) (lf 1135019264605683788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1044959921408114758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424567))) (node (node (node (lf 139271) (lf 3359091) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1135001672419639340) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 131949449314404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974511) (lf 1153042460818767892) (lf 1974511) (lf 1974511))) (node (node (lf 5436219409) (lf 981883683873701940) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 1080962874669400116) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241689621) (lf 1022425976996937748) (lf 6241689621) (lf 6241689621)) (node (lf 8523817079) (lf 7010591507102250238000) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270064576834265098) (lf 1144026464598868044) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1126004372998078634) (lf 8486430117691059191866) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451407) (lf 1022431475763118118) (lf 69825364451407) (lf 69825364451407)) (lf 3260681)) (node (node (lf 87650737709102135901454371) (lf 1135039056553410672) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13893181639) (lf 981897975176052814) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 1022439175968505948) (lf 66528037642281) (lf 66528037642281)) (lf 3260743))) (node (node (node (lf 1253521) (lf 3441021) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907620) (lf 819754094670823476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609573945543) (lf 1022395190134030348) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507192074417) (lf 1153009475872096282) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 981884783385329718) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 918834385984782390) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577716375) (lf 1022431474689376278) (lf 16577716375) (lf 16577716375)) (node (lf 13872496543863466033208) (lf 1153043562209460272) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14832378011) (lf 119855693725786) (lf 14832378011) (lf 14832378011)) (node (lf 4228341815) (lf 1135009369001033786) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 1022425979412856888) (lf 53332690018337) (lf 53332690018337)) (lf 3227925)) (node (node (lf 774711505958748292) (lf 810742497369554988) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047159881) (lf 9298194954321929224270) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 1153011673955860492) (lf 909411) (lf 909411)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 8855274919476792344620) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1035947769116541018) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1153012773601722382) (lf 1663147) (lf 1663147))) (node (node (lf 9887797105876965343236) (lf 918828890909671468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731369614) (lf 9298077846437966217268) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901350691461298454544) (lf 1022398488803180558) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023669) (lf 1153029267484344352) (lf 2023669) (lf 2023669))) (node (node (lf 12282159251) (lf 102263507681338) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1144014369366736950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 1022413883174158368) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 1153043563148984382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966595735) (lf 138546787385351) (lf 14966595735) (lf 14966595735)) (node (lf 466977) (lf 9371873843126332932172) (lf 466977) (lf 466977)) (node (lf 57731139018789) (lf 140754334236734) (lf 57731139018789) (lf 57731139018789)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3342697) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 9371873825534146887724) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1135033558256894048) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 6789149498030877360148) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892706443) (lf 1135001673023848492) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 1035926877187604532) (lf 3959873587) (lf 3959873587)) (node (lf 679955) (lf 1044959917650018318) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 1153042461892509732) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 112159246549068) (lf 14563877015) (lf 14563877015)) (node (lf 833265998702641304) (lf 7600977394952135344186) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402717) (lf 1022424878559035428) (lf 8389402717) (lf 8389402717)) (node (lf 17249042672) (lf 1153043564356943952) (lf 17249042672) (lf 17249042672))) (node (node (lf 999903581619568790) (lf 139647037456484) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 6778626117) (lf 112158239916108) (lf 6778626117) (lf 6778626117)) (node (lf 1908841) (lf 1130524466708447312) (lf 1908841) (lf 1908841)) (lf 3309885))) (node (node (node (lf 335897) (lf 3252619) (lf 335897) (lf 335897)) (node (lf 3020251173) (lf 1135001672419672108) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898083468) (lf 139646433427556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 1153011674626949142) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 1035926877187244037) (lf 14026940559) (lf 14026940559)) (node (lf 3825639445) (lf 1144013269855305780) (lf 3825639445) (lf 3825639445)) (node (lf 12544308438262308438036) (lf 1022439171136667668) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8523800631) (lf 7674701315354766327856) (lf 8523800631) (lf 8523800631))) (node (node (lf 1794203) (lf 113256409186311) (lf 1794203) (lf 1794203)) (node (lf 9224227823600260169882) (lf 9371873833230728282170) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587355) (lf 140752723427366) (lf 17114587355) (lf 17114587355)) (lf 3195149)) (node (node (lf 12013854883) (lf 138547391594616) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 9371927887421373104206) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205353373736) (lf 140754334482524) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391821))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 1062946280693858444) (lf 9297978767246163886132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 1022405085738827788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 1153029267081691162) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 1035927978913873974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 9298077847537477845046) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568621060246) (lf 1044959918186889238) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1040507) (lf 1153025970560024632) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 1080983766396960858) (lf 10805747853) (lf 10805747853)) (node (lf 12819325111) (lf 1135009369001066554) (lf 12819325111) (lf 12819325111)) (node (lf 53332555735073) (lf 1022438074040942648) (lf 53332555735073) (lf 53332555735073)) (lf 3211543)) (node (node (lf 10846928731713944436742) (lf 9297969755648862617644) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638012103) (lf 9372026966613175435342) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1153022669072302092) (lf 811051) (lf 811051)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 8043699245025388494892) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 9298239996915272777818) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 1153029266276384782) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940491) (lf 981879285827190828) (lf 9731940491) (lf 9731940491)) (node (lf 3288702993) (lf 927840485996347444) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 1022407284896333838) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 1153042461624074272) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 1035930175722176519) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651826838) (lf 1135007169977810998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 1022425977802244128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 8117540277710028996676) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10403111055) (lf 139647037456480) (lf 10403111055) (lf 10403111055)) (node (lf 1597507) (lf 8855419052257054507084) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1022438074846249028) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 122887) (lf 3506539) (lf 122887) (lf 122887)) (node (lf 10994520700901422022666) (lf 8855419034664868462636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121509793849485) (lf 1144046255204073568) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 7969822183543728963604) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 819754097153851444) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 1144013269855109172) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1022401787740766228) (lf 14698569923) (lf 14698569923)) (node (lf 8121131061) (lf 1153022670817132582) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 1080976069815566412) (lf 14563942553) (lf 14563942553)) (node (lf 101717040758936) (lf 8486421110491804434490) (lf 101717040758936) (lf 101717040758936)) (node (lf 14832853197) (lf 1022439172210409508) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1153049062452035672) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 126452763656294) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 9298194953222417596492) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642343) (lf 140751447810128) (lf 66528037642343) (lf 66528037642343)) (lf 3359043))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 3020201997) (lf 1080958476622889004) (lf 3020201997) (lf 3020201997)) (node (lf 44535523106831) (lf 9372026979807314968678) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 1153025968278323222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879587985) (lf 98964972961844) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 8043618185729653817398) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967054535) (lf 1022401787874983958) (lf 14967054535) (lf 14967054535)) (node (lf 17114783927) (lf 7969876242132420296752) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698373275) (lf 113257751363591) (lf 14698373275) (lf 14698373275)) (node (lf 3959857197) (lf 8855419042361449857082) (lf 3959857197) (lf 3959857197)) (node (lf 17114587343) (lf 1022431476434206768) (lf 17114587343) (lf 17114587343)) (lf 3326221)) (node (node (lf 55528894308389) (lf 139647037456504) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1144027563506270286) (lf 5436416071) (lf 5436416071)) (node (lf 131957033582760) (lf 140753059471464) (lf 131957033582760) (lf 131957033582760)) (lf 3359055))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 12819243175) (lf 8043618184630142189620) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125265038) (lf 1022418279878557708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789224625) (lf 1153042461221421082) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182836929063844724740) (lf 100064484589622) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 927841585507975222) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1022413882771505178) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1153030368606601272) (lf 2089211) (lf 2089211))) (node (node (lf 87971266199692) (lf 1135026961925505114) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325179) (lf 9298194943326812946490) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600452128) (lf 140752723574840) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326231)) (node (node (lf 10847144912192639614982) (lf 8043600165833586163756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564335817) (lf 119853479100506) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 1153029266142167052) (lf 1941731) (lf 1941731)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p32892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb241638fe89fef1bfc32c8ff6a0a71bec1ba881c9ee33dc4401471b8df2152c38d5051a01e2a1a827c0e300f51ed63de87b4a09b158c56b4833909620ca38dc3710e35412e40d857ca093199414e8292a08f403c1ae8a86a08b038c25880790559410e7ee8618a0831f5c81fc86d10351f7e43b87dea07b1b543218714a077183c3578522a073092c806c703201940de2ef903584660d02819c49d08f540c6207844ca05f0ff403d43558e063d341aa8f4f058e0b247f6502d8c5e1cd23c0c8650f011d3e3a7805c9e9b1c0c30b824f04a23d32815c5ab0bc540a631886828e8f18fc3a3483d8c7e1c522fdc83d0bf5409e3258720a04b1b743904feb8e061acc16382c91fd614923a1c74310d5408e24486669f9f1be420486291f9d40861258618a03f3fa430c4fdf817211f23a3c6f9100a1d1c7ef501d82aa402280dc24b203318e405382728e8f200c38a87470d1e21a438350178e060df432c86dd0e51405643b88029fbf1be428985110be23f7a809c6f70e3540461eb8f489eff191c38d48758e063dfa40ec6d70e31201637a887510f21d1c3a18869100a40423a2c7451039404628985110bd61a44383500f8e06092c0aa900d86f60d4a1a7c70305820d3a805c54308a5402638182c106f20d42803c70306fe1ca2802c70306f60d5a801c70306fe196439450018e0605a47ed4fff8dca046419044fb90061d1c421866689eb13ec35284f49ffb193430c44178836105c0154ffb8dee1c1c7db87178dee1b5432187168b53161c2d44ff98b1a194c1eb86e10b693fde1be87229feb0e0c39148398e8e20e42fd4ff38c660a8c137480b8e8a202a7f8c6290a663db62a786f71fe21c1c4348747100621d47b64ff18a9e102c32386f70d1e1a4438a84ad0a1d3fbe43688049fdb107c7f5c41d00553fa620a841100553f9e38a84ad895a20127e1c6391f853f9615086649fc716e42d34fe1906221ea7efc6930e293f762c7859100553f6e25c85590a493f6643887db90961f6a7ebc54709f91ce639c8761015d3f567a988429fa718e47d04fd1896a14bc2874fcf90f21d0c40288750e8e21a429987070d22143a7e6c63f1f971bdc38b4fc98542199a7b5c70306f63daa7ddc7031f753f1e372811906353ede7db88749f8b1acc27e483190be20c219dc33b0bf50d3e1bc834e9f87029c13a4fc189721b942ac811909f91c5637b87149f7f143c21a8fbd900621dc3ea4fbb82aa0d5a7dcc8031f6f21dc4344fb581e204123a7c8410e9d3ece1d283d89f6300e411281d103e10bc6186833685cf0b9c34f82f0829f219c3c5414d829e002c0a64faf85760d3a7d6c24d0c313eae15c831a9e931b8c7a442cd85a20b3471f4fa9806e04e403d4fa783a207ba7d2c227044a09ba7d1c3f107e611327d0c703048a18627cfc653081e18627cac2411f293e76025822900f53e6e12086391f33104c30c4f9787e611bc2574f958caa0a527c9c04d07ee01ea7c8c16b05dd3e3e0bb82ee8f2b219c3ca4f8d844a012c0e8820e8f9321943e44f8b880201ea41fc7dd0bf61d1441f4f898cb612027c3c16302ce00aa7acc4b90e023d64292841d07b13dd67b4857a9ee321dc40c44ad8e8621e2254c4a900e612b27b7c11903793d9e243840708693d2e7a585249ec3090405c82969ea3161436386271ec1305608c84f69377317c4dd8c5d1ece21a443587470e861f7c401887510363dd437b85371ede2eec7c18c15096a3db47b88f5117d53e0e380853f1f053dbe29b8f6f1eea1bdc7c38f55182a055c7a88beb0c8e121c38d857f08d20db40df80ab03713e1e2048407182a2fac0ab8f509ecf26ec62e8c5f0dee3d9a7c2c2bb05dd3d9e36185370e0e188c62349bb98be26ec37e86371f0a1adc62d8c470a023d9c39a870e9ecf149c2a085431ece30545dd8803096a0edc3a387ed09a13e164dd86370dfa1cd43854a5b836e0a140da49bb94b60da462e89bb1f0230527bac5471ee93e062a081570dfa3e027c1c1571f0315647bec4b90a3d26ee52d836918ba317c37b854b1efa3d9c402874310f226ec1b687190dae0e0459149bb9ece20143a188790dfa26ea7becf7d14b53dfe1a883530d3e18143884f7d86d2317437e873506ca1c343658ac89ef71de442b87649ef31b9435a49bb93760d6c5bd49bb8dee26ec7b54f778e02104c2914f6b82aa0d427a8cf6f1ea23dac60a4f519ede3dd437b852d1ea21a4c36b850f164617c408c871b06da3dca7bac54b0a9a30545f5870102ae3d627b9c0b903793dc60a18157182a14b42884f518dee1c542f8852d1ea13dbe2a38559182a14b47b6856117d53db637b864708161c54349850e9ed71c047ac4f678dee150460a854b096a3d9a7b4cf5310313d9e29385410a8630545dd84090a1d3d9638084b90aaa106428e4f638e0212e42aa84190a491ece43687b29ec307842ce4f5f890e15ea7aec6f7100620143a3874310d221e438385e90e293d6e12283529eb3106425c8524907717ec43c833b90da20ea19cc33b00ea0ce27abc6bf06561bba7aac6f9096a14c42874f5390ee21d27a8c4b50a1d26ee1608b230dae0b1c4dd87190e2a0db431d864717d6092c05c829b052e089c1074f4f8a461acc1aa4f4d8a463d2e25f84c100553d262c68655041a16d27a3c6df0e51177e0378075055917762ee80790bbd) (ReplayFast.packedGroup 6 0x50428450f3846e1782878c6bb0b761bb2877c2452009412e37a904aa1db203c40350eb8e961e8c0fb50e984963eea861d0c31ddd439e2dd886d8c4a21b2872c52f1eb2207a871c8791fde207a870c223042e11aa37acfef0e861bd286fc1090eea1cfa86ec6591fb5416629590588e4f196439350db8b32436626890d78fea20a2853c539213f18a43834ff588163fd47aa509b8cae3f6a84ac5010a5215ea846c5430c6a1c3a843c3b71e49416e31a85430e114166204850e9feb20243f084689fa312d47dfc40b0a1d3d6626887f1100d3d3e35e85010dd53d2e31485391ff521de25c851c90db0edc2cc45e5846a1792390c6570e4111e6305847890cf3b2c2d18f2890cb202c287485f8b761baa40fc409103d2176022909a90af00b484648558e024162427c6f91f7d1bd637a905a90971c047a54849809a3d62420c7031e9d11ae2c3846a906f1bfc7fa48358e06429a416c041210d16962c385a4904b1bfc84f482384664252178c13505e1207637b881c903f1be47e845998b0a166207fc02f01fd079601881e483cf00c40f341e38062078a1dcc033077102660168098813700b404d4095805a025204bc02d012d0276016809c82170104085410f8082043a086c041021904260208108815b00fc05640af807e02ba059c03f016507e602181f883f7010c0fd41f7808607da0ffc04303fd07f602181fc879301141e443cb808a0f2a1e3c045078d0f3602283cc8e331bdc38c45a78b0e169a3ebc86d0fad1fbe43687ee902f21b4411475390ee1d4a3a8c8770ea1073e43b81ce8fd321dc41647ab90ee1eaa009c84100251e6642087988eb721043ad476790821d9a3e7c8410fd11f3642087ce8e7b215c39e47a190ae1e823bcc8570ef11dbe42b876e8f7b215c3e647a98f7a1ea23d3c7bd0f4d0e8e40f83a28feb207c3fa47dd903e1f722fdc84b0bf520564258848901f217c42e47f190be1fc2400c85f10491ee63dc88168f8f1ee43e347eb8f7220da3e9c7b910011f0e3dc87ea8f831ee43e947bf902a20d23dbc8150f6d1e8e40a87a28f3720543cd473b90ce1cea3d2c8670f851e0e43387828f3b2194407479190ca1e7234ac8550d291d4e427869487471f041d147518f7e0e8a11fc7a5047d073e3c881ce80bb1d4c02e474b8ea201723a4c74b00b91cfe3a4805c80271cfc00947418e82004a39ec73d00251cee39d8012a1770edc31286c5086e024c13a81db0b393f8e31e85871fc53dfe37b8f7e869b1bec1a647078dea1c1a38ec6f70e39144e37c85128a2f1be428b450f8df2143a288c6f90a21145637c85148b3716142cd459d8b0a16721d5c04d075542ce31990b2a1471bfc85150a18b1a428285ac49d2175417e31890b49eb71c0c7ad50578e06415a813c24120bd409637f90269fb71bfc8124fb5806e3ed27d9c04d1f653ebe3808fda9efb1c047be4fa78e063eba112c2251f4d083e025820e87b301341ec47258dfe1c92391c6ff0e451c9e37f87268e431bfc39047298dfe1ca27a3c6ff1e8d07be01c81ee8a431c04290451f8e02147a1abc70306ad149638085248a3b1c0428e45238e02148a386c6fd0e1907662c881d8875f163c1d745b58b1a16d2054c0350151041601b81048b6716342d945b18b1a16c22d7c58d0b5d16b62c685ac83db00e40f641f1807207c20f9c03903e50eee01d83ba877f00ec1df43bd80760ef21e0c03b07810d46381835086a71c0c1a947118dfa1c42387c6fd0e1d1c2e37e870a8e131bf438450b9807242e2855c633215540ee380903aa1ab097412c8deea1370f7c84d408d811a1862869c05d01fe1db43a550d18d6a03dc86550cf8c22094412786b5219b12ec25e802aa197184430780911fb911ae32185a6875711ac1d583d8a1930b041bc8ffea18f013427a50c5880e121c23450b3855642ca861cf0907363a8285fd0bf218315342a58bd4a17f2f742a78c06a17b106c05b8090a1771934207847ca173018c00f81f0a16f01240258320a16b193424e8688a16719342518688a07f3d4c410486ba07e21aa858c373111542be2058f54a15b1e040a447e190961f82855c03500720a8c1208270a153084c6aa50a784fa0a141ab508d80ba423404e50a58c9e092c1bb829aa147192c39150a18c9216ba84fc563204d200e4018877103215ea84ecfbd0865209e42588268e7300fc39c40b1807e02c22d2c6430b491d3642b874d00b9426e24b9069a0d20172835c05d20d6078a84cc82510be21ba84bc13500f51fe63fc877590ca1dd284ac13d20e5214643688510d29424e2968f6ca123071483ed07d0ef11db6433876ca11f14cc5d8508da0ee1d2a845c5330a5a24ca844c53b1731421e074810a8eaf1d5c294852f175d1d5e60385351745053e0a78756a10b011c0258294a107035c14b47af90be1eba429c85f10a61a523fec8570ff942063c4876190ca1d8283fc1c50ffa41f642b878ca0f70dc41b98ae8a0f31f9483bc8670ead41d609f907381be01ea838c0e100f541be3ab88670eed25c60208777021525be4b8896f00f5260e4c1898700f541b602e81e520d71e543a550698e9a215c3f35067855601ea832c04705351e5e42b8796a0c7035c03d5061828201ea82fc2a320bb193c14b505b9eaa1b0c2f58706a0b340ec2918619098212fc12382430055415e0aa8f5aa0ab)) (q (ReplayFast.packedGroup 6 0x13c60228e21197632e48e084eb89d613c435a51c18086385c9518315254a470470d52a587360e4470c827f1c394a8e11382291c320e6c70d4fb58452083a163c1311f69093e163824f1f754a8631c8274a4a31aec928529f82be14fc1aa52438a021b3c921857ca53b19e43398618a537012402381bc9fd705a4425816904a20d5a425c6b31fd5094630b824f04a2212a8a9c373103a0ca48a9887aa4cb0edc9325111896a153c88852998dae3f2a94bc40f093a4472922d24510b14a56209851ca52704dc2845291804e07c2947c7670f0d4a36296850120954a2e3179176a51321643775287872e1bba346c3910ddd1a2e34685fd0d154a163838fb91f7d4a0e4018fbe9ee33dc484a52818e0e43dc375527fa4e6198a7f5c525083e3faa93ec3d70dc213ca800d00102d2185c1ab527b8b8e1baa7cfc58d1f3d440679291011e7949e62988f6ca4a7189c19581e124a549de2b0811909e949d63769273901e211a938c6e10b5949be1608fba9fcb18847f2526d8dd21342935d1ab1f9549a64138808a4cf498c21b52658b3210cc931c7dd105149861e08ee0a4bf0ac43a9525d85721ad2426c7dd1099496e2a5903ca4b318fc36785c7246e3f2a920c29d2481495e35382e8a48f491c43e4817902e21128ded1bd10f549562e392538b36493c37652518b8e1662927c81710b546064139180a49b3d4c7e5524b857e0404175524984ee09cc0f482470055491e40a8664a48b3d4c38a52439ed21c52920c1db04dd48fe0aa90eea47b168c7a1523b82be48e625c9130a2cf1c0c8b352379faa198a91ac5370d861c1a919c9bb186548c691885290a6e290a918ca390a62293a917c40f0cb6484a3b4c7c10ed1115e32a8292889f115c301844e8897112c21f8618a45b0b1c1279004a457168c0fc5229826a08a4188833ca44f1dd408452258c0a185c229522385c20412910c4030bc511fe3e0877e88f311e423f521f8ca21ca22e4c5791e79170610c80430062072c2e081f90f221e4c39f85c903c9487603c91aca437038c258486790ce3cfa90cc4450961485e06e84ae8023042400881f6a42b055c28f51398a7e44e2909c63922dd41b677681791c71170601885c10b7241b2908c07900e212ba39cc0830e71483e1168274a41b0f8c3a64fc58dca04647e28ffea4171b8c32a820d0b5d4826301861704dd481e31b831f8d961c4218bc31f0d4e0c5a902c129240703a408452018cb611f28ebc0d123ad47fe07f800b012947f63cd875ca3f7045401551f98a1a47c28fbc00b012d1dce3cd8772a3eb1e440fd51ed80fe47b28f9d0770ec5466607f9199021547b605791ed0ec547c6077814b02161de43c251ef874a0ef28f6d077012d47ae35886a3063947a620c855b0a49479e11681f0a32f105c8cb51e585d6478e17791e1845e07ba8efc7650ef2042a817c03b205d476e38191a10e061bf48ed91dd95120d6c4fb51db8e061bf48ecc36506b2286a8ebc0870151300629b85311801475626887ef10b546f640786eca37746ec8de51d394220da45b751d18d761b3c376886110b2209c7a98599239f17a47e551cd8ea621628e5c083015d47263bc81089c6b00bc01980311c69471e1f58dbca38b04e41774d519b5235442d18dca8baf1d2c3df85d6a3870c348e0c135067d46fe8dd8a63237b0d7450c51bb86d246e61ad8b88a36f1af43648ad6a36b1ee43bf51b3a19a13da8d8c6d50e2e3f842d251af8d6613da8d6c077067d46ae407887aa353072c0f151a7815e020c66f51a584d207ba8d1c2db1a8146861b4835d06ce279a8cfc03b006a11428cec69f2009466e329820b0b6946663b68776a32f194c30c519584963e9a8c9c21d0e9d4646312916aa31f102421b518d8d9e1c628c5c20d064146261228fbaa30f21fc43990130e3217a43478706a30b18dc38551838d9e3eda8c0c1db0b3545fe32986e107ae16b28bec1e10d8e166a8bdc2b110a545e625a86cf222145de365870a906f1b7c32c8836a2eb1b444295173848209ca8b8c241052d45be1208618a2db031404e4511896a14428b5c3b70b3945a615d912ca2cf0aec8678fa6a2cb0ca43775163882e18627dbc7071f6e1c628b0d0cf2009457e37086b4a23b194c88e515d8bea143a8adc087005545663158706a2af1b842d7515584a20d4a8a9c80f0ddd45463a98868a29f1d343b2514d80f201d4284514b8d72429a8a4c61704e5451e09e833ea28b01bc258514385760baa8a0c6dd0e5144fe3b68748a27b1b0c8538fb9103d44ee2f58706a273104c88b513782be44c289ac6370e2144ce32d8618a263104c29f8522a25f0aec35a512d84964012895c3ed044641a68348494a253202c43f87189ebb1b3c35c8f5ca24f21e43a18706a24b188c3608706a247150c3885121848a3e9a88fc4b5222144761eb8476a23744542be511987520eea88bc639014e114a888c6c30a623d7637a8f5d0a1e21e48885115903620643a18f530e0e17a438a51139ea6143c888c5f10e29443e2db83c30b5944364058510a217057c802510989fe1baa883c74b0f7e1742882c6550b59440e1db84d108661f6c3f94e999d363a6422f8e128f971f2c3d283b8a203133472850ff8d86429a3e3c7c700b943f624383b71e391fa63f48858a1f7214443c50f984960a6a872c3b721c943de3a1885aa1eb) (ReplayFast.packedGroup 6 0x4bec00382e102fe26be8a382a307021cd485b8729032e066c86849a9823a480a2e7c9a50e2e26da089c6a30d620c8485b81132195171635186b10332064c19040078c6e1844139827525f6163434d870b26121ac400287110a86163c1df930105d6492c0bc8d191a3a34a41c48d1b0b1a0a8c14292f1219626944d785bf1351001631b8611238209d45f592fb0d361c2c38885270a861504116800505c2163c1df8007072e35b2003c38d04a62fac2c686370d361c2c9848611238209d411692fb0e22149c2a18541000a05cc17084310546001a27dc75903821d32218c3971af5001e019858d25e20fa41cb8c7f1a0235ac062808104fe02546a38759008608643a681c1185630a42df8c2c800b0b2c2c69309037e163c1df86b10d36094c0bf92eb05d60a8c39a9315000a320c1f4838d190209fc27d80bf050a31ba002c7350b1e0efc9758005199a001c1c68cca800f0fa40628735238609fc38f8cbd198a335c020811f04321d3442b878d08560714668856f24360ffc6694005818a050c14e858f077e163409280050eb241dc3b780ff000e03a41c685cf25e20fa421885c50e91173e6c291c319d5001609280c502860a742c783bf012a0014005807f01fe1dc41c693170b9e311e1428ca88b9f163497883e908621d3c2e2c5c50b9e311a98bc6a30c0e1ca40d38ca6a62b1a8c3038c911b4633640629315013a0254215807f1b7a32dc2548475050a1ca298ac1250eb21dbc07f80e9071a33dc8e18d9089f731c463d8125008608643a7877101fe0e340748c81238631ca263c3ff0a1110c6978858d1892303c5db8c4f098e18f42048515085610c427d5313902a2022978c58d25e20edc5e1930f8b722ef2978c5c70b760edc5dd51c18b1a18dc34d870b17d64c2438885430b1e0efc30893010d6205d4050817d04d20bbc978930f261a0e5c8e053118b1a4c428e0c58d1af634cc8e082db26232b0456285bf15854c3e34d86b105de4c341cb8cc8a61b1abc35882330682018409a80f71fb94bc65f582690c223fca854d2f11b460f946de4d2f9a5e42a46a0530b85b646a2984c67d0bb92fae31b869b0e22150c2c783bf0c224c0430386af0d621634139826f02ea02840be930517d64af411882eb0bc6019403b8fdd067e03dc1868292a60f04b40928cd297d70e5c9838607023604b408f812519a632f428484e507fe138c3438beaa60f4c1c1cc8cc6a60f4c1c03c8075045e14246b684cd1ae54c1e35786b10b221a6c0f882cb05d64c1c07b8fdd00c24c2407580e919bd4c2607f876b0eea0e6419f8ce705e60422983c399071a470c6ad53058c224c0435786b10b1a164434d804b1f4a083c7d88fdd05d60c4407b53038622083a980c039006a09d297fc0c525fb020404a52fb8b22479a97cc13b0a114bde06780c119594b4e0cd829a95974b4c56552f585ae0b5466151c58672471419f4d2f843a086469752f3806600c469b52f187da0fa46cd506b839641aa977c0c5019a321a8ffc76d23fd4bb622483bea5d700bc0198ccc97d7181c307847717d6335a869c02f21a54ba61709024a5cf36f42bc8dcaa5cb010c01f8ca09a8b35146b382151aa9351611082191a894b8e6e48d231a4e15b46904dc99b9236cc2b78db89b9315e42b88dc8a5c3334c2bc8cd0a5bf05041fa8508a5bb1dec0854beb8b1a33646688cc7198a1984667845d0b462faa96dc67f21e54b66038806f06814b5e03b807906814b5602480f51fb9496630d9258a5a716e456752d1817a1d3a0a7c0c5010202540a781c4a59f0ca453752cd8b1a08dc2f18077068140962c8902498674b3461485c718654b362dd85bf18554b2e2cb8d1ca593047c08552c7808a010467652c58d461abc2c6858f09f213dc23783d8a587377c6e686e91afd4b0638f873495270cac54952a9a57e34949548d22a57f4afc2bc85771b8d4afe6da85751b654af62c8823103e1436e31283b721b54aee6d284cd1b994ae668e84cd1a454ade2c783bca56b1efc3a552b3a0ee02526e0cdcd1b8215e469552b188824abe1fc83baa55b0aa411b8684a5570bec67052a98ae63482442c03711094a9e35186b107020c6a952c3f907794a8e1fc80dd088612c290ccd7b0736359a8e0cd330b2e35b287dd0fb1f9541ce06e9218a057037425541678f221cfa0b1c16702c63f72812c22f03e126b61518684910b03cc0448fdc8b571cac81244f1880219fc275c0e3095d0c5631f86cf1f95075e0208e0f0086385c0228e2103ae0c541888e1b0b56139471284f107ee0fc471584eb1c3d13c60218e17008a38848f78e1f09e238ac275c4eb1c2a13341728e0c8b57011471085ab09ca38922d5c2c71c1a011471084cd1c3e0fc402291ef1c410c560228e21062a16ac8f78e1e8b5716ac70680451c4213942668e248b570c540228e2109ca38940eb80431c2e0b1c17282e31c2a386c8f78e1f09d638ac278c22b205513ae374859713590c560228e2109ca38942768e290086385c1e883f707e60fc47c68e2b1c46387c70a856d0b2e26120ebc0451c4213942788e13026638940218e17008a3884024831503ae16ac71583d1032a38748e091471c360e3c3748e19110a41ca0ebc0431c2e01147108cbb197213ac0ca81d71c3a083c8e0c227045238641c78e1a862b010c70b80451c4232ec65c831509d5))) (q (q (ReplayFast.packedGroup 6 0x4e417151538d9e454a825c5292095494e3639252a19f1c0c867484f8812213a9d0c0bd274142460779090a6b303bc9ac53d1823e0712910c237244146ee38291baa1cb1b1487252998c7e4a629cec3f9273941c60249070a62b030c98a4099818e026298cc0c326314c361f4930ca79f048c085530b84264c2a956c63325594f3605e91eca457086491546f58a621bd2878c6d121e11d462c48750839f162c0e743a38b120e8a9dcc6db27714ece06d93b2a353084c8d452518c364942911c1392445466e371919aa34b08b48d250e18daa4382235c6d508d520b608e882c8b4b1b542d248258dba20920ebc03f03ad47be1f891eea7970fec95b521f8db6487a1d5c3f307553ece1f88fb2844b00e411253c98cb602e414d483b8b0e20ec38b5127a24e4a629cbc2bf272d4f1e7f4905502b240129e2c3290dd945ce1519172a78707240e3807aa783040417753bf882614fc29053bd8a9e144a9ddc6e30b694ee62b1921ea76f100c2845061846641829dac3bb004a02a29d9c22d04d20ab29d8c22d03d94ebe200867f046a179a3d6c8510f5a0c022d9c6e10b654eb602081230e994eae03c80730c9e0ab20f2c1cb03c90a3e2b084f4801f0f1c00780ae811b0934147808ca753196c23d53a7825e1d329d2c6330d0d4e8e306861709014e8621791eca73f17f4306826ea73b00ec06e844300f600841dd536981ba4da27c5c2351f154e6e07084b0a73319fc2f25397857a00aa9cac4752727035c25553918c9a103c3188618a71f18a42048533086541c60999070a71b1b74851512f8e0644ba9c5c659070e1c8a9c4c543063d4e1e8778fa1270b056c9c1c1591fb94e062038432a6ff140429b86ef0d2613429bec58f0b1a1abc35184f326f70fcc1ec533fa39603bc99f42998ec21dd4057800b02110a4614c860d05214de65758f4917014dde43888270b394dd631882350cfe40bc22653738a46064428e48778ab221da9b8c14b0f021daa9b7c3e5074211741e3536d8e9e1ffc283536ba0ee4cb29b4c44301514d9e03f80bd012d4d9603c8508a6c715a42868550a6c3072c0fb535f80660f943a7535d87ea01ea9adc57903894c560419314a6b300b4066811f00824d169a2873ea6af0c4419f53558f1607129a9c3f908860eea9a8c423012d1e3e3a7878f03894d3e32e84a8a69b168c0fe534b88460eea00bc3ff002d4d2607f92270ed509de09f850884db09b43028276802f04fc0708016a68f039c96453458eea042a9a1c109268311fc1e5533f9ef6042206cc13f01b14cf60a09322a67705f413953398f920f2a99bc07f01594cd61d283f107754cce22184aaa6631e040a5532f819210ac04b532d8102025a848c11f2122042a995c23700f54ca603f80bd015d4c9e0a0833ea64b0e841e3430f861e0c1c35a5323846e0d02906c0452419005e00b801d00f5005600a801b00f547fe83b91fea64310bc04b531f80de01cc284531d87fe0384255482f90a220bc2d4531b846e178a171c10505be0b8c35a531988c602ba98bc3fd07794c5622f80aea61b0e842d183c881b300d406c807aa3fb0ffc258509b8abe426a844c3a9077d1d5e8fe87570a6e42228fec5310ead026e04d91fd2351026612d8098805301bc03b84af0c6212aa013c029004e0ef403b810483cf084c0e581e6a60b12bc255863108a93e2e0718f8aa5eb020c05652d58d9607c2667ccc50b46333a7d2cfa504fe0c6c10752b9872e0e646ac5283872e0e346b5520381163f728e1cd0b0af2341a8e0c4b52505434e05a809099af2c5c1b78b70999735c4640c5791ae530ae97a8d3305b633223dbc0bf19590dae3308d20800f33040948d22800b18dc34d870b0e221a8c35786110b1e094c2a183bf000a001c1b58d1d0f6e05cc0be8cfb04e631dc04089af012a348405e8681243612a464e83ff07e611d427947b7800a0dac00386370d361c442a1870b198230ac3db82cb05b60b5c68990251a3130ae2c783bf1a3a1844129817504e631dc4d78d210d02486c1ff92b8935f10ac064809c8f6f00141b58cc10c6e1a6c38885430b1e0efc68e870b0c22163467d817f01d602843db8d290bba19ec9848d2104de345c1f293050462033c68a85e3008608542018d230252434a3dbc36b02fe028400286370d361c442a1858f077e184498086af0d621edc4d780f71fba2fae03280610a1126be303860f0d6216342c8869b009204dc27284e31fba142468f8d27022e01e41ff833f041e348423b82eb1a2a11742d18aa08f6f4ae4660436b8c6e1a6c388861126021c2c35186070d5e1ac437e816f02f605e413a8273045a4bec4d782ea800f001431b869b0e221844980870b0d46181c35786b10dfa1d643b7836b0f6e09d4139822d25f62fac0b78179135e001a5f5c2cb19f605cc660815317d603fc08e92d519c12fae07380e91fba012467047b782ea05ec67d436b8eb21dbc00286370d361c443828beb02f602840be8cc101d60dac68c875d85ae049c07f436b82861844980836b204a4c34137436b998203ac3ae87b70eb21dbc358869b04a60b2c17781eb06d603fc1a3811d1a36470c6704beb97d6050c00286370d361c4430893010e161a8c30386af0d621bf413a827318ee001c1168179135d2fae0a186370d361844980870b0d46181c35786b10dfa024c13a8273045a) (ReplayFast.packedGroup 6 0x4edc1538279205e4dd28cfd19f06ba30f2a66c64f27b1532e1fd8508a9931a7427e50c7894a129c28490c700f551860538184a33f52d4a63499b893a26562b08fde92a718c401d8035296e254a4b5c4f709ea1aac35784bd09760134a304953933626544b589530d9e4442817c631233e1a0c7c9902f09e6114435586af0895531e1ae94c586b6293aa61cd951b2e1862a14c55d285153062b18724a97f1b747fb517b950245ec57054bd8dba4e2a851c5b721413d360af8f4c9fb7155c7ed46df8dbe0e1485154bb86ce407454050439fd2410a9dfc157277d5186a308618a87321a480a886f0fe221c43ed84b51c820edc0a19439231d52e635e916509a22bbc1db8b10a3ab1af48ea9164a96f12742078450a96b0a8ca1b54b3893a103c88b4f47870a158c7a354b1962a0d74570513b896a3fbc3a18e410a2a44ec5d7534981d204749a454af944228042608a46a95352a48b24f71891a15247b89492a95b0d6c4f654ab84823f0aa54c85924bf1b4c92f51cd8df60adc36991cd22c9524e2949492a94f0ae4081833505d545be31b800522dd0f061fd83c0907f20fc9c054a5828a051ca5248038a6a200aa52c4b50d7a0dbc15b86d322ca216c42c87ef27fa1eaca3284d50b12162c180830300861cec08e8970a4e718f42df86d124e54ee61c393b8a947158c39454958a6a140435e94490b8e5254413869310c21baaa50d1651611527e2b1942a9007121c2a48803103d52760aa8874a9370dfc874549986fe4652a4bc1bf02fd525635e83b721b25122967c32b259d524e2a48fd0a92316dc8bf548f8dba158ca31c65928c545963699164a91b52345b550e5896a4392a46cae109822d9aa45d2d721e95226a4485350a5e2d62a44cb3b0a522ce2a43c05f005552160af9168a9071bac2648598a903161c322840b0bf551fe08b84bd01ed49b643683b724d945d62c39174a70716ec5e0435786d228720b2c6a305820de41ab8165216e4e0aa3ec1352069140e28185050f1d51ee15f94798c1e1ad215fc2bd057d51de1068c1a9da7502476954758b2e0ee2a39c3ed0e9951c62db886ca8df0edc9c0544f8702513a8c4c2c106ee462239cc7390fc551b6a088ab2898b1bac2629250a8d7012c02685b4a8af057c9f15409a8ae3b6a409c3b128110c164098811060a1d3aa34c0af210342040e24305a75a010c1824e93871e0e6c749546781d603faa32c02f0066135a3cec5530f3a1f8aa31c3870e51518612682490055517e2449380a8bb10647ef50d7a1ae1672a2dc0f909a951661c08fc6a8af0e447445263a4c6463aa2ac35b14cd1a5626887f50d29514e2c386450bf5514625c86b4a31f14bc8c7544f823206daa26c2c5005549ce9398fe4a85b1af4a16543b8c8250eaa25c65b08321862a24c3b724a1511e1c08320a88b0ef42275443841a0c62a20c20d06394fd690593f51e913cc631a93889c0b3cc42158e04a87f0334848543da1ae135aa1dc4890cc5205e32085c70c360edc2449251102e198aa1cc4d7012603e40c3543784824062a1ac229052150ce32a9156a8630d6c1ac89f8a43f0e1c90f542f83ea0c8c18c542d8b0e1b449fe47418f361d029f3c2bd27cd450632c838722813b3e0fa83230b4d203611c85fa8f6b03cc08245f78df6201c40688530f6a17dc1a64e418a5e3b3a71fc065077938f671f8e3d1c814f9e12193e689831af41db84c1249e4942a15c65928530e0c7a3542787320e2c7495425876e50727ccc6311f3150662979418a2f71b4c8bd542381b602a271fce410996133c77c4e3d9c7a132471f45178816145a811c641204501be038806f067d4fe69fc8ad5064a2cc29fcc32927f10946128884b200931466338c510b763172a10c5c718c1506636283b728323b3e25a8ecea01b0914806541f904e1f6c85d52558c364952767c4090a293a3676783991d19507630d85c724a2205c332541b8ea62082a0cd2690b39505e2fe860b08990e9e1d383bea82b08cc19f5413874e0eeaa08c37b2329501ea038ad7064a2ccaa07c04d07aa00aaa06c60b0a49502e2dc8c64a813120c2274457841a115a8c5c23505593c0e371918a9df716fc6264e419e0639042668efaa80f0cac1948a78a80b038c156540380964192a00c24b27ff05541a945a78da218f42df85a70fd21bb29fec6f9096a21429fdd3c50dda4fe61958a76a4e749cc37553f7867e0bb21abc2c106f20d5a7efc65b1fbd4a661b99298a303171c35d861b248e0c5414e887d230209ba9fac23707ee179a9f9c6330d114fc6755825f1bf1495e34b92569fdb0ae40f48feca7df0834371920b063216dc19186eca7db193c15186330d0a09bc2db81db0a3d3fb6124820703b1147e31186c10b3513062e393c4857f1acc15f8fed0a4912fe25f8f870a3e1484260841f005512fe25f841d0a394fae20980a70c7211529e2c6d327894fa601c806b006e01a419f82e6a7cf07a40ec53e582aa4f8e15d90eea7c3491c367839527bf171c8ded1bd0629491e31f861b062a171c92350498caa482c10685b720914f763278241054618cc1498fb104dd4f6e122926ea7b309043198618a3cf18e495091e704e549d693a8664a7af055c29253d5a3560c529e9c3270da61bb2417c587105d465e2c69196a2c31c0c8b0483b8dee20ea893c61d224d026e109809a85c7)) (q (ReplayFast.packedGroup 6 0x2360b287130e6a0ae44cd88a106e21b3c5168643011a2e6610683811ffd02360468a48945b14bc7e588791fde3eb4720881f0286151c0468a2d01722bbe1c08f6e956f0edc55a499b86b20dc455486cb156e1c2c5ff862f0c6e300c4cd8a38956f0d6455488a10e261af439a835b14721b2c31787110a4e2ffc510c625076e18bc37e864f054645bc1208405241209cc0ed809324ce45aa450c16506b22a44365837111421c2c5d3862f0c6e2eac510899b8542491a450c16517321c4c39a899b15de22842c28ba6914305941b882b711422ea43708f9a933705941ac8a910e261cd41ad8a21011b0ae4365862f0e220234151824126760baa322c31302ca1d5c2a28d970d7a059436787130e62375c1b88f151ba61bdc5ef839d06ba19147e583150c7630f41c08ab68c8b12d443d887910a60d2489d43ad86ba2eba189c99b291e2dc418983ad0e161b2c322442187024f721d6c63706b62942189cc0906262c5c15b835b14a21b4c39a84b50df205945d886bd0dfa0a8c327916f241230c40ed85850c4a506c8b543138c8a1cd460484b502ca2ec429786bd0d960ae41ad8a511fc20236002862f0dfa0e04151864f22de09048b88293011a02e41898421075a1ad27f0c2eb05d230c407c81db076e1894a1e916a9b27202c40f499ba91e266c5b84d8397be3fd255bcdd527b20a8c9048eed03d60e541cc8f07228e3a7a4cbce4f1e761334791439da98e474a0b2c39d02ca1eee29e887685170dcc4508a47132e29220b2c39d02ca0dec2a1949c82cb523c6c9839d0f7618d40b2837305160d641588b591142150c5b4870f16ce1b844cb87348517523c6c9839d0f7605941b9863515022aa414582b71142150c55c8ab70e221a5c55a89978b0a3e6a3ddcabf06b20d945b88a51211a406c15187348a0718d42a187110d3e48fa0b2cd9302ca29bc1ac8ae0873b0e7491d8fe0873b364c0b29009162a0dcc0b28d93162a4b3ca4787310672467c0538df7005a3f8480d829d20121b3c6be8d810d7a360c4cb8c07157a12d415894a924be1eb43dd8859073a4fec06285029b07364c8cf90090d9e0594967948f0e620ce46c18d7f06ce2aa4888922f15392c565378367162940266c9948f157e0d9c6224fe19b263f847faca8106ce2dba7f0cd9317bd3f460b4912c9f5b153c7e845038432140a6c9d4111b253eae4298fef22b93e6e25a83290d9e1bdc35e93fd0f5a216c0fa90a32789364e7c18d9290ef104c43b4d939f36523c7988d9302ca1af47d58ae116de45e4a6783730a62151c5b3862327c23fec5b5929716d13eae1ae8f3106e2531c7988c2f0c7252d4120918118793e6e5ac8f311b2f0d746034d93a91e2dc4a478f3113370d7462249138c423f22468c80f27dd20be1c093ee8fd3103c24e8fde8dc71b8c85045f782be40222d4c3811f5505967c181648a2f1c043278f9a82cb40740b2428ba91e197413cc73521190596a4782790cba1cd4846816484f309e40b286e50d7a1fa4367851716b224545b58913096a193c2fb836d023223445b4882f25b24b5ca4585a90515254e2568fbe8b531bdc15786b322ea13dc43d854720790a2e32181190dca3ffc0fa8229040e3e747d4813d0516054c86691b309f2151c1e1903d1fc216a2145c5430c6a1bf40c081b301460a2c86680f7208520be32181190d9e1bdc3728fc7062e0abc35981f522ea20bc43d83c31fae40f22fbc64f15020cac489891502ca23442fb8b6891a30e0408c86350dfa16347a48f0305860b14a078fe91f5917de38b887b101e43c45b3451786b22ae41b883591552254c19184b5070204643678165291e1af4468899b156e3d2478183d7055e2a74a6885f70a2d266e1b8871710f6203c8788ab491a3150c1b8835912a64b5c96c88d311a20e0408c81430692228455b920b1e923c0c2ed932305860b147d4813d281e028c0c04953870204647e38317055e083455b88a18e2e50b443c47e984f2523c5b8864586b22afa24dc5bb21e21fa423542799e62059680e948f02ca09e41c0849b0c8a2dbc1b88c448c8b059413c8381093619141b883671501191613c948f16e20d8455f449ba91e1cc435e8d930936301c5b78abd188a0acc367831527fa21e224dc35d297509e680e811905720594a4786bd04f20db47ff8fc703ea0c8c2d3849b1e062da224dc36d06e2254a13cc2b902ca1af413c8645291e1cc424d449f8a621c1a24dc561081e0ae437283810cb63f7c85b8d971ffe3f1c6ca92130936127c114833500f60da44504645a91e1914a6749539e0630e2322c2b902ca1af41ae827982320e047ff8fc71e0607d419185a7186d059613c8165187a0d9c55c416584f2523c4a986452192012c38186310c9e4024125820702c2059480f46458c8a103ca478bdf299d19164cd864497bf0d741ac8abc8c8b523ca6786310e620e04322835d205d191632794c70546409c120868908ae02aca61848306e231146048bdf187219147fa54d195522afc2a78a9ca33f467c55e8365149d467e1b3836913dd09e68cf8279203a2daa810c64f204109e6a47919f04f2103c80e94cf96b22dc48bc90c78a9e2d2a13cd48f12a6467c398811905721b941c08fff1f8e42dc1018335282245e42a390c704f145e65ac8b6f22f22dc29bac3fd256d40be85f8c4484f3193c31886830d12) (ReplayFast.packedGroup 6 0x17d49fe509f8b0a454489250438092011c0d950398a1213e2817c3d51f0d40b625c915ea03f101c331910f08cd406e3708559097213f427985ad201b04449db4ff5880212aa7d5c63f224d335e0ab8f62985f414c5ee887b0bde214a60ac6bd21cd131608c86e50d3a1a7c2624c038d9e20f25efc6cb22cd2f7637c871510f63eac43c4b678b1a17746ef44c586a63f1a167c5c70c361b3c35e887d10f61314413880f0b360b3c3764b4b90a6201c28744c58b8e161436786f70d7a21f443d8827101e13144294b159fbe185c14b4ab98c4a45ac43681db0b6e4e7c3424a9d849a0a6a524cf6502de3d8a425c60d04e5130e29f929488d71acc161841d0a490eb68e7870682bb057420f8524873b16ec235435389ee4b7c27e41658a7e4faa08bc69b044a0ba2046c3ad011a130c5248117153a4b3c2618731067235fc1d6839d011a059435e815f130a3d8c58a86d306a612a4780884b06ce2ad65d78bdd091230f2425cab915210d4e122835306da0b2491687010c664c04425836713323f84810484b91a62a4455e8abf109618a429d8c02953b0e741d6808d058226160af90ee89870e741d68245011a057c1be8352875b0e7454e80050c6e0eb44c28ae1156a2dc41b986f70da6045c0b28b3b011a1c0435e824128962d2c3238fcb10f6203c8b28b67291a161451084c322f52ad61d6898502ca2cec04686dd0aae2a742d5948c953b045c1d68ff494df1b9425c81190ab213da4c2c117075a2a0419581651676023425c839d0e021af412088a1130a292c5b78637000a512c5a5842116d6205c5b34a4b8a76427a4c2cb710d9e1b944378869101e3d4c37686ef0b6e13fc9058b69207a151c60a43ada91e0eb44c28cd70df6045c1ce808d0e021af41208a4b0c6e0014a258359157e29bc54e85410d9e0adc323870f1f962ad439a887b0b0a2884407885309864592525c11717bd26160468117073a26145ef87ad8c6e1eb2161c2c328991eb621087350a821c3a1d6c11702ca0d645484117811a045c7cd839c822f0e740469457291e045ca5886d302ca0eb435e87ad16de2dc429d909f0c520dcc43788691ff6203c7a98b69278a3f2c2db864722fe292a3d6d48f022e52c43698165075a0e7404686fb06ba0dbc622900d02ae3d8c7d78bdd0c0610143238fcb185e1eb443e500da91e0d74622811729620adc1b786fb0da6023435e85271eca2f743238fcb10f6203c8b284c310a616146174cd786e2335a804c527200f055c6e943a7874e4224292420b817e071208bc39d0572023425c86e502ae04647e085591f5e13dc96f83f50c06185c20f831d10924be4980820b022e503a7f3c24127d90eb61d68b3a985f2d9c1ae8c2e933718944cd4fe18c2e107420f930100553e6e2a092069ee7182c5d44ab99572122454e4f6f8aba437271ed1b50aa1148620c855b0a41374e2ac8f7c98630dec77b4a4b86ba2d2a516c5091c791c963928a2d0e51045e08b80f6873b02341ce8c31149629262a08a490d3e0c4a618c39d011a52148cf4c038a8e3eda5d4c4b90aae1492525c39d011a057c25c86dd0aae1494305900694931504524869d062529260af8541200a185c291439d97522844525808d0e2629241ce4bd981720f5c7c44a4986ca29245404ba9811a292c389839d06b20d6c52489ee962300e401b82ee949702341ce8ba9162202340b28a4b167628441b28a810d961504386872b2919292e046816506b60d644f785410d961c44a57862f14952ea61ce808d130a2c465b88359157e29263658541062528b6325873693370c8c1db86bd10021fc48b5886d03b61ba417380f909b1261604688a18aba50aa046c08d02aa40e4046480d8c8620ea2c4d0e30e310d260468349291e1624528858b82aa40322c4c365157d0d26a08808c86271c348168710811b0d240b2808d16760c4c2c58a11101a0dcc2c48ae10d962d9c21083b716d618fc1c5941c901b02342c58a110692059459d8b5929120c4c35e880d0c7e22845b5480d8c6e2cec20486cf101922865108b66901b1bdc7e5887d16ce1eb63ed88270b0a189440690ba8b170d2404683130d9e162c1b98ae10b121b2c5408b6724a616dc2dd920b16d116261a48165011a2cec5ac83130d9e1c4c3d6873516d61c3431f85888f5b0234189837315c20d240b28b3b16b21b3c31787110b12190c3238b6920222d2a2c4c37315c20db408c86450a8e153c5a580b90b1205bc0dd46459fce207a2c5c313011a2d640b28b3b0b16059459d862d08121b3c37b86bd1f9621f44138b670b0a0edc2ce82570bf5162e321864716d22d2c8088ae106522d9c1db949123a10d260468b5902ca2ceca4486bd0a8a0d222c4c36d06e62b8408c8f7286932dbc314870728722d9a046c3130c8a22841ac83710d7a266c297835b011a0d2438586cb13de2ad4510824123022ae21a4c62f0c6e292c523828b862a40fca24408d86b60c4c322808d0e261cd44cd88a10a5e12d435e83490bde190c323828b0b120dc436786f70d7a28841518b1117b202e419482b70f5a07d47ca4589944230a2145ca0114920adc370828a869314bc25a83710d9e059435e8fcb10f621e43f887af101e3fbca328e41028e05141a493fd0b0a16242c58985162252e400983290606141496e408d86261c4c39a835b0c8a0d64046842113dd)))) (q (q (q (ReplayFast.packedGroup 6 0x2e045778ae50dae0dcc7b18b5d16d2152c2c454618ac20a3c23c83ff027e128c03d545da2fe2b729fec6870d1618bc398506b842641aa008c7790f42004294fc1c520fa26a2923c3fb0076011c06a9060a2973bac71c84cd1dc144de74b8e9d099a38ca7afc3931ded360606d82ac9afb21b41db92629aeb12d426847bb8d7a0bcc19c832906021eec398808d1b0235f428093d31aea52a44318367096612d43a28b8d13c22794613913702be0d545e68f6304a2149c5fe85471ebd35d604687bb15b20c04545870311ce2394179833906524f4c398885b1afe3fbc3a18369229648d44fc8a990c3a091494f8ad327222acca498aa68f770c043dd894ba01e2a2a3ddc7bb011a4f4c42d8861104e0c043f785350a021af44a5900f16f1252e1db924723211eee179833928ba1eec046487786ca28a23ddc2b10d7a0c0436993d310b61eec5a3894b129e3d345d293fd0b0a2ee23ddd3d310b60ac435e83290da618d42a1870f0e6a21dc29483650f76518243bc6350e1e1cd46ba836527fa21dca30d4b5148951761808a8b153223944738f4d0c6a42342a18ab30e6a023425a93d30a5214048ea885b07623fbca498aa7081e12742264f4d908215047a6545780261e1c0a450558c6244b43589055204140a624e864d205144ce1259132a89b147c84c9124a897066414a41178d62045a810c703204145ae362916aa8930fa4a3a4f998e023e62816c701205946463629190a87b1b74a604a4b8d86292aa1cc631296d45be37e916e90db1b14436517d8ab651725ebc62722f921062a0815f200a1a7c5eb8840a7cf010c86f53d98b6e16ec2d68c64a71301c42f35381881214ac21a527f8c621a12938c62521cd493e1ff84aaa3a318dc38751cd893a11da8ccc5470af5145628a9124a1cf0edc7b74e478992391a829c5bb182a493c7a750238ca6474228ac5bb0a293f8605c8f88907f101c41f4f6f890e4e025ebc6030e2128f629a8bcc897f18f42df84be902f190424686628e1b18f43314695810647c228ad0f71e9d12fe93f8f4e869304742c04301a91e0d241b78329069a1b4c15b808d27a6145442c835906ba0d6c3d583030602041c0fa84bf15b227844f28c2714ce4f9c31984b90ab2055c7d782bf1fc2040407b458181d2466225fcf81069218bc15b86d306de0ca404693d310b21eac18181070602218c3a28861104e0d6c1ac85150a021af41a686fb15664e2418f8ba50a4e12fc25984b70d2a121c5eb85610b011a562c192c90efa1e6c8d49191182516068af8c1b182a304a25fc69518250d263868349097e023439b850127a614544308863102a1d147b7835d0e6e2f5460f8641091a43742a385810732199c30d8c10897f0d24386834d147a023428093d310c2218c1ae835b102a1d146358bfd14ce123440b8547097e149c29f8583179a0e6455cc61f2045205e2c0857b037e14d45e6815721cd12fe1ac8ad913ca278425f824303d23f0c40b4a3d86920d3404685151479205e5e6881718b128f61ae8c2686930d341a4835906b6523c39a8a3d0a820c4c38786370d9627e21a4c34d0a1614541a4470d8e1a1cdc84d832906de0adc369808d27a621643d5830103ea0d6c1ae83590a2a1c341a68c2715b231ac53393e720a614fc55c505393ca27842ad84be95732f342608c588e1b0d34046835b0a2a0d6438687b30a82426c51eca4524262aca386c7b31eca1c323d9d48f0e6914569e9885b0a020ca435e86d3056e14a4a5285148e1b1c3c38686370d960d64a56434d8d7a1ecc9ec90530a8e0dd43698fcb0c7617bc38b82b7011a49c42808ab9069a0ca49e991cd10b212cc3d5835b06060c0408381f5147a457e370915e947b28f405c942d848228fe1518294869b023493887b3069a0dd49ec83150e261cd41ac8a3f24262ab255cd3d9011a49c435e87b3069a0dd43698fcb0c8e0c545e883590c5e2a6c798831f171e149c1ad8bcf144228aa51fc7b306ea4f6418a835b147d1ece7c0834d86ba0dd49ec831520a61c5c35e834d0a8e023485f93fb24e24f4c05c8c1910c242d48bf8827174651c4608434d86ba1af49ec90530a8e0dd43698fcb0c8e17bc2f983150e260adc398808d27a61404430885b239a209c3d984b3069a0d6c0a185250c0610642098bf5172a28d41518ab917cd4fee61e854b183d4fb684c8706a7d70a8c34353d9a7b20232969c19d25a54f767838f010aee3a424d6c6330c9e26b29ecc87b101e4f4e28086bd22c94e7e326847aa67712343335323891e187c333527d891a2f1293dc53513350eb642d88590e863d4c1d651638c9a458a3a0c0310e82079a938c6d30d7a30ba933c6cb0e19491e16d84d8a47f158493e523b8d7e4f4a617c2b70df614a42a584b5185d454635d927aa2231bf48884953a2a2153c4a952138c6e45da8bdc65b22f5474e7bd92f4a3a30f5c80d51cf87de1d328dac617052941662a59058a2f702e414a517982a200aa8bac501011945c62a68f5ea2bf0f5c27e515d8a9a12342bd51518c8e153c38e513b84820a52893c6030c161a12891c6490b6117662ec86e10c920f442d646958b0a0edc34a4fdb814610542294f739ee63f6a888c65b22dd40b62c6902ca21f195493850c9803a4322873c53f28c1438e30e8706a193018408250bb84663ea2851c635224514567f784b50a2a) (ReplayFast.packedGroup 6 0x18fc2a58c2f179214445fc840b091a524c404880b0fc2205443f8467102e40f41e185b7221e3182617c61b0a520edc204881f091e42724abc6d7185d144639086cb1882152c633863f06fe14a434f869b0d3248bc5318fd91fca21147f7835b0a22255c5c44fd98b6e16e48bf8c6096ff188c2988f6d28222d4a5b4c63f20252c2625a853125092bfe7ec945e8e431b2c3908c6d28220d745c5470d8b721c323f5c38127ea42b2390c6cb0d2e1cdc9c545d1896a14a42e845658aca1c822e8c54925090e162e8872886ff0e141bf87eb06d24f9452a4957828644b23f5c38506fe0d745ba45d182ae50321c2c37f0d6e1a7c1c28ff70d9e023429b85010bd6174430e923510de21cc40787451e9e45742db920b29423f448118afe8ba30dfc7fb808d0ba248d42f486cf0fd62c2480e8b688fd71b3c28086b716fd17467fb86cf06fe02342f58501070a1adc437880f1e9e16dc2e8920b2941174635b8ff70d9e0dfc046850110de203c3778f4f044616dc29b87f117c221cc3a288691ea60e142cf920b161225ac38a857b0256191c06683ed0ba21fac02e902312ad441e1bd8fa6a1db187491a50afa2fe19ec88e4aff969a0c0457f500da2fe48fc806915e9fef3fdc1c2921f0ac63fde8578b5d06f63fda857c3811fed3ee67dc8a4aa15b1a7c34b9442a0073c0c2728f489fef46541c28b5d1f93046434f8f029f8b151c5be4f75872a19925f0c02f006613625c0c3d309f92df634f869d02be401430b852496ef42b43b54af18c6240821c2c08d070a2bc45bb8b7d170240745bc4b8186ba0dfa5becb770d6e0dfc28086d1203a2da44b58b7d20792da62f5854d06ba2da25bbc6b706fe14dc28087230da22ddc3218b0916ff1c544b58b7d90f6203c9434b778a6e314c59093d310b61d0c5259159177252d452c4b098a9a2c225b4cb5b19ae2d32584c37f0bd61adc58d8b0919ae2bfa58dc53727a60dcc1d64af186fe1a7c62686cf0bd6302c5788b1906023f441004af1989a1b3c1bf85eb1816140429b86b70d3a2bc488a857b090645f40ab8be1226245c45d94af1934626942a6808f17c10e1634b838516362da458c88370a8e0dfc29b86cb0e6e2bc443490150aba159460590af17c12da61bf85370d961a5c18082011fee1cdc9e990f715e12c6ea15900316320c041004385a93e0e12578c37f0d6e1a7c525835d29362c6c59e43858d6e0dfc28086d10d961a5c1c2886f10d2203c80a86ef06520e1c39285470aba159458490af15fd0e1635b837f0a6e1404391837f0a6e1adc1ae8a4b0d3e526c578838516374564a5a8a128e471b4430e85bf25010e165b9830116350dfe3658b7718b2315434b83850cb20dfc39143858d962ddc62c87370c9631541bf86cb18aa02345bb8c590d2e1ca42ae8565070a30445f38b1f292643b49e943858d962ddc7a38c5886ff0e141bf8b6896ef1b2c62a8b7d163e0c04a088b7696fb1b2c62a86cf011a26cc4d8869f0d3a1a5c1c081192822023c7e3835316ee2f9c2ac8371182212d4294895296f7191c2a7871496d32c7c1808b76969f186c2e38b4e95e32cf41808af096bb2c841808b78969f1994a0e88470992203c8a84b3f8b7e16e462a4b1596c62ddc8728b448bab4ad42ea42cf859e300a572cc03091e3dd250ac81f24d246424b5c5370d861404367911a924314fc7b2491f88024caa48dc4191fc121ae0ab91e88917123430e857b10d61c1a101c6cf0e2908065b4948f17022df410182010a9a1b3c38a88791fde122ca498b5c8917122c7c08b7e89172df4a478b8104061534100891f12361b3c35c871510f621e443f880f0e861d14280853724863d3c377857b22ba449406682230256122c88348518a5a4492101cb4f0406335c5ae45eb8a96447a1d5c2b10d922142101c203169e1584100892107562da4294840f096a2b9436b83730a96081c7e58b7f10fa21e440a8fef0a1e17ac05c91111fbe42d450a84831f922dea490cb3f16d2080c572820107561b5c48ec54b0c89080e1018b4e840f152c80986f510f1080e490891d011f046437285610cb602e41c08aef037625ac58a820704063f148d9927709ee023c1e786b3052e208c18d4fc5827e01ec1fa83ff08f12c561c085611f8a3ffc9e483d3049a0b0a4b5c0b90cb6038406f8b14840308045bd863f0757523c5c04201a8e208040ab8b5c840351c40a1948f1702191c5a780b90ac242d459f85f1040225ac1038ae506e60eaa4b5c201049251c40a1948f1702191c5a780b90ac242d459f863b0be20a6c1b6838115ca0eae5b4854b0a56144c256881c84030804a388143291e2e043238b4f0172158485a8b3f0c7617c41d58ae5041e1b5c5b491790a9614ac14d851306da44a21d5c201291e2e043238b4f0172158431d891d12421b941c08119037651841e783ab08fa185c20d829720ea46ca1d5d48f1702191c5a78921123a02e410081190ac20e040dd9461079e1b94a38863b09460eac03d9179027e0a5c33c896a840351c40a1948f1702191c5a780b90ac242d459f863b0be2247449082a516d245e48bd829704020db49d18b5d0a9614ac2898fef040621e440e8ae4a74702e42b084191f0e0f4c7c45179a91e2e043238b4f0172158448e8921049a09249d183d322f151c6a478b810c8e2d3c2b080b9216a2cfc05c8561291e)) (q (ReplayFast.packedGroup 6 0x406c7d78249205d2f8617286cf06fe1adc5f04b7b88263e1c7d74b1585ca2c541b8918d10f6203c367838116f52c5617286cf06fe1adc58a901d04022f862dd903d10f6203c8ba86ea96f71adc34f8be0962b0b943678b15231a21ec407882f8d6e1a7c4174b158d3e0db44b2c20d1ffd23465aa834d1605162680a9112895b524c2568b7a865f40fc60a41fd8d3e07f47e882e511a23d541bf86cb065e2bdc586917521c90cbe80e81fd91a20b9436581fd065e45d458a432f83fa0b944688f550d9e1b2c1b8858907020cba2c4caf70b122c32197c2e50d9e1c6443d880f11a21b2c35b869f12ca4fbc1974be19f8e0c8c576d1750ddd0cbe5df8589183107f6576869d10d60b94046917520120b9435b86cf06e21c6443d880f0dde0cbc1bf8f4f0b9a16ec2e585b7096e21fc3a288d11eaa1b2c165857b0afa070c0fe8bbf24162bda0fec87b0fe221f43ed88270c4a439c0fe8bee95db0b94468837f0d961a745a2862516de45d4435853516aa2f8487348d185ca0dfc46889d598064492468cf5511a2305c172835d0d9e1a744378869101e3d4c81e87150e3208041b6886b0c8e1b3c35b869f27de2b72468c8d105ca3d54367911f13aa407457649d585ca1b3c35b837f0c4614ec5198fb691a30dfc172835d0c463d5436786b70d3e275488f820116722b7c29d8a4b1f6e21bc1b688d09eab0b9435b8c3ba2ea454a60bc69f1fa1300e29b808c97c341048b84a3386da46524eac6230d9e16ec81e887d10f621e4413880f0e86520c8924965a07a20c643d839d901e20c4172837f0d3e1a5c1ce942f21e112de3678c03235645420fecbe103fa1d24834876d076e49b426c84b701fd07f68bf896482cf059c0fe47d58e6240a2396c72d0c92194c5fa472da46619345f7468d8d9e1404346896a8e430dcc40e42fd8ac24032172c2e50e5a1f541bf862305fa1b2c35b869b0d320da44ea948527ca48c45208f6d0e4228cc51289d984964e424eac6cb291e1cb439882e506ba0da41bf862305fa286491a8871104e3f9a4ddc6232469265629891248e5b1cb4a088b6c907f14c47aa880b230d1f56a47872d28222e2a396c35d05c91c86892886f0fe221c43ed84b5076e44f49c7856d09a1130e1db86250a6a130a172c6cb05ca523c6364517876250e2288c4b5076e14bc26b42e585fa144434d86cb06fe0b94a088b890e421cb461185172372298a396cbf90c8e1bdc2c2840b06e21cb443e85fb0c4e52d4531472d8a9e3dfa390c2fd0a221c6e24e85d5881e2652288c5d506fe1b2c5e48625076e0b942c2869d0a22308c2a58c408bab1b2c5e4837f0c4a0edc17289d913aa0bf432e85850d6e1a7420e8c230a232f2437b8c410a6a21ac5fc86470987121c41f441d881214bc25a8625076e1bdc2c28a15103e43944048807104e1f6c2fd87f110da10dc219864309ae08741f680c902521752172c6cb05ca298c11e941117110b9617e86cb054618cc1728c230bda08e41bf826f04e6076c04983a720322f221d3c3b724c64642172c6cb05ca2e2434f823922150b962f985ed0d960bf41bf869b0d3208f45318517299a0a8c5e482e516621b5c1ba920903b645ac926882085cb1b2c17e823d14c61a6c4eb89db0d32533420e841f1fda00ac151869f24120b947c3947e85fb0bf41d3851108ce0d745b044678d3e3daa1d3c4670a8e1a74261871b074e335c5f943a786fe26ec39087130d961cb4233871b0a8e1f545c984a9076e123c78e8157074d1f5634e87d493771c6c23385470d3a2f6c3eac41927ad1c6e39084670a9a14442a38c3b0d3a0dfc38d84c31759198e1c084c48a23119c3658c4106fe1b2c633861b05fa308c2a387210d3a15345fc91e920463f640b48c611712144443e871706da0dd42628b308a2318fc34e8697106620542d286630786120c27e819f08f1119e390837f0d9614443ea89bb18823f8c5e4853508ce305c5fc4fe38faa3dde34e8f458ab2130a60bc7210e261b2c396837f20463f642aa85dd1e8926ee3ea837f0a22186c34e89bb246a292c8928bad0a4e3ddc0af8aff86ba2db24ddc7210a2218fc4348f530e2a1b5c80987d506da1c8434f8559200213141b88ae68fab1c84288863f06fe186c17e86cb1846301491a88691ea60bf4390903d0e2a305c36b87eb16151c6e30d853b076e2bfc52544678c7e186c1db8489080e517c3ea8f530fbe40f438a846718c21b5c1e18f49166114461bf86cb18ce188c17e8c1d0e421a7c34e8697187648d44348f530a222fcc3238f7f0e2a0db436b8b2b1f8e04642ac83528a2330ec39087130d96319c1bf8623246a21a47a9903d13760bf48118c1c85fb1c84389837f0a22188c17e8c3b0a6217ac7b686d70daa2fcc595901113750bf6390851106fe188c37b86b70d3e1a7438d85470a96153c5ed84b50a6240348928c3510e21b547fd8833213e0db47f181f505fa3ffc589471b8a220dfc298912510e21c84288837f0c461adc584911f0dae1b5438d8b7f97b62c4c8088c348e371c84288863f0dea21e41bf88151fca3fdc38d8b7e9fef120c288872106fe14c48928869202a3d54202863f0dea21e488f86d50dae1c6c84e8ff7164942763f5941104013fde2b0911c9fcb1c84288863f0dea21e4809881b06fe188c2988667072615fa288c72106fe1b2c6338c410c36) (ReplayFast.packedGroup 6 0x198e01483128ba33dfc81e881d16fd173620593bc8b5b022401545a98e02514228fc65d0e69145e0148039006e0bb2282c02900d600e401b806927ed130e2c284c283c7103c8e640098012078a233c04320d50e7639b909a80531a5c1ce946300510e762b1802886ff0fdc1ec42e58c6645ca144c86d104e218428085351e9e1a4c86d41fd8c462c22014c2e522ea1adc04681fd00520dfc311923510de203c3758871104e147c0ed86f3064614dc3f8869309aa03e417341fd83fa1b2c1728467166a0c045c6808d073a309c294802906fe1adc8ba84b521b62f34144869b0d32459442d8fef292627645fe4467851207f436582e5011a0e74613852900520dfc35b9175096a436c5e6850510b6119c0fe86cb203a2e3405394548a0b1b2c17281fd22ea023401486b70d3e1a5c7a786f30da20c8c08c944118c9119e29484b51fde1fbca4984d10a2e2ff21cec69d0d960dfc0fe802905ca02347c18bcd10d6189443683b70a6a2ff441487dd1edd0cbe282886c851300a40fe82e506fe1b2c35b839d065e0a249e28b2e865f0e741bf832f0c4600a40fe82e50d6e1a740469175246a14dc438886f0e462054407881722a21b4c59482fd16090a2642d874305110e7608c82e522ea00a435b8697073a21bc40786f3064616a21cec37f065e188c58a82e4865f07f417286cb08ce2e341808b350d9607f463582e50d6e1a7c1c087eb1ffe3f1c7678c6485132754635402985ca0dfc2e381fd051200a41978bc70b76317c2db917f073a2fda144c32f06fe00a431182e50b7607f435b828917820edc29d8c39246a21bc3f8880f13364dfa262c6830d0a038c25542898d2e19242db85ad23de0cbc144837f0052188c17282cb0d6e0edc29d808d22ea48d443787f1101e4dfc60b86cb0e610cbe7bb837f00520b942dd85c70b6e07f41979233184230fc4dd8869202a524c8bf8bf6865f3ddc1bf80290c460b942dd85b703fa1b2c35b84c50e6240a42e6832f187217445f8432f86fe0b940fe80291eee13142e685b70d961cc481486310c921a0c241832e8b9b302428ac9bb21ee4f4a262cf7706fe00a431182e50b7616dc0fe86cb098a306c61c923510d24054a4987d517e1131634b86490b6e42843188f7706fe00a417285bb03fa1b2c39890290d06120c262832f85ca0dfc0469175137614c4439874523320cba262d477161d0f4677085971d4d00a63658731005107565c68301166900a617281fd0d9645d4046837f0b8e31ac2dd8c650c9216dc0148c2722fe2ff42a4949321ca405414488190c621a0c2419094805307f4365869d005221ac5fe402985ca07f4365808d0d2e0dfc26291ef0b8e31ac2db85bb18ca428432483d507a200a4341863121fa2f32014c45905ca07f4365917506fe1a6c0ea86850c6618c40148a67044a2f348158509076e37ec76f825b1d59075622c89e113ca038c2558f9903aa2dea262c5bb0b8e31ac632864927b10e7629d837f0c460b9489288710fb6439c046432f85ca02341bf82e5132a21bc40793d303fa1adc31185d10cc62c12144c1fd27720b94a088b4706022be41c082e503fa4ee4a088b4706023f2457c41fd85ca07f47308288860b29bc7e083f510910a261ce81fd0a8e1b2c34e8305065e14540b48289172a2d14806837118062efa144cc3b05ca07f42a3839d0d3a45d40b4871306fe1b2c34f869b0d2e2d541a6837118062c0c4188c5d0e5a29bc7e08119098a3e6496f8289063914568f4852508262e52197c39d03fa151c5be82e506fe2754437880f0d6e0dfc17286cf06ba023458d85371e9e14542db882e860b0b941ce850b03fa1b3c1bf86b70c4a0edc1978a4b10e221bc413880f182a21b48c885b70b9617340188f6b060a0d7441743058d9e2c6c1824f6b873a3f140fe482f840220bca2e4f55876e1b3c31f85c724a2509441088271ea621847e5838f0dd90cbe197839d0d961a7c61d8fd116a90cbe1ce869d10d60dfc1728371065e0d341ce86cb0d3e2fbc581896514dd31765fa900d18b920c63678830865f0cbc38b4e618a9a02322d2c5bb0b4930ee34e886b0739305e1db84d91e42049c27285811cc1300e0fe854705ca0dfc2dd86cf0d6e1a7434b8c0295f72bec1a68b488f5f2d8c1a68b0c873b1ebc1ae839c90634f548a847af85ca07f43d7883092cb0e0480148318d960b941ce834d161a1a7c1b883811062259460c439d8d960e7460b941116c5305e17287af03f92d3e2a68b48873b0b940fe839d0f5f152c046439d85ca1b3c1bf86b728221ebc4378869101e0e747a98adf06e64f147e587170b6e191c100917f16911ebe2a88b5f06d2292c50794b516710e761c082e50d9e203c1ce882f0401154631186cf0c7e171c2a89125169e0e2c9f045518c7e1b3c438886f10d220544078f530cca1bb41c783148a0b42645254305949621a47a9886f101e1ebc43887db0a761b3c1b9832922ca3f2c28285f10c8e10cc21b855101920c12418c8310e2d300e8d88717078621ec279880f22112c9e40a8f748d1b086c28f41fd85ca07f41bf86230d9e1adc5938719011a48d4437880f0d192f861ae8b48964f0b941bf81fd0c4621e43a18b15a46a02320fec2e50d6e30ec3658b1506fe0b9434e81fd17c22c9c8ba84b7165a195448289030d9e1a6c04682fd160612b458684131f32))) (q (q (ReplayFast.packedGroup 6 0x183c35885ff1516239c9c389f89ff71cc43444fe38b222eb480e8fe306663fec0f782e518b93fee80e8fe51f8a0d5e1ae83569fef32446a0825f14ce0d7450e4feb9b822caa7f2c6110bfe09d266dd2bb19b53f8e5d686110bfe409413a8fc89fb337ec6224fd398ee345c12d8d129fa316442c78067290d3f2e13a88bd11764e126bfc27303dd2eb65d68bc3175a0cd46bf8c5c9f83028413a4d7f9afe34a433e8d2a9aff0e5c6bd867d1afd300e20187ee975b31745d68fc1054609fc60186110d621a6c174926f1f9346847e2ca6706b62e327e0c6a30d620c640ca831c9df7358c69e825b191931666ac8d3304b631fa601cc5d18064bec95e8c58980731742c88efb0d621a6c17583350c2217fc2c88fc1180608c27e0cd7b072a359a7dbcd470b4635ba7ccc0390c2217fc13981eb01ba01ea7b7c591007208b483381ee866b0cd47b78f7982323daa7b7cf6f18b93dd69c18bca9edf16dc62cc5ff0c0e316252eca650b76297219ac5b70bfe3174303833518b31cc4342433598b21cc47ba858d1ede31742db85ff0c0e1a0c07182330c220d9c1ae833517060c347d382010b762e2a7bbc3f9256d0cd662e85b70bfe181c34186a30d5e1ac42c6869b06ce2e0c19a8b1100f60ffc1f984f89eeb31742db873118b226b41b48a58936b26dc4da86070c1e1ac42ff835d270e2de27b7c9c70b76277a7b6d385200931662c68c5918ca16ec6364f6b8d461ac418d827f23d53cb69658d129df708b415181ee9dbf05dc0b590ca9d9f14ac6134e61a81631626fdcdfb0a5a423a6fdcc090a722e92417c60f0bfe20ba61ac5910b1e30d2634c2d91a75319e9f6859898c718f43208bf098bb1cd45304c5b998e13346ae4c4f8bfe1a6c0bd8710988701b403286a30d5e1ac4354869b02f205bc8684a618b1a177460e8a60988305ec2264c3f8d461abc35886a90d3606540c790d09877163403980710bc10dfe2c6858f06fd30e634d8710986b3e1c81d4c2da43234a260ec58d1bbe305c2e385b918c5305e2c68efb18ad301607890ca980709cc0bb8bc297ef0c6418e819517874ae468c83951a2d2efe11681ee975b181c3088381254e064c14b436b9a520dac68b4ad39afe0e5c6954a6194c22b4c629858d18be17fc0ac85bb17861cd48bb4a61975a1ccc002836514c12eb65d68c530b1a2efc62f4bf39a7a165c6cf4bdb8c1e17fc2c783f917b3114c1df4bc38e5e2d9a07ac0f524052efe0ac85bb1bbd2eb62c685dc975310043f74b8395ae2b1c2dd8acc96ff00a4588916696fb1b3c2564b7b87fe418a5b6c61d1ed92cae04682b6964f3a7c79a85711e812c6e74f8f3b0af23cd258aceed1e2a0e4c74f4b138aee15d47994b038d9e152c29486bd22ea16249444aff85863de2567ce2308ca3c9a391c6b90e452aee79b8f2d08be38a252fc4b92529293636e84b91319276632b840f0901275681e820093a319340268047081e40ca42fc53712291b6e368885e8407191c10146518ca21b6ca35446d8c9a180c236868293970fd41ff847693931ae430e863f0d9e27241c4838b24e9272635c861d0c7e1b3c18a91bd164e21f24cac6d120a52636024804d09f925764ae895b00550e164e483850a8e26341bd8994931b27240b4854713964a6c7f58f6312b615344c649cb86f627261c28b8716d6153466b8b50870b0e1c1c2499b82ae3eba1c2c54709721b741c24995970e274c4e88fea932701fca3447eb885a118c9e646cb824647c2289c04d26b905662898b8302b230744e589c91e9a264a289c51302b23e0460e439d8a6a49c20acc2b702b2523c634854b073a150c5e1881f101621fc3f586ca873b523c0ac839d14be20de39a91d0873b0564a47866306ca2b3a0acc2b702b2152c2a48c69073a2fca0acc159159e0d9c63347eb8fd60dc45c1415998ce05641b48a5e82b305640a193e31706144e1ae8c6682b3319c0ac836d22422e0c289837118d1144e633815906da44845c1836f0e6e20dc59541599392272c1ae8b83057643bc0ac815b1fba265415b852d100a1b2c634899b0a26202c439923493371014204840b17862fcc32b8fd2932b188c627499398ce403c1ae8b829077190c11e862d1075264619c8ef6909318dc122919d0e211fae1b9901d16551b2e40e87171efe2cac62d901117e511ae2079200883f0c148168faf083e11aa292c70128f214922e8c0290e0212e42ab86dd28f62ea220dc6d50e390ade15b8c050fd63e0462042b78ba2523c621854f17b6151c3f58c410dfa264c4c882b7186a1b845ec83d70ca60bf430186170b6a12f41049196856f1744a478c430a9e2f6c20d86cb1626161c32182b70d8a30b215bd00f16da0adc25a948f18860dc437d90fa8d97264c4c8808e8837523c621854f17b6151c4c989910daa1b5c61a8b1307ae466c32982fd219a02de20d80b7090117463f58c410ba2202c40f8bad201e2db41ac86ca90631cac412482f814611523f7c58d0bc51f565259099232117462e887eb18811746a4785d10e6a403c5b6835906b62aec9098a4c8ba31fac62087d50c6621fc414900f16da0d6455d91771f363cc43958c05175a310c1b885d10e2e153c61a8bdb22fe16dc4368c2c8fd7403c57f47d5949a403c1ad8b6c8ba3403c5b683710ba108c611881ee8e5b523c39846cb9e622aea35bc2292389) (ReplayFast.packedGroup 6 0x8961ab836d0c221ac47dd409f822e0d5c1b682250c0e18442c6809f1f1a0a4c81f82a30e5e298204fc09f0d621a6c176851706ae0db411286070c224104025902f20160a5a820c09f0d621a6c176851706ae0db430386110536011c805c101016a3f7208bc005208208ac1ab836d013e184435885911f762de450e811703e6402c54541178c0e1844358869b022e0ba481f8292a0a735ec17b8d54a0830d5c1b7822ba08208ac3985041844a4102115c22b000a41946029052a0cb41941ab809f071235ea832c2250b1a2ca48328b20845708942c68b2916420d5c04f822b20ca35ec1c78d6684570d5c1b682250c0e18441158292a083241c48485ff0d361c2c8204c058cfa3012820d041166941962dd8b32a0830d7462e8aeaa05f16342c88227041d355e62e804b1aad400e8208d189aaf181c308837b20ca317261dc0370b22163c04580f3005530763dd8ad6980b30ec8c5422b8b1a1644115820e93c305f486548bb8d62164434d851705d20bac8d28c0486af027c1ab88bb003a018485c88e7020a30aa45dc35713c2001445d88e513f20d6c62e8a8a91770d941ac88bb18ba28724f0cc1d13c22b641ac8c5d171930761b38d568bcb339467b85a319d90d5e112858d0d36027c35882e91f1a181c308859106ae0194031804703de0a5400282a30bca274c3978c1c86af027c358869b05d6145c30885ff205e401484a870506ae400c17282732496432c14287331b2942563588611205e4014112858d0d36027c1748f8d0c0e42545c68005207e2f0c14a819905254256817809f0d621a6c17582e90bfe0d6c84a80050e2240fc0bc8bc2a12b027c35885170d36492c7ee860f0c22299c05090d2a0834aac68a502f813e1ac428b869b05d603cc811c1531fb9402e19281e11a65333e6678cd8a003163c79883be9f333e646d34ff79eda347a04fc09f044a487495b4fd19fa20fbc1f68db29fa3471c6e54fb58b1e4ac27cccdbd0b46353a7b6cd150b4634a2730c423077d36c603292b6982f305c6ef4c5f8c461b049bb9124985b0fa41f78d9c947f34dc0f38d4a936b16342c88fb4813f26d461682250c0e17fc51f809f18bd355e472836906ba400204fc2250d62164434d83390e6200148f1809f0e62089419c85ff0d361c4409c82e102fa5054820902298bf1a14a0a813919b528fe0a08225147d305e6ab85a31b61027e112809f028228fe9b2833e813f089451f91ad013d28fe61686070c2208cc1148d6707320e2c694944b1b21027e6168da31b9626d404f858d044a16441078c2d147e305c09c900a982f305c19b4a3f8c0e18440238a3e982f17fc30893010c0e01ec15593a51f3209ba04fcc17185a089462f8139066e00dc2c881ef013e01ec7b689e4813f00dc02f8c5d02023f4404f8ff698bf30b46e5900b1b45305e11286b10b221a6c00281ef238926d62c88c17045e07bc0028c2d136a1cbc6ef49b58b22305c11781ef000a00e42c68c5f1cc20d744da85b9138e31741004e618b1a398262fc58d18be314c2dd8158982f1cd460b500b899a33627fdc23328093f2e7968d28982f30b46ef8da51a86165c60b8c529edb18442ff836906ba3db44968357200609d27b6c6110d6217fc80281711f95316e62d8d6098bb18443588f6c9873163420092da985b16341128237235a178a19acaf917960c045a34225866a17fc34d82250e150a2620193b700ea1fba112c58f044a402c6168c5d0cf64c5c19a8b2b000a164411886110d6230e42a1909502e640148178ffb02fa0a227fdca2906b62d1a144c6c5076e0a247fd8d5d04b2299284ac6b10d360bbc8db92cd18562b1c56b8289153130b630385ff18ba1a1c19a8b2b212a30b46e59175203a42661ad8b8a985b0ffc2848141027e30b284ac005117622f45328a590d760a2451485431ba230d42948a44a017089419a800518ba1a6c81f900b0cfa2cac84a8a6514b21aec14490a3145142566a09099212a315c0f08ad6a12b2cac84a8ac70a020cac6e5948b1af542560f09094a133350435885ff0d360c7c177825f02fa324284ac6bb0d360a248518a98a11f100c7ba50678d8a0a22805c5ff20160cd2831c23717513dd611a87ee844b0cd411285ff0d363dd43888005207e1844358858d0d3605d40be900505de2e0c817836514b9414e2ff900b8d361c2a7bac335044a31742ff869b1eea1a043854f75866a163c7ba83bf0c1e17fc8054f758c1e17fc2c6845120a63dd45dc5053866a0014112903f0b1a3fec80e902f14ba165c12f8c82a05f40bc52c503f8b222efa112c335044a40fc61c90418b1a001452e858f0a863dd41df83b71aba0974641503f8bfe0cd434d86070b6e317434382250e2216342c784451eea05ec1df83b720673574816c3991a39089619a80050c221ac452c8225205a30e40ba9005205f0d6c5bc4c39866a2fde2ff8c38844b0cd400286a30d6216440f78225045e2fda816c3352047001452c90231a6240a612e8c78a047001452c825f04b231f27fdcd3918f210ac69b4fe3990610b46cd4f8f84b2345a5d6d07722d90cd63988bad066a377a5d6cfe3175a31742c68591046e4b342f18ba908063fec8d293090d621a6c7c78fea9ff708dc5d486070bfe3fea80dc359171940361b3835d1515400e01a86110d6222148028357014204047ee50018c0e)) (q (ReplayFast.packedGroup 6 0x53e0a78ba984a6097c12e8d37207e3572591d1750a0d1ec60088173199916b62c8858f006a16b22f0c2851b090dfe3b58761016302fc97a4011816235b41bf80111a963de4817437f9aba02c41ca8d6c852b02040638094816302c414a9032853f01fc04a42958162357414f829520ee183c35785ff0d3605b40b78c8308aa367c388825d018e025403f8ca9034e0bc628e875681630a7c14a876d0b2202c464180350112469469b82db02da347409280ff01ce03a47ee804919d502c6058829520ee17841bf8ca900fe0bc404a437f8bc20dfc14f82950eda1ec45918d1d024a03fc074819f19d52c8e358869b027a3e4481a45e1853e031405e8d1d031a32a2178c2530bc10a7e1788b231a3a0a5483b8d03053e320c07580b10eda181c30780ff00a204a408e932d1b3a33ac2718423263a139405c848085e30a5483b8d03053e320c1788ba91ab90bc606382f125f92ea65918d1d059604f481a4b239a060a7c64180b1052a41dc97f825305e235742f0c23301c60ab43408da4853f340c591829f1aba2ea407582950eda17825d4c13d0162037401a82950f2a04a408e8d9d19d60ffc7ce90711a9608bc69b825926150a7e058803501d60a543b68233053e03fc094811d1b3a33ac1ff9070853f16448d2829e9647340c07582950eda347409285e181fe0dfe1659025053f0b6c69b40b1853e3574816829f1aba0a543ca80b11a960dfc83b860f0bfe1784641816d189e05ec6cf844d20761d5a2f0c09305e24bf404e8d031fc605bc6cf42f18b22094c12d91e11a6d0a7e14a87950162352c1bf9077053e32a41788c8300fe0254129903f0bc234da178c591234a34dc14f82330162352c14a87950eda03e430386110d621a6c17782db2616094c59180891a0603ac07f811d19d60bc414d4b238c1e17fca11844d02ea05ec6818d1d066303ac7e0431985b603fa14fc0b11a960a543ca837f0f620a7c1988d1d024a34dc10982851b0a0c6417982ff19d628fe09a94148f63011c119829520ee164401c902503de46941658253190647fc97e811d1a0603d46754331852a1e540588d4b1a6e0cc464185e184be4c2a198c33118810dfe6cd8591019e030c06480cd1aba32a46418d1d234a310469b833184a64c2a058c29f1b3602c406780c31aba0a04654429f87b60cc2058c0b1136a0c44675811d053e0bcc017874f0ef626a2058c5910bc21dec3b387b11aba0a0465493370162320c22c845f234a366469b837f043a368a3d8c9b506160e2c6c242958eee0a542f0c5e113690a5614a8ceb0eee20b2198c58d0f610a5614a83311ab913b605e9336852b13b46c286070c220a740d582948f634c6c85444ed86da181c3088293066304d4a0a8d4b0f3e1a8c303859105e60cc418684ed0e5236943d88da3043207dc0e58d37045e07bc00287308f63181c6d286110b1a4c2414944ed85e61e7c2c684ed00ae04a46ce84df1b324d349108da289db0c346c282f30f3e00bc2c88b230f62368c51f82f703ee072c69b8039204a08bc0f7912109da32a406080bd185913b6024858d01ea340c1a382010b4613b46cc47b1980a04d402482f300861e7c3d882370b2200e403d8ba907b6366c3a480c9019e30b664191a51ab92c8e10a82191aba2c8c6d14c05826a01242c68073180a084c10a82191a6e35746d18f6f21e5301605d8073008616343a48a3f2636368a3d8d3611a6d0cc617987770661178618882f3066326a467542f7808608643a4429f808601046a5831119d5004619880110256048468e8ceb0457012407881930455004614f82f70022085c0218591063240fc8d28253190600b43a4873f20ee1e440fb800d01290c660218d3725e6072c87542f780220cc401b82170086183c308859105f60bdc6758d85009203c47ee8319035606840488d1d1952340c8d2812b0f624bd4979914e8023085c2c683db1b4a30b467582fb0bc230b4675805900aa0f6c6d190a907c6038c3408d99095e11642388ca9016200443b247b1817e311a198c7b11a3a0c8c2e5833105f633ac6668d3705b2072c09392eb042e010c14f83291b4a30b439f906b0f22094c0fc8c051b46168c6cc84e509da36746d0856f26d930b62c683db147e17846d14a3f985a0f8c2728d988f630c8c2e583190661172e358869b05d64bea198cccd024e4bac10b81f5008634dc0e582d903ee1e7c3c887950f6228fc198829f16461cfc2e58da2964716349848da485ab0f6c7ba90a8853f085c8208d3703960e546ae8b23053e34743c8831903ed0a7e3c9829f0f620b5218cc2fb05ee33ac0ca8d8485ab2c8c68e90411a6e014410b82d507120cc46c282fb032a33aa14fd0411a6e07d41958329147e402c8d48ceb053e357418c8d1d16470e4405f8c471b090c6619186a30d62064c65480c31b362c8c0ca8318a08341041ca8d5ca08316448d28c83072e0e2405e8d1d1b0a0664654500b864607d408391eb06520cac69b8a3f2352094c14f8d5d072e34745918d9b0192320c62080c31951310630785ff1882475a591c58d275e368c2dd85c71b4a1a0459145e1846a19f42f04fc1824a03fa7ddc9b5205e35b41cd8d5c9dbf097c8d44a61817e032c65143578c2217fc7e0422b806e3b7a112c5bb0b72056208bc6070c22500a04fc3570456089404f811706de2a2c28bc3671719) (q (ReplayFast.packedGroup 6 0x41dc666d351077d2fbe67d80811a2a4f2c691812319c2320c21182c7059622be12f809a811734a469083ed19822fbc63b80c9115e022c09381291a32491c691408b85ee344c1408d15008634a410e80310076163c3a49077011633ec730932c81170a0468a80470b22163c04580f5005633840738c67a7ce0bfc5f3c2851a3522be6908bef18ee03246608d2907da0bdc689821d0062011c01d86070c2217fc1b586871fa609c44578be701ea338408e858f1cc2215a5f3c8af18ee330467d92fd0eb21d340948be68633346c68982811a2a039c6608ce105fe489c3b5831897df163c1df84492796349466084cb1a452f9e9e58d2297b3346469486e917b10bde69482f71a32088c7bb8d2107da16442c793cb1a4604bc3748bd9234a40fc63b8253077e47bc06484231a3e011442b4bd98c0e17fc1b5868702b10bde6948f771a4216442c7822f204a4ba40f782cb19824f2c691812917b24bb4017825307da18442ff8c7704e603248ff82f7050234525ecc60f222e320a5a6c2371f512b2e2c8858f008e021c01586af0d62064c0c680f69543011c35786b11462064c07b47398b1a2b2c98846c18d461abc0cd8117832613f206fc01101be1ce400892b707f2163422c8fb3022e1b042c78065077e02ac00889eb00761a8c35786b10d521a6c518819721a203dc0518fdc953f36f422f8dae8e73163422c8fb31a3e117c66640df8022037c39c91ef1a3d1ce60088f770e7128c60a890228e7300442c79317092602ac303860f0c221ac42c691ef08f636bc6338c83084605b40538c4f1a0a401454f873917de08041b18a30953f2f9c517836316991ce61f680c30b721ce424a4493a3de369a06fc011092633347bb80df13d705dc0bc8bd881bf4dd47bb8dbd07c60f0c30380ab0c2233444f58a9f027a2a8406f829b00763e7481783fb05e60c446d98cef240a1ddc83b8d36954302ac3038611052d2a7e6c4860f0786181c055847b1ae22a7c1c78d5e953f35c46688dbd0d62163434d85cb1a720bb416c8aa1153e16ec55149eb99a2183c30380ab08f61ac42c6869b1a9609fc7cc89eb1ae2172c69c82ed05b22a824f5c58d12b2334401d882307f636cc26589eb187d352e0178dbd007e02ac6af92f704424f2c6d981290e9a1d6469bc58f09960efc6da842308924d9c6434d1d8b1a4e62675c3e1274d33367bb8d20997f0c444da44938022124c65f8d250186163c1df8423089247b463b4cbf8926004430783c30c0e02ac241847b13d6319e0558bd902de18443078091007616442c792b700ca47ec62149eb8c1e184435885910d3605b40bd8c4f02ee401466a8c83222e47942c881f313d634f2249c3c309060f7c008852718ce124c5ec816d02ee32fc66692b693d70b6c53e8aa506c627aa666c3fb0996342a5ecc60f0bfe163c5ec449399f6333429380c30906183c2ff858f08a631dc1dd807f085a025c1fd875f1a461f0c2b98492999b149c30786070156120c23d803b0bfe1a6c3888ccd12ce16b60a885ac999b183c30380ab090611ec2c8858f19d63e1c2988ccc99d7183c30380ab08f616340328063009625642f18ff6999b25449c28be098cf319c29b8c670ae6149c357860f0286148c1e186070156120c23d8591199a2f3c5ea8005200228ac54d81f303c24f2c69d4ccd8a52319a641c58f077d319e2c78e6107be030c24987e30ec24c525d4c58f26a51b066dc845f1b59053e360862318cd045e23184651b4d03ce8f98094802300446668037029e03cc654811701e22ea40b9817d035a432a5d4c011199a045c078813101e632a401b8d9f186a320a08bc0f319521a8c30786af0bfe1a6c67584f9022e2ea46cf87110eae11347d192c49a0703148484ca98d461abc61bc049009a13e2079c14f0b1a137c2718d99258e33ac61b8047009632a46a58d371a3a047c05f8d5d1b460f8c2d1821911061cfc07987751a0635b6077810a9abb30dc3f7c06300ca1fba69bc14f09c633ac08b8d9f0022333430786af02d6148c4f0c60f0bfe1a6c4f04c83806e17fc7ee8105105e0c7c3ab4c378bfe053c2718ceb022e1a6c3888ba91b3e0044666813b0c1e1d5c263844c9803300461b8529183130ce61982b693c305dc4f04117802233340b981169753004466680370b22163c61a8f87022f05e46818ba91a3903ce0a78011199a00dc07981530352045c7ee4c47808e456a5d4c11f01de0044666817d190602045d492ff0eb21d543bc87970f0204240a482f306b20e5c7dd8d6d1a964ba48d48d3698831a0490d4c338b1a30ca616c0f11fb9147635186af035a13e2178c67b0bb9053e0a785ff0d361c4430785ff029e147422a8d9f0d5e0bc228ecda1029e367c6168d030a1a183c357851d0022333430886b10bfe1a6c0bb8d1d200a1c442b58d9716b130b60088ccd185a05c46414c2d8c1e1abc0a7851d1b3e17fc34d809313c3115438887568bc315ac9e8414f8bc2004466687b1029e36840088ccd1b3a15bc616414f802233344f08d9d02e605e40be8d031a3a320c096814e9877011c61d49e18bc2004466687b18276131a2f0cd9b1882311c68e80cd0f62340c2f0909119d517866238d1d13c20e641c685e11ab927860088ccd01e200dc02487b113c1311e0088179199931066cd8da1002233342b88c2d82f23472602d07725f9) (ReplayFast.packedGroup 6 0x4f2c008937500221edc7da808b037e164404b82110016372c10f822103de358400291a506ae0b9439b8dc0801700443db858f25da002a02bc5911a8a4694697400b812e0c4410c8091001600443db8fb501160efc6a7857900ad0efe0458091012e0c4410e800b04220884249805300221edc7da81bf0b2232fc1df8dc10af234e40f7800505ca1cda249c6110bfe16446bf8d30877f26d4179828106ae330c63c8ce3193e4cdc7bd89a886af16440f782e51865015e02b8053042216446628c7b1a5e40940f782cb04a60efa188c091012e015c0298211001600443db8fb5011616449738cd9062240940f782cb04a60d5c64883bfa3fe4d521abc09119b2022c3db800b012e00447da92e7062216448d283991acd0c4602b8053011634bc4da82f306224a7c67b4091812e002c00887b71f6a022c9748d2f02e626d4188821f06ae4b9c0484357a5d234bc4da831100a608745f78ce319fa15e4848421f9b96087469d4097801600443db8fb51fa2022c01d858f012e36cc6e580cd043e124c97692e9256e0efc645817300e601e42118d0b26b24cb4679875f17b61f0c1ab84990cba19841568d608927025c6538da9043e022c00887b71f6a36cc0668dcb260e334c017920d1905087e00891ef00160c8c10f8c81012e322c04580110f6e3ed46d980cd1fa22b244f58423256e124c68584fb2659124e00887b71f6a3f4404b821f1916002c1918c81159227ac211808b1b6603342c8807902e64c1c3a49077013a094c0f7825f1a75025e04580970386022c04b800b00221edc7da8fd1194e2b2439c812d0b1e31a4017874920ee0efc00887b71f6a022c2bc8dc9025a108c2248c8709264d9c0d38cac98d3022c04b8579001600443db8fb51fa2329c564812d0646163c97683bf18d23204643842311774dac3a4409780221edc7da808b0b1e22ec3db80111f6a3f440058ca7012e2b24045812d0646320402e87d31999025e04b801099071e346414ccd811604b45914c83838a022a640c02f006200b46168c7095932b2465f92c691774bb49774739802247bc04580110f6e3ed46de80cd25ce04b47e88daf008a087c648802d0f1d087e00887b7012f163c976400b80221edc2c780970016087c9768c90843f00443db80970016022c7da858f077e11246458c8718fe1ba42bc82b6812f1a8c30886b10bfe16342c88211043e0884111821d043235646998d4703e207bc2e5804b0502025c7d2421f842216342c88d7b043e085c10d8d671aaa3504025820f050207c42e58f6b012f05cc45d400b812e022c39c80110f6e3ed47e8800b1b9636f46bd808b018a00b4008858f256e0efc8f7807300f2108c6d7804519d6215c3f3921904a6126432e82ac801700443db8fb5001635c404b808b018a00b439c8fd123de35bc022920d0fce163c95b83bf00e601e421188570932094c150865d055a3562005c0970116031401687390022163c0058d0519a60efc8f784231b5248343ac8c8298d333440b98d068017025c045873900221edc7da8fd123de34140058da8812f022c39c80110f6e3ed47e892e719024b846668d73001647bc6d4400b8446022c062802d002201149068759005a1d243b685910b1e4adc1df80790846025c42b800b04a603fc0f78c68999b022c00887b71f6a4b9c64092e1018a00b4351873900761abc2bc8d710446124c6538da7241a1d6469b92b7195a019407a84f8994f47bc0084493811600443db8fb5018a470c2498081005a163c90687591999320604580c5005a1ce400887b71f6a163c1df91ef084605cc8e18081012e1d64640920d1b5215e46d34c8197de088c6404c83812e4d9c0408cb11876342a621c6070c2216342c88229041e3e7418580e3210530b663c92e918fd2fbe111821d1ae24ba469c4bdb809230b23dbc0111eee1eda5ecc0cb018a31f25d4c12d023e33ca565c29b062206ca564c04500863532550c6b10d364f048d049eb990600423dbc08b257e2caa39cc12d07e304ac6b942f7a1024bd204cc0cd0f6d02466878dbd287e33da045c0110116024404c92b705ee05dc5ed436b8d021cda17bc03b256e2b2c5ed40998116004404881790131037e2c693110e7208942e38ac88133011c01d85910b1e2a8405a802a8123022c06f80110076183c308809902de05ec95b809100ca310c0c3c1151fb9026604c82f723de36c401d8a31193632ac6598c830076181c30786af0c221ac480281871752028c656847b1fba03dc0ca8197194e32d41a3850d08ba2d2217bc60f0d5e4dca04ccf7713d5022e06f80110b1e327498b8f771a520bdc689821d0062011c01d858d0b2234841f6808b2796348c1f88d1706d62f6406780990f2e4eb467080f11fba021c7e98bef04524c0a5f7cd1523520b2c1634099819e30ec67d87590fce02645f78d248133163c97683bf18ee108c040809897df4f2c691858f0ae6398424c43f1a796348c6908d290b1e2fbc0648c7725da34942b983f11a32341637482b687e3022c023858f0b2200ec6908bef019231dc043802b01e24f2c06a86a30d5e08cc7d483f109f1319e1b8820097df0bdc68982811a2a022c9e58d23187634a469083ed043a00c4023803b0b22163c5f78c77010e00ac07380f119c2048c6334bef9a2a010c67d8d291a420fb4689821d0062163c0408bef0e92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c42668c96812f005c04c80f503f6031c0bd8c4f0186025c10fc6af0c1e148c00583b10bfe11343ab8db4818f014c64e80c3018d07ee005805302da06f669184cd198103d62c88017234a014c02886af0d62021c07b816d050a0c6204cc0530132345c06780c7812e348204cc0170d5e1ac40b680f7010e031c04c80c30182025c6af4099994632ac04c92f6818f1abc35183c309f1021e01a85910b1e311a00bc087002e025e35186af013213e200bc087002e02f406480531a4232b435186af033613da043c60f010e025c06384df1fbd031e04b8017017a03240438cad00a63484303860f033611da04bc087002e03240638d5f017a32b414080531a421a8c358809700f2100c1fa8f9901ea0664190932681eb005c06480c71abe02f465682811a9e33bc00583b10c1e17fc228858d1ae23dac17d8b19076e2bca04bc2810b1a163c1ec86a30c0e1abc30892d309f9021e00b80c7017a025c07a8ca3030e021a07ac017017a02ec04b80f5030e0bc465b83ff009a16342c783d909be32d464c81fb1ed632948178ca105f606f402886a30d5e1ac4354869b1462326c868808123e205e42868cb2837b002c01c81bd11e507ee09f80510176002c303823320c23ea401c8c971492327c2c085970596260c4b783370a963d1c04f40f587fe07ec113823301ea012c817828106223ea41798c990072325c64f82db269103d617880f5043d089e0fd82f11ed640bc360821f996e32ac2d18ca083f70bc41ff81fb043e1b047b5800b0b1a326465b8ca1194a0bec47b8b1911ea165c83a822d193d07ee005858d05020c4465b803903f5087e1ff82270d02087a113c6070c1e184425792d31fc1087e07a8cb883f7268c0dec597193d03d611985c5228d025e1ff8017018e02f402980bb193a345c04b8475095e1a046954097830e1a8c35784fc802f005c642805318ee025c26f819b18de030c643809987e64b1204bc017190a31cc0298c7701761a8c303860f0d5e16342c784f7012e0fd463883d9105a11643bd8767017231bc23e80c118fa02640c78c750167020c059409980160ec430785ff037a324c340816f08aa47f204bc05318ee002c1d886a30d5e1ac434d816b0a4a05e44f08c8c802f1a8c35783c31fae014c63b8c8f002e066c6374017802e31cc0608c7d18e201442c082cb05b64bec63c401780160e846398017190e030c6378c3b18ea03bc04b8c8f08ba087a04bc0c318de014c0cd8c76802f014c63b803700160e84639805100aa025c63780c118fa0bc4648816b18ea03bc08587770ef61dfc3d287cd0fa60f2c2d18c7b009640bc11390cb1ed6005c1918c8b185a2c8ca2481790a6a323204bc05318ee0f0c043c6a30d5e066c27e405380aa002c06280bf012e014c9778c6f05e20a046488c7b030e32141d085a3010e31cc04c8c7501de0f2c23f92c88133002c0c38c85074230ec63893411059021e0628053012e4bbc1788c91017e31bc1408c7b030e32142d18099008e03d404340998016163401c89a30b2e31e2043c087006e2f6c02980c5017e02d46374087a92e014e0668053012e0264142838d1b11014e04b80bf010e014c0fd804b205e09fc08c8cb1037e002c2668c97110a06ca0fdc0bf010e014c1498cab0016025c1788cb70b22469464f85971942168c0fd82330b22469430386110d621a6c65c86811ff64714002829b07061cba0fdccb1196e163465286e91891014e05f8087052632ac005809705e232dc2c891a5193e165c01a80bb0b1a0ffc0298c99062232842d189a520c23dac65282fb1631014e1ff800b017e021c1498cab0742025c1788cb70b22469464f8597006a015405d8049026e418403d8ca5044e32842d180530fa20f2a029c1cb00aa014c3d1879b0f7e07ec0f383270ba50c46025902f20c23daa10fc05100aa087a149c097017e021c1f983c708de0a4c839868119710a4e026800b19660a4c27284c919610a4e0df85ad0369061e23883c6810f021c0c3415185b61602043c047006a021c0a88fdc830f011c01a80871fba025c14082f10b22469402786b1052602e441a83bf078e061c073800b0c1e1abc358858d19be03dc6718ce519da17940be81cb074248ac100852306221e7a1e3c58d0b1e4dea0c3c087008e00d40c343bf812e021c1428293008e00d47ee80e705020bc42c891a500a2014c67b8d551a8236445ed8cd91bbe1a041df80ff0ed61dc43c8879926c246a482982531ff50efe66c8591234a468a1abc7a324550c4600580330b1a072c2cb873b028e302a178c4011a39087e10f810a8527021c02380351fba1abc358810701ee4d1c04b8285008e0a042c891a500a61df43d1829305e20e346a442f18b22469401a805301760bfc17d8d351ad6072c1198c39027207e403d8d9107e6168c6c342938f460e3469a93611a91087e3bd87cd078d025e06586af0d6229845ec8047010e00d47ee8097020e087c6b1817502fa03da10fc0cb14c22f640668d5f012e011c01a80871fba039c028800b099e331c4428cff043e116423a8d650ad6143471e810a843f032c0668d5f001613246b083ff099e331c09d8bd914c2025c01a86070c2216342c783d9043e35940d88d5b0526310c1c88d58843f1abc08386a31fad025e673838d0356356a048c58d05e1022e1ef874e80230f8c3a7400b8022) (ReplayFast.packedGroup 6 0x45427e42d387fe3102167c0c52659096e32088150fc2122480f4227844e3a541c78e90844f0e6c7af41fb8062464a0f8c4d90d22134a0f3c26d04e6074c0f840f582522c8c3fc882c80db00d4024909680d70be44d44025804a10547ed92a508a901a66f9825f1d4d019e1ce8fbd292500ee7dc881e807312d44a940378c7e199201ac03706d200e407a8037006a1b3c034806700d601b401d801906ba447c44885f7113900ee01b8039006a222c18088910a0a0d9c443403981ea00dc01a87050e2601a401d806b00da42ac39781e703f618e449e80390bce0edc19785bb1372482c19f88f906523bf20fdc2412601079e1209301215603d401b80350d7201ac03686390bce154407a8037006a24d452589c910d216fc7a989a32532482c479403988de229201ac037006a0da44594035806e00d401c824103ce292c950894083cf00dc85581590c3a03d431f824100d2019c035806d10e221a440a8f53253223fc00c903d16d226fc1b69048806f089c12d833d006e089c12d83d905a603d436781e7114a0b3c44b8227115a096c07a8035007607ec44e9439091612b459542cf86561afc07a86cf00d2019c035806d059e4f7c00c90b085a7079c443425b844e00dc01a8039128a22dc12092a0844f0d9411341fb8c6a00d401d81fa844f0f641ad900f118507ee209853d08a900de18881fb006e26ac8078318806f089c19e822703f60edc0358069067e00e401d8037078e237c0f08ea8806f00dc01c82e6844f0edc035806903f60cfc07a8067044e0df41698253055a0ca401a803900763aa46fa825b1da10df63628f5511f10b4e26081e71159089e1db806b00d207ec19f803b00da42ac113888b065214248ba8ef8844f01ac03481fb067e00dc01c82e7076e01ac034833f006a00e401d8227117e0ca4754825f1be9089e01c803b03c20f0c75441fb80d601a4033806d0032089c0fd83bf203a16a41be806b00d2019c0368019103e201c3f88809104e12d435e80f50d9e1bdc2c283b70c4a285460a85990a22214c2db82d30b0116a64668359121d160690588d8877f26ac46f8979142a078419ec1e71165089e034803b00da089c0f381fb0a822cac2848535067a45d478f83b706fb245c1ac88d4867b00e401d89ab1166237c1db81e11d5d0c4619e806b00d2019c03683110032160407a89d708461c4c01b803b165614248ba853509262b944b189cd215622dc12d837d0a8a156c398910086fb14d401b803b077e265c3408ee6867b01a403689d701ea1c4c01a850922ea1cc4703431193ae01a4035837d0a0a0cf418880f50e2601a4036850922ea1cc4782458193ae01a401c803b00da14248ba8ead076e26c2291c04121bd141615d850489f70784a264493a2e23da4101448b92b642ac44c44778d2620f223ac54d040511be85589a687b307ec9f443c78786237c19288fe87870ca419588be844f092c42040f581ea523c113892b03f60d6447243bf806a00ec29a8e051e3d0e0e2ab854486fb240c1808926863323cc180891681eb03d41be94008623240c470832713ad03d680e890713ba03d43dd4227920e2774180892a8377101488840f380fe02f4079933681eb2774483850506020aec495401981ea01ec0dd854700320e0408c822703f60d02149c6c521b5089e372831b062e1acc10683d909f906ee2a380b915de0e0408c81bb01ea01ec01c86e50232142427b869d0d663e441a08fc6843f1b9401482b90b5107ee01482b91621079e12086372601061e02580490d661a9419041518096011c30b860b053503d6026804b0092151c37284fd0d66511a063c161059244b2060c02d007e4b4205dc5b7012f45fc10040878a6e122a027c62524c9005e029800b002e013c670817b02ee33d42678cbc80ab11bc1e3404f802e014c00583b10c1e1abc30886b10bfe1a6c04b817702e205f467d8d250e22148c8028055009e348422680c3084e3274043810101762d141a38be681770d9c04cc531151d013e0298017012e05dc2c88055234a344c0b88cfb01de1ac430890050bfe1a6c0be87111a4a013c00583b10b1a0bc47e58099193a020c0608d1f0742031c05d8d2b01ea34547fb81cb04020d843a040f58d0200d42c8858f009640bc0158f6b01423fea063c58d189606cc13f8ff68183014c02883c708de47e469340bb802e025c0bb805302fa34940b880550b2246943588611200a1abc30785230bfe1a6c3888757014e2a8204cc591234a002c1d8817705e23f2c35881710c2240142ff869b02fa1c442c68281010e061c7fb810104022b041b08c4a80ab005c04b817100a605dc67d80ef0d5e183c0be852300a201540058d170182033c64e8d21010e061c0808d1f074202649748fb1257a400c7b69342813317fc34d87111a4a18441378d131f1e48c204bc01700a6002c04b816d02ea33042678d24812f025c00b803500a6014405d800b07621abc358859101ee021c04c8cc1193a03a406180c11a42345c1ff91a505e20c446898fcb1a2a0b6c07f877303cd026635786b101ee025c00b803500a202ec307859102f6313c29180990186030410f83ff018e4694178831101ea33540a88d3c81eb002c1d8858d18021d5c4178fdd009a333c267800a818f002c6b184cf198d02660bd800b010e325c2678cb2812f002c04c80f5012e)) (q (ReplayFast.packedGroup 6 0xfdc5a6493d81ba0fe499949398f821d7a49ac0e9259124ae2ff8708924f15e473d491f881e194c23d491b903215f248bc6030bfa011c02684808b93172479b48b384be165c16448a78ae215bc79945d78c0a17f4a0143518b2e0fa42eb42c986a2284c1bd82c886a30d4452c8a5505920d341c08a0285930b2452b88a706ba284a453d01d114d0b264598a231e6227c44538359059122ce52a835114b2291c8ba8535092628bc4598a3b0a823d92459c5350d7a0d4452c86cf114e1bdc2a5891d096a190c2f7858914a60abc42c93ee914f229c1a88a591406246c4f8832506e60ce43988ef6914f280c1a88a59122e280c48d89f106a229641b988a7116628ec1d58a46923746541a88a59122f284c1a68a5486a3158c1a8901714250d462b1942b14060c0452a42c9a03a284a0b0c2c902c20d42487c6bd15d90c9e19386d30ddd241e30f848f0cd51d062e38740920712d420483b72322285448088290ada1f742194901876e43648c848ff80ee451247ed46b13811b2636286c915890ea61d483bc91f302040a448d7846608bc13648ad8c5e192c3958682915302f497e488382460f8459147f98246141c3fc93ce90e7032499644938a9a124a40ed005245a1ac416488ac878f033437786eb078e44aa2f7c5f10bde2d2a3d4c0ef02951c7620d854b22191b8e20d854b1b251a362a690128beb088c346459d85720ba2279c0bd210213b21d5c6d70836202c2a586f70a5212d428785f10bea1c741d588788837152c43f918d16d2106c0ac441d87e611c49c9441b883a152c43f918d0dc6106c630859d2026191c27946e38a9621fc8c688730a5a220a20ec41d0a9621fc5b4918d0e263dfc40e83130052235c80985f30e321a3c40e8f7f0dfa22a43d4824b203a23f437148a9903a0d641ad8a75084227d2441c41b1efe1c64809881d0d1e17a438388a88b3b152c43f881c883b152c43f918d083621cc4418f7f103a22a429384b510fe152c38c868f202617c428788070fe251942f9881d1efe2da48c688d70a8616748088b9317ca257c20e459d95ea24042ce48d78a96463420d8bed1382023c59248a989e63182441c2070bd248d23d4cb5320222b9a371c62f160224047cf8af50b3b107458e44f3966240445fc441b8c86106a168c58505b60b44a0d859c87834cd484483c109e5176e2a3942b0f51081610285db0dc5054e12380a102a642f23fbc40109611ea62a4854b0f5240442a4854b12d20e0408c8f49041a195478183d5058602d454e47a9938e023c5f843af88220eba316ceb91d62168c751443786e6254a16ed1b5275107c6019802f22ea07c2013c02705ba235a013c8f91386009c4b98541110622cc100920706b622a216ec8f91386009c4b9888311660b72013c0270a522622013c90311ae009c16ec3590401009e47c89c3004e3cc421b89390c4a2682013c8f9138618b4122802d006600bc46b82dd1272029c2a18de31bfa009c8f342dd8c5a12d436494650fee1ea43f69015048a00c40178e410286401415789bd06560b72316c033115218b446b84b50d9251943f988271ea22682316c8a911f2270c79889390c5a10de47c89c3005a00cc7988939081210dc3ec87f111fe1af44de490391f2270c7988939005a00c41d389a091ff12d4a3248f9806200cc4c4853718be268247ac36706ba29ea479c0ef0291239698582db0f321dc426c4035806a28c2470c03517b5237e01a8b7a91b300d46ab48d5806a30fa466c03518b9230e01a8c348ba300d42e848bf806a4f0a289c0350a2522ee01a8afe883f00d420f408f806a023a45bc03520a922ce01a8f4c915b00d48b14251806a0942161c0350585229601a8bde913b00d4a0742bf806a0afa44cc035278d225e01a9396912300d48304163806a058a089c0350225222e01a9248910f00d48b04855806a4332429c035219d210601a90d0907b00d48654835806a41d2411c03510451f4601a885486ab00d41aa4417806a105a3dfc0351fd11ede01a8fdc8f3f00d47ce4773806a3e4a015c035005501ee01a807a8e8348ec2cc885883a307448d24739806a0ffc827472f82420422045c045011503d61f580f48bc303142f046e985762dfa233c03108cd1b06312946e83fb1b140fe46a58d862c2205bc561016d1a663819132860b156418245118d8a1442349c6251af90e9e31283a68d231894a0c44d9823a1362330c0eb0eb917de1ee93248bcb00a47c2455b8ab6246a2efc029294d174e01491428b6b00a489745ad8052492a174c02905d10bbe01482ee85d700a417545578aae2932171c6990d361a7434b82e28b531b1451044bf8da212fa2ccc6bf24bd160635d92548aa33a4ca04453da5e2002a11ac035080608d483a4505a63215c484044d981d203fa045c0cd0115134e08e80e9001e4b7207ac56d01e9130620c93a889171b84a35446f8a5214dc4bf4415881e4ea21ecc061009a012403286970d3a40e21e3c12d02561bba1e1c81f24d221b2176c02905d90efe83f8b22873b00a4163439b806a0b0c7ff429584ba0a521bec035123d0cf601688ba85ef02fc17b400f8ece1f3400742df845204e416f8336865f08bc170929124450c6609d94ca86231b9408c84f8841300d47c5867f0bbd045605c865b06f643e205bc0350cb61b841eb85b51fc202dc1048417219a) (ReplayFast.packedGroup 6 0x31e635c918298eb1b3c92286ec8d771aec3764c6f9baa37342ba8d2a960712d41958b02892714d4280849296371cd43874b1396262c6a625cc4b18dd31ce25384a500f50d4610e835098e3090c0154c6f9d3e3cec2b78f4098d33c4c2ba8e9498c70e5c7824c6198c20e2c1c48e8498c33a341ca8e8698bb0e347894b1396263a742b98e9a9897312c62e4c5f82aa061262ecea10aea3cf2625c5670ad63a72624cb55090e2d1206bc0d7249d311e3198ffc96cf180c305868889fb158c27e872896b330cc5b34b0782b22e1c1808b2e94af431c5ac45518aa2295c7474afd95fa153c5834c438a5214d45d04a9395262eda620c00b0762029c4c445ef8a9614a42f74c3f82320c5e1c083168bdf12d42f74c3b828240d261cce631cda168c72c44818c9a12023d7cc230f5e309a61ac40307fe1a2a57dc3fb15f530b600583e907ba36ba535c329065629aa0eac1d518d920fe2a088c28be320fc37a85f110f2404a41dc047009a11e2155cf2b247a3b32153c40910750a9615282a700f50aa615482ab00f5305678b8e950ae23c42605c80b1f5910de36b8436973b2e741db8c0a97e31b541004bef8c9e49fa5ecc52917b12f9e25a8f59292520662c4881897cb15f43a2841a87570dcc1d544c38c460b22229c64709851046208845297c34d9c8f984ec88231044a224bdf9ec61512593cb2717be3a6c2b58f3697bf15a42bb8ea08e8f18743a3427b84f60a1c30c4505810614125eec3a107ba0f2a5edd07d12692f662a491c097671e243c5877520ee47dc0854bab81de4b225d3c92b132637525c8c137098d264e46187568a0b033428240258146009246ac19911a91c760928992883f156420f45d18a521c7223ec6f9290109ae135847c83cb084c0f241e38c9a078a2abc5570ba10cf6062833c932703144c948998c2e22625bfccdd069233e258ccb190cba2cfa5bdc13b276d24ae34d892a969b1b74a514b4b827e131a59fc5630e692cc623789990a6225b2592c0e1095d2c7634b94c8937f3b7472d82f91da9089e11389be9633450428f447d8c1e181c23e4b118ece13b23d4c0830f512b3e50e830114111bce3798ace806f3f347ea8036961303848fe4acfa61e2eda55dcb5506b22a924afc95f159e2aea067c0c3019e3862577caef1d892bfe092811f1c5d2bee1ff844e95e702fc0628de095df0bec7314aed81e6388a572c44f0c6a114c20883bc959304740938e5c958b2b1477848418d361ac43578840958b3af42d18ee295830bfc17d8ef686c70d8c1004aa1872e3c1a4e6c933128e14ac4bf493392662664299896c931b26344e64a9d8aee1e3a1e8c3d11de1196632c916e811302240544a618a36151252cc5ff0c1e11324c4c5ff0c1e11520b0c24f02c2262207bc6b10d5e03da52bced30aa20e4c77a426b89be02ba132c26504d6186252acf8d2411294e2ff861104e529363019148909717f442546f38b8e16fc5d946f1864a2c02347c6f10d1e1bca2c3c5850b0e3132524c63f18c5291e8d091d8947736f469c88b3190d026604c8a969463046419c425584aa03ca517cb3f2842312a511c22f06812886005826d18fa359c4598d3094274b3c15b40f781ee1eda501c15b0055229e2138ba68b93229c2e449f1819202f4711466b819a19aa4f5ce03053e388a4eec9af012a01fc70f4015802a02a24ebc04b00f5273674583971da927264e48f3907c63c9a4e4c3ed07be3cba173c22d04660b9a20bc4171f111ab602380d100f519ae05f8e228cd30fe435645e98cd617a433449c38aee3b924dfced51d160e4476e46ad81ba1ab24dac52d1e8113f60ca84fc931b0e641ca8e90906b39342ba8e4e8d5b00549b44011808a0042087c6fd0dfe043c39889b48c2b108c2a246138a96153427bcafb17a5043e4df810f0c2605e4087861309ee064c08c817b0c2a451c35682eb23b6094c350ccbb01e6325230ac6ad0c2a180435082eb1386483c8ed46a18d5a08bc46b82ef23b513de08789bf0c261a8435584fd09ee0fd44c686ad0c2a18040bc817b106a09cc4e191db05de08bc45f49c38c2a180413986ad05d6476a41ac10f137e184c0bd81790d421aac27e84f707ea263435686150c02208c41a822d05d609d48ed49bf8dfe1bf439846138c26375a4dec2d70691184e2b48ddc821f184c1798dbb137a362c0ca818f033233c46848caf01de043c3bd8767137e152428693291b6e05ec64449bf937a362c0ca8cf10c260bcc0c78d0901de043c3bb8783033232bc041814a937b184c35086ad06da42dc35586150c123f1c08c8fff027a13f427b822907ea144c41a80d3052d184e6dd89bd0c263f7a4dec9bd0a92153437f8701161e1c0c5b28301184926f66dd87010e061bf44de90bf0a962f824dec6ff0e061bf45fe89b986ba2d5a4dacdc51a5a15c46ee49b18e3e1cc24d5c5ff0c1e11423b4c45f262a1da42fb49a784ba03ca4d1c269284526861119472931345540154983896a2c0a38ec4b50e3925e623284d292e72e445d59493173d25be1ef845d09a51fe623287f892c7386422f8ee292bf2aec231845d1c41256e6f0845f1c01254e706845f1c9101a686a80688bdf17bc5ee49458a564d9a46fc04711bd1fe605e84d284cf099c0e981ec88f703bc1f591750ff102be307860708f500060208299015e000439f4941809a))) (q (q (ReplayFast.packedGroup 6 0x3de1858bc281cb001c07b85ff0d361c2c0bc817d01222f0c2c69221263603941fb851c81cb03943578139046e0cfc4a0831081ef001c0bc8bc3000e05f446680f706174ba46ab40f78c2217fc0be82730d62164411880f720c609661748a4681ef17fc2c685dd0c0e1a244d882971a360e2c68b403f8c2217fc137800b0762344a003cd65007e001400386b10b2245340f782ef29162f0a01fcd65007d02863588591139a07ca01fcbc3119a001c5d48ce114a602840ba84e301ed001e6b280068013002c6b984cd1991001e5e18009037a096402a86b1000a3384177854306724b6496b84b109564e5422c800702ea355a003cb25000e184401f905c852f0e341cc8d5a807f0bcc186830b002e351401f8ca319390966004800519b606f42a185ff0c0e1a1c67086111aae4b048eb8296837b00146a340099786002430885ff037a05d41398ce11a0e31da0dec00919b605fc30385ff0e621cdc3438445070500260038cdb00160ec4358809114c2228417592bd185606f459580091a72096462d48a199b6163498d86110e62351c90e9019114215126b2c16f02f61aa2660d2e1198135862c8858f005704e481a8101005602d441e4cdb80160ec466d4d5f871a36526a3c6b10b2208c46a1c2ef2599273667082ea926724cc4e6908b0a7224c269fc25301e5323e6bb83951ac526ae0058dd9191e22cc69f4841935615121c7cd651af20e3c6c746a98d461aa442042718c2217fc1388efb059121060cd81971081334e669800a935f002c01980170ee61d2483b89af072e31fa10bc217044608646a342179af6085c6aa42ed8b961ac41768611119a3f0c5234d19a506346c1c48d18992723345234bdf97be493a55bd2e902fa3f940058ddf192622cc6a14a9180162adc5484d5d84b240a26acc12502563322665c3971aed002665f800b0066014c97091c31a7203ac07f87710eda1e64004821b19950026004874896672c9459980171b8e34f46e88cf503f61dec9e74d139a263f2c7c782c89aaf28841cc8c769a9f08cc340940498ef3f9463b800a9a7334ec2bc8d389a9b37442ba8dca9a0f05d41cc8a209947014c01f83991945334e26484cf19a529865308175135526be00592fd135e341a01fc03f001600cc39f87610002469a658cc9d195a15e46584d23a0321512670c59123c12c96592800a97531ac417786110bfe09bc523d1a1148e4772599cba916650fc667083f11a4532fe00583e507ce36ca140c6a30d52012c1408cbf1081001e9838006837b06f40054ce99b9e36d42b88d2498ef344c63b88b31a51339630385ff27d53386097812d1a312cce691812319c1261e021804119c90b7632d82dc923f019402f84b08d0b0adc4c385bb1315179e30385ff0bce1a123b9c7731a3204846704773823e04ac67445e7a0c61a22240c45f09011006599836f171501ce2ee80730bce1dcc200891e924f249c73e4d4b87e634da560cec11582397a6a4c445095134de222902a964b0f741f38da888e711cc5924c7b98f62f3218ec6e50639280e50181609a6b1b3c93586ee99db33b45b24d3384320042698c1590f762cba67fc6d319fd34be8ba8e9c8de303349af4039a80e094401c86f09a5b284ca03854b0a9a09447b186f0999b2bcc6668dea9a3f15342a58bd29a3b34747724cbd997a381a68ecee31c323b843b48e709a2b30942a48bfa96cf48e47d78f6316ce3fd48934d0b9c5a38dc17f8e3a8d671acc27c4cff8da22ca25c0c02b10aa2e02378ccff14d61bc253accf1155d1b2656b8a87155e1b244ab8a7491b323645ab4d099a123ba410a8ec89a1308641108eba962f27e44f7854b13d92bf657e8b169a0b04648d78fc688f715e423d424384862152283c3eb0a0d33fe5358aa283cf18e40f34b0195ea121c5804cfd87e64e6a679c55d0e6e4372675cceb1f59246e2c4891a94e708041808a7299e329fc1808a6c99df121c93e43278d7e0c9a240c3df20d10c86023804d09010c6e190831b25ae1e7a128c25114da0ca45574b0b86723bdc128c32b161505a60b4825099db30941808b0e96172abc1928b0a99d7202c43f820298a33d0472884cf1e4928be5178c5099cf0dcc56f4af194ee0d3456a48d191a22fe246ccbfb06022c1245bc8d906f62bc40a888b684b7187c12d4ce39fea26b2226ccdd0899337e32782a327e5058e35786a30d62058c2924cdd8c06182c341446d88da4e7a668c0bd267d333e017913f0cc1333657980bd1c25331e33c827a9357002c1d889aa998b08bc0f64cc38d6240fc1774cb9a84e3b6c1c68e889933326465c4927924e39ba65ecdeb0af2380a64cc5c9193132e62e48e9c977f0d6c97e41d383a62efa657c3f9223132ae1fc9412994f02040418de0994b39bc2b78e809943180c30586868e1f18bc3874c9f893a4aba58dc2b905d51fde58d87328cff038c33f87f69937212c9d246058c0a18343434c999d4215b474d4c97825203fa645c0eb26e2519a011c9a304d2008c9d84c8987320e3476e4c878d021cca642c0eb26e20cc2397c0bd0f524a3c8e542f985f21cba14cc2bf05d5000e2678e4c80030a64000873f0eca000c8e444a38942128c7d44c8388261064254407380e64e22640c02924b931f663e8df104be3a9263ec25d04b237b251ec5371479130e31584c298f72d145e4834d15ed) (ReplayFast.packedGroup 6 0x39e029803f000e4c7c8a68c031a52039c6de83ff249e14247b281410eae24ac169921881cf15dc5954091800e002c1d88bf304e1014e0038d2500a600fc00583b1263e45346018b2b012201ec28983ff1b5636d467480450742138c67a811f01ee296407340f7808a002c0038dd107d200cc243842b0bee32343e4873f0442087402b8d6303a234f2073c0071ba23494029859101be039c67281ee81cf002c1f4800700660ec45f98d3d077208743e340918016001c6018dd107d200cc2c68591023604ec0a0813719aa35dc67a80e90446148c17982fb041e354a02ac00b00aa0edc62a803b181d015600583e9006616343798bc9177a2edc5d085930b7a1a94834403f800e002c1d885ff0d3600fc59580f71312015429b852919a6221481d87110b1a308c60085bb1821015600583b1000e03dc59592a9012216446928dc70ade373c02a8dab008a133466a8c41105e1edc47080e7020207cc59940f7807e2cac07b80a1827a14d4003800b0b1a14a40b188c30141058e41f8c42827b001c4c940f7800e00fc59592a900161a8c35785ff1a4a371c2b78dcf00aa04f40b184cd19aa03dc27c4163800e2cac6928dc70ade002c8ba83b718aa00ec4618c0e827b001c2c68b2b255234946e3856f1b9e01546d58045025a014c00580330de613348ba8cd506a234f49748cca807f0244003800b007e3742048c00700160ec409e8a59012231bc595413d800e04f40488ba6827b001c09e8163132504f600392a9197e04f20b1c00717ed04f60038d251b8e04b402983be822716344a1893b0b7624da057c047009a02bc003800b076229643f78dbd196e109c54f892e81ef0c7c16340df8b1a1bcc5da8225177502865ce85bb173500fe2648dca8073001c01a81828057001c0058dc7099a3352004cdd5000f001c03080650a1232a4003c5ff0b1a1a6c0038009005605f40bc8039000a1c2c81f930918ee09ac00289ab00162cac2b88a3a8073001c0048179005602843d8836b05e200e401f823309464df201cc03916b10286004817d01bd00fe9618039056d00ae0048179001200ac0be80f6805700fc00480070bfe1a6c5bd870b012200aa01fc00902f20284004803f01ed028601f80df0122028206fc6b10d361abc00386a3001205cc2928840814300fc30885ff04e61644118858d0bba233435885e704b100fe0be8009800e1a8c30386b10bfe163434d8009014200fc002903f02f615040b788cd0e16330c06f930918562cac46a8729013e26ac2a58aaf1f8e33c201fc0a1001200fc0b788cd01be172c34340df90460a0490e88d50b8a044a050c0090d62163406f800502f6058c0508a2105de35741648543027a30ac4fa89f313de26544f4413d8d461ac409e833925b2235408c831a82c7002406f817b0d36001400386a30d6216342c885dd046206f42d582ef1856071c01a88d502c64edc1c78b1718b2341469640df8c221ac42ff803f04e602841778c92807f05ec004c0090a3900e66ed8d2b0ade3732004c009000e1a8c35786b10bfe1a6c0ba8525007e037c01c8681088a1c2c2a24039801216448d2821b1856001c0ba803f01be1ac434d86af0d461494466803905de002c1d882d5052e16ac2a191d728462cac68c807d04fe085c97282ed1a4e3f2c58b835b15050bb6005803300a6356439f8761015a32d42b88cac852f001c004817504361ac434d86af0d461494176854484371ac434d86af000e1a8c0ba852500120a5c222821b0a890a5e00380090b22469435882ef206a050401540df8b22469401c86b105de0a5c61580df086234a214bc591234a1ac41779036807f1ac434d86af000e1a8c0ba8525001216448d28611000a3f0c2a24039a11e0bc4015d2e31655002630885ff001200ac13980a11aad00ae5e180070d461abc30886b10d3605d429280390056028201cc0090d620bbc01f83390d5e001c3518353061a0a5a004c0390b2218442ff82730462002201cc0070d461abc30886b10b221a6c0ba8525001208c4015c0051a4500265e186b11a85001e0158039000e0024569826b8d020dac0028543208900e6003800905e2086c1b58ab70071086e2ff869b061500e6003800901ca0dac66d4009801200ae0bd817902de1aa2004c0070706001481f86b100560ba42c685ff0d361c2c984800b07620b54004817d02e60b1c63b8f6b205e085c4c38d19002e002c01987730e7e1e040d8883d135e0e5c073835b1a0223e463f4009800e0e0c002903f005616342ff869b0e164c242a08543119a002c1d882d51a321c7c13f851d042e027c35882e9185634641b68a910a4e16340ba91d725ca086c00484df09c609ac18e86c90d9e29cc01c8fb680130fc40048cc1062232c41cb8ccf01863482015c0070b22163c1fb817d02e600aa1fbc69b0706001c002903f0d6208cc8e28543198651f41fb851d806a05fa1fbc17523ae0e040d9421b9a5235ec6a08cd91a1e014c6ac821b199d0e0e28e88cd000e0e0c1fb89b11a311a1e35882e91fca291a28ec007119a14740be81731ac114762c8851d234a29840bf451d87060fdc39b86110d620bbc7f98a4687ef181c2ff858d0d0634ac6ef8a2f186637046af835d09be09fc60b82008707163484793091fd50c468e18cfa861700146a7870a81cb038c1ff8890800f001c0be817901ca)) (q (ReplayFast.packedGroup 6 0x3bac09691ce82c308bc0b0818d02da38646f9806901e5058673880b31cb608bc753807100f201d43cf8ebd02c238e447282db00d24d2426c817b05fe1dac7768edd0f0206740cc8eef1c3214343d441619ce2128c1178ea7006201c403c80750f3e3af40e58043046e3bc4031817902ee3bb46f988d700d2020426484f3148e0d0c47c94570f0e0e7c3ad81611152066470c44f3859646a491887930a164cc2264d08d11664982251c0b31cb603bc07484551ce104ce1ff83f9229502ce0ca81931c32128c71c81331dba062c0cb8e711dde03ac04181c9068e05243c287870ede1d9c3308ed50166118c2328ee51dc60fcc3cf82908947065476e816b1ce2064c0cb8e191dde05e40bb8eed1be6143405e8347029a12663c3876725e912461398cec88f3031405f8df323ae3862236c1250a0910c62188e3888ab05ac71c4443834a32221e5ceed017e0f2c3c4878b0ec241dc22a84431be51156776811f07961e243ba8171105a38e221cceed1dd610e40b8844b899638e2221c07f26524d9c990846508463b8499a8ee2887337cc21c8eeb025a3bb42ba80c5038a110c2798e1888871e343fe819f1cb6220c7718bb30846107221cceeb1dda15d40628ee507d6002a218cbdb03890fc627383f0883f05049db428d851a3af21fbceeb09be3b8a1f8c4dd020106f622183f9282635a406e844307f206f49da43cb8ad6082a1e2d3cf20de25121dfc9f113d627c44ee438f85ae4d22184c30902aa48b21c1ce0b1bd615bc7034309814e09148f342d5983a29e210fc713077e2bd410f820f152a0d7c1b08a250f5a2f2210fc6e5071e0e0c43c8fef12862e841ae8bc90dfa0d6c1ac8a25152a481c10d83090a4e12cc25e84bb1f7e143c16a821f17250efe1df835b144a0f141ac8a94878b3e6c1ae8bc8877f2e844ab86c5176d0e3e2a5854d1742335c5c9438386e21c5c3908f7f177a2bd48088b9286130ae44a1948f1796083c3728ba106122d0c39a921306b62892184c029114a221c1b6830886d70b6c2884353868e23ca1a8cbbf11f10c7670b82fb1c1d0c6e1e285c323610c46188835906ba2ac2188c3710c6a150c18880a706b22aac18d94b515590c6e8c0925909064892188c35913d90c3e231871c861b3ef4360430b8c3e50ea182c41f14de0c1434f89648613050c2e842f18a5a201210fc405043d0bb625a82df8a96246a15ec6cf231a46ac7a741e9857a07a216ac24718e1003e061845f001d0b4e1c381b685a34d247284297880633744e54289961a308c1808b6285030864344427b86ba0da4507427386e2339a0f4c1e905d109c61ae8b4084d7154c3dc875e84cb0d741b38a84812f16dc2df809684c7340c6f9425995ea10dc5c9423196ea0ca4571422b909a10d2112cb5d18ad00060008cc684430004132421f8002311a10dc00119010866000827a842f000434c420f8002087a0f9c0011175074e000902083a3000491741bd800253320b1c0010b69052e000830e827b000494e411b8002112a08bc0011f41044e00086188203000435a40f78a9e33aa073c3a10795037e42c83c6815f1e7424b40a1849e280a04fc46d08f1024664f868a80ab14a45f340078a52001a029c6cf19fd00fe18482de807310e4655403584c6074a00bc6c705a1002e09683be80131c0c40e40078d8a240a002c6c512010006000806500c214246548001800e17fc34d80010e220012000c00116960022002c0071186001400583b114b21d5a004c009000e230c002800100160ec44f0400999a60016000800700160ec430785ff002e230c1448dd107d200e432e8009006a05ac0bb8d0d08aa323401f808105a636d4115842b019200149978cf50eaa1d7c07787810f8605240a58495068e15246c6819d1b9d00d60048017000e000409f800b0d46181c357931f229a144c2638dab1b6a00d427e8d0d0e621da46278cb30d52045a01cc00705123744000800b0762183c2ff803902ee11546468b0901be10ac6da4039800e37446198001027e002c1d886070c1e335498f914d0a12144c1ff8dab14b236d406f853d091e124424380f7181a05645f181271306272c2af809e805704fc9db40178002001c00583b1002e26240bb802a802f001c4618dc7000217fc34d80391ba22cac01581770e22002401f836b045636d400b8cf50ada0104091917500a900fe003809125d2323a01cc0071b8e000400586110bfe16340158177191a00e46da842b1baa4c246b1827322ea09745124039800e0bc48318c8e800b10ac064932f20f21262000c00700160ec42c685910072018c025804d0fde00046928ff71a52262c4d28f2d03de00144e28539188224ea000c03900c2018c03280070b1a16440008685007e15d40298c4103de14243f7804d0096002c2c68d3b1aa2015e2cb89a480a700fc01c858d00021a1429a8112807f00fc01c400180721fbc0268c2d0092005c030805f009600f40328007001600cc1d8860f1ba233dc057811f0002116498280570f1e14246a640018fde012467b8047196e047c0258d55000e37440268c2d002e018401e806300164e84648805700020bcc17d833f1af500fe3f7804d185a012400b804b007a001c005803319ea354c6d58dd1023e08641d085a326721cfa01cc00700160ec401f805314b20ffc97c803880a7014c07380a11655) (q (ReplayFast.packedGroup 6 0x1e609d80591d1601c472d826300e2396c01f8e1900b23a2c02180d10d5a144c1fd8ee31dc24dbc23f8baa80e300fc70c8059035601c201fc0591d1600fc73880790342396c05f80b302e605d471c8df300fe24d41a4877706ca4aca059c0591d1600fc73880790342396c08f81a907963bba03cc05900e33224745403f80b23a2c05887650ef200fc5d58e5a807f01e402c8e8b01621d843c48d690166033c0d78eef00e23b5401f80d91dd604b406940d981e20b8c1f840d38ade082a067c0b300f201640a180ab0372089c2778d69007e13a41ce8100816701e402c8e8b01621d943b78e39024a519c16580b32452089a059c0591d1638e409282f7035e3bbc236856f1dca2e44775407980b23a2c058808300f201647458e39024a1d943b794670ec61e0c0758359029101e605582910702010c0388ed502720cfa03ac3e1001501c602c807480d3012c14840598166396c0348eef032239c407780591dd64f3c3bd87670336386427681bd1be501660348eef032206740cd8043027e04bc02c80e100e101660348eef0322066c097804300b2013445f405980d23bbc0cd8ee5019e02cc72d81911c323b8c68e805907be134c16740698166396c02180791dd604fc06c8e7101ea386402380d311be144c03d8ee51dc60fec770936f0f7a1f04408877f00d220b483640f58156036403c8eeb01ea04be1ff83fb07ea347207ac043117e03640598e5b1ce201347718465025e1dec41680f51c7104be3b387cd26524c542fb8df31dca024477040f5816601342a38b1d01b239c40bc8eed1ba614344a8896d122e1c2423740d988aa063470c80f51dca118c06780791dd602cc72d8043023a03a44b78ee3009a0fd406c8df323be4ca207ac18f031a01e4775813f008603841ff807080f301e4738816b038e03d203cc0b31cb603bc9e7877720ee1e0c0de8df3010201e40a481991c320d6c45440f5831e06340598e5b008638e407a8ee501c204cc038c9d70521010e0b080b31cb601c473880430646063c0b589bf071e38e2038d14d00860c8c0388e5b01662632038c0431dd601c42118323131a03bc097897120ee1e0c0de8df326ce38640cc8078837b05ec0bb844b1dd9030622284491dca1bc47704071808601c403ac0751d1501c602180b30946396c0388e1903323b7417c87770eda1e0c03c8df302ee198471c40799dba02cc72d808106a501c602180b31cb604842518323042201c403c8083037a37cc0fc8eef033a3b744df82f919a21ddc3bd845920ee03042559367090a3b920fcc0b31cb607e47768179137a38e20fcc07100f21fac2868ee503f21cba0dec0b31cb60484191817b02ee3bb471c82d72692322c4df850d037907de04091f8837b06747774075837e01d20b0c04300eb0c8c4c64045808a00cc1ee878e80d34d8c02ccee312c611740cd8eee8087084403a807100f23b543cf822f046e3af47538ef103960584745805900d207dc0de8ee3067a108c02184491dc20f441d083b906ae1f12021cac51dca033475380311d7a010c77689c30f1e04b40928eeb1c720c641e894170b6230a219ecee5019a08dc034822f1d4e00c4038807900ea1e7c75e804304220cf477689c30f1e04b40928eeb1c720c6477083d1114d0cf610881751ce20cf4092817d1c710cf6066803100861d2439f87950ec24c5470c91d702fa094c9858e38837b3b5411b805900d208bc753803100e201e403a879f1d7a010c0b08e8b03ee3b940668211037a1e3c2b885791dde137c77541bd823e04b40de41f79daa08dc02c807903ee40ac5f7921683ef3b54117823700b202441e88ee100d205847458ef100e201e403a879f1d7a11640fb84b108460cf477183a10f964c3219eced5046e0164048822f00f201c40b08e8b03ee12c48398eed07a201a4753803100ea1e7c75e804304223e5c2388eef1c3215ac05f878f277e04945ff8e390a1a0bfe0b88e7083ef116411782371dc201a4753803100e201e403a879f1d7a010c778821120be1934956808908f2475c7388e1923961d943de874d261a047c0968ee3037b132472d4091837a4a8a034cef107da0fa41f18ee51dc23b8c49e92a3074a024202cced502c23a2c1178ea7006201c403c80750f3e3af402182371de237cc0fb805900d23bbc0d781a90362396c7388e1905fe0fbc1f183f685ff0314108807100f21cfc9ac833d0ec23b94211932903f3116425540699daa05847458df3018a08bc753803100e201e403a879f1d7a010c11b8ef1042207e48a68eea80b33a2c02c811f025a396c77581af034206ac7778e7109ca38647718ac500d2119449c83cc83f304b41f7856f0f1d07de76e81611d1637cc062822f1d4e00c4038807900ea1e7c75e81cb008608dc778821103f2396c08f82ff03ee1e443d1873f0efa0fbc1f489a91dd63b84167c3191c7107e6108807100f201d43cf8237045e3a9c75e81cb006205847458df31dba0e7c70c819f1ce20b3c0968eeb00d21d643d081f909ca2b12034cdf300d24bfa167c21100e201e403a879f046e08bc7538ebd039600c40b08e8b1dba0e7c70c819f1ce206b477780c51de213cc3c68759038a0b3c2b7857108463bac77280b9249d13ce021874d241a0fbc77184c989ca3baa1cfc0c51d7a010c778807f015a1d943d081f703f20bfc5628e5b09ca) (ReplayFast.packedGroup 6 0x14fc2098639014e44e403a80c10fa103d62a68929090e03d47bf830520f503d643f87450af645d45c440e7948e094c1b3835d291e40346c180e719ae29f4078c6c301b1039e1ae8367148e028453d892100e903863208407091211a206cc6290c8e14e42a690a710e21f6c3f08f6701e64312069d00d2035033e8068ad8818f2b64544817b0ab2513c57840b385ca291a050ca470c6602cc0638a970a7e104c053913901820282063ca47296a23d2060c673109502ce471835d118d02860ab87d0813b14fca59407181422abc04e82b7208e2b5403880a1155e14a4205840915462a542a1905b0d2e159456b854b0ac23d02050d0471f022b5204ec2b70a5212d405080b315ae152c432809c816701c486e40a1856e14a425a85470a1e202c826809d856e403c54383710835026e25a8409220501d689c816507f2029c90884eb03cd01c6828807500e22abc29482b680eb0adc1ae8ad500e22abc03a8a95163205643958ad706e21b8a03cc54b101221f423b850e80eb0d7456a854300e22abc1ad89f5291e2b5c39a83712966106c6058aa280e33e04396406b881e085a02dc6e5186e07ca022c0b90ac20dec063824f01420f4c20b401580d60d740358015008a384c02d81771c1a05b40258e170092383c1b488e500e24f8c05389190faa242a038c06b06d200540228e1300b605b48b4889480d70114709805b002a05ec933816d00d645a4494406b86b60114709805b002a05ec933802100ca22e405389b30776251c1db8e1e802b0114709805b02ee38340258e170092383c00a88e500e100560228e1300b605dc70680791c36018402f801f00c601941298cc5002a385484682db06d2238a02dc05b219237840228e1300b605e4713806b1c3e10bc0b58e11194e01e470d804b1c2e0b2c17088af1c2901ae0228e1300b605ac7088ca71bc201e470d804b1c2e0084032806b05960b8470a83bb04be108c04d406ba192016e706805b004238fa02dcde100b60b2c035405b8092383c0258e1700b601c2035ce1f0092383c26c876b0f92013471083dd00f2386c0258e1700d638ac2d180e680b7097c4724045808a016c038d0b91c29016e02280491c1e047c0268e210096385c03080630062084c03a8e1f00e2432470688e500b6094c3b886690116388a038c04b1c2e01140248e0f1bc2097c472807080eb012c70b821300620124707811f009a38840eb83dd00ea3784579825f10ae1d24472842f20ee383471392ff02e6384203ac0751c1a011486440758096385c10980310092383c08f804d1c42018402f806300ca239402d82530ee20054045809d1c4501160258e170092383c030805f00c601940228e0d00ea2bcc065866b0016030470a88e504a619a40598014813b111404e40c180c2006c0318269134619a4059c4451c3e02762678e2680eb0b2c0248e0f008a383426c87710eb61db4017811f009a38840258e170042075c6998e2b013a385403a8749262e012c70b82150016007c03181ef234a094c6f093af077d01d60268e2100420f7403a409d8596012470780451c1a13643b88799005e047c0268e210096385c030806303ae084c76f808b0e9e378471183dd273a387a022c2cb0092383c08f80791c360134710804b1c2e008403282e11c2a02cc0228de104be3b7c233879707ba1d6470f934b01390116059804b1c2e01e470d82e11c2a084c01882cb0092383c08f804d1c4200840eb817d02e2389c70880c11c464d4c70f83dd008a119c3a6852906b61e140a640c187be2a72059c0791c360b8470a82cb037e012c70b80491c1e018402f806300ca32ec57980cb0cd605c40058e110166005412991a90f261dd45d540b3887a111c10c904280f3012c0248e0f063a01e405993491c1902ce06080b31bc2012c024831d1c1e04840b581791c22389c65381f701de38a408487770f060d4c0ce8e1c818305dc059c3971c2502461ca800a80f301e416b8e0c80f30b2c8644075a62e387a038d0c91c1901ae266841f1c49016e16d84d880b30d6447c404395f6142201fc77720ee1e0c062835080170164745803f1c32010c775805b1be603140358ee500e239c40d384391dde15bc03a841d08823b841f3800a80eb010c775803f1c3201c473881a71dde0164745856f00b637cc06280751dc501c601f8e1900b23a2c02d8df300863bac0388e5b1a0615bc059406b80863bac1f580591d1615e402d8df3018a002a02dc0431dd6016474580711cb6047c03c87750f1201ac01f8e1900b6475c03c877f0fa61dec3e680d100863bac0388e5b00b23a2c048841d1dc23b8c44185f70aea11647768ce31a91016e03c877f0fa6010c77580591d1601c472d811f00b639c423d8ee5012211147708eed07ce15d4591405b80f21dfc3e9877b00863bac02c8e8b00e2396c08f8041007e38640d384391dde03042b7805b164501e60388e5b00b23a2c4168bab05fe38e2035cee5019a4d6a021c0591d1600fc70c806b00863b942b880b2808700fc70c804311be04ec0a08ed51c7201c44de8e5a80d701c472d803f1c32010c03c8ee511be04ec0a08e391daa033c03589a91dba0bec14640cf80e2396c71c80e91daa1ddc3b6875c80f3016474580711cb6047c066843100b23a2c01f8e1900f202ce77781b1191101e601f8e1900b23a2c03c84431ce1))))) (q (q (q (ReplayFast.packedGroup 6 0x5442eb81d306e2243201ec035004e4e3402b8027009a011c01e81bd12d100f602b80270cba00d40268021008e019400a8f111e1e0f7c01e8e4503de108c0f383bb1e1900f602e82cb004e00d4788804d1e1e0f7c02380150186012c76080491cbe072c02b865d007a00bc4bc811d09b23c5c3b587710ec21f3c699874f2396125c24a8f19042a39d429c84230c52002c78a8c790cde146c0b3405d804e00d478881cb00ae197402e41ef818612543f187e50ec241dc8e593671cea05c46fc405d8042019485c8eab00ba0ef4786405d80963b041098031009a3c3c02380150092397c01e83a100ba432472241e7884e10ac78a817d1bf101761ef80c3023a217402e84810d861f047a583c88397015c013865d006a0184026804b007a007401080470092019400a81e70c5e45dc0f7810521720ef471a81f31cbe3c447608f0f1c8a3aac78680c307be03a408e81cb04260e8402e874909021cec3e08425076e10a404283c9101a26da0f9c1e703de18bc026804702a2074c9cf890d06e225a20f3c047009a06f44b341e586e224a202bc0270bae05440e98035008e005402681f30416116402b892903ca0dc40f3420b804e00d49c68047002a01340f9895f0ab2337c0a885d703a6082c4cf83711229082e105835d1259082e10583711221082e849862b03f30d7444a41f39e22117c78741ef80c6019432885e31159009e0138547034907964ed86df03ca24120f3c9e500ae25a20a5c047002a01340258ec508be3b1a013c04d006a011c013809f070e25a44af8015009206740d48e990cd6052c22f8e651cf6474c5d5414b80c2013402480651cc63c9c73c847b02950796023801500c2013403182f3067e0ca4105409f8ac220ea013c035013e009a0b3c97b12863f3c81e87190d9a23f204fc047009a027c025806300ca3fe42f1402786da00d4013805712c2463443c8fef0e1e150c2a0892f103e254202bc0350c5e45dc0328021077a00740308105008e0054026805708be254c78d84cd02971424794405783e6008403283bd21723c74759804d1e4e011c00a804b00c601942f18f39045e015a013c035008e00541b6804b0092018c03281f91efe21f441981e7042e009c4d9814b08be399476382fb120a06842f182271389052e026804b00922bbc2d2890503422712013c827006a0db4031806503ca009c0f985e2804f013402580491392448c01389a50bea059c7328ec705f623dc7f383770295059e0238015009a012c01e80490186117c7318ec515de04840b341e590661bdc01a8047002a0134025803d0092018c032859f063643842f18c390242089c4408219045e3c9c061845b13421d2c3b2879b03de00d40238015009a012c762868b003e094c0f2862d234a13b470041ef809a012c00f8063098607bc164945304ae18b2117c45f0b463b1a10cc2192361089e2dd85a50433117c79c4217842e276a0f3c36d1efe21e43a1887b101e191c023801500c20134031820b03ce276c10c89c103420cfa10cc06100c601942cf85e30d1650541ae83791249079e030804d00961b3c10c86b918ea16dc3458cdd22465054183836906ba079c87883791231079e4d288ab040244944c28527222e079a10cc04d009626cc35d90f10b6e448c4e24217806a337c1b488b484173c0422f8efe83f3259c1b48cdf1135079e4ba8533127500d601a870503ce1cc20fbc35d207a0bc448841e78ac606920a5c363115500d60d281e7006a158c3984035834a07dc0a58034837b05449cf4035806a014e02580470c9e0a6a01ac06100ca142410b85470ab21bf403080650a120f6402d872b0c1a122c0298047009a185c9cf8063067e2cac025801d052200d41138105037a07e435f850104160b3437b85ef04e5085e874804d00921a9c35941bd84161b3c38c887b101e06f4487420b8f7624220a5c1a503ee1cac10b862f063e149c014836d1656018403285090dfa151c031820b01f205f410c822706460cfc0a581a10966140435e84d50fda1fd47a98863231a173c87889c6844f013402492570d660ba210cc01f00c60b940f7421783ee069400e8061020a082e02f804b0036011c327819d0352060c0bf8543285a02a20fcc8e711962df4467405b803600840c3805a83cf079c0fbcb3f0349079e4ed81e7138207ce324848a83cf1cac4ef82b70daa079c4b084ad1f0225ea0f3c72b13be190c36a82b7009a011c4e8939f1286106448e897a837b0cac19488c083730d9403841a5809a012403080650a1213d20d0c04d009619249dd41618c824cea099c5491f7d04be194832500e104b68eb8199034a05fa080c029112e0402084c359069103d6023804d1076276448f40c78c72044c12382428143195c1c38f6080eb360c03a8cf300ea055c05080b399063eba03ac07506b2039c03a8157200e3ebc30580b31e8e2b541808a768143335c07380c1148e01d489c850b157615340508157018e1ccc73d8f37068e3c440d781b1033a39947118e9b0f5219ac24c40c781ce01d40ab8359200e02ce06380b28143039c2438cef00ea0d6405040c181a62b6203ac1571ec6039c6c1815712522a245238b5500ea2d1462480c1171a157429a8cf30c9650a45c493f915d245d415886d327a6216443187ab0e8a160c0df838d0606041c16940c182ae401c29380f480eb) (ReplayFast.packedGroup 6 0x26c1a6804d86b201c2023c01500ae21d404d801b11820d64474403d804e0db41b9837110ea23a200dc0150032018402f804d00ca014c798850924ee12aa00ac057004e0064241805f008e012403280151332016c00d89c50c861b5401e805d0956259c2a6871510fe1d141c0818703663d140df846f0afd01760138019093a251c026804b008e42942ad809f125207944bf82a7117100f602d801900be019425783810cb600f200dc05f009a012c03293bb0342006a02dc015004e1c4c482837313b601a41a6837b1251006e32984ae802b005400d805380c601841a0804b00920c5a00dc35d00ae009c00c80470092006c1b6837303664a6c474824b00a5006e01387130e62018c03080150682006c48a8a131861006e02b801500b6017429380270e261cc400c805f00ca14b40398521003501ce488837b1615017629b88d280b7018c03080150682009c3898731009a012c1b3807111821b3c35c812f1f560eb475f8eff0dda23742db85a32246236a00ac05b0702005202dc01505721b9485b40538096011c032829b00a611ca00ac0150c9e006402f80650cb612ba00ac05d004e1c4c00c9085190e0054042805a802b011c00a801900be019412982a301e612c425780a7192a074202dc05b12520da444a405d84820172034c061009601240318731067e2b0202ec05b004e0174039892880bb016c1b481f880b745a402bc0570a4e016c02e80690137026c00c405d80b6015c02e88d3118e057c29488ce80bb016c02b805d01ea055448a814b0a6a242a0a5c0270e26274413c40f580b60554013890d122a249436784750656030e43d880f121d01a6061806880bb017402b40c382be2cc2034c85f1251016e02b806900b60d6446988e30a5a055c467409f84820a8c327908480b7016c02b8527004e1c4c00fc019003e018c89a91d10c6e4b543fb86810ce248248b7405b80b601a602b8527003201a4042809ba4ce3cc418f8677123d02161ae835b117101ce4ed834d120901a602b8527240e01760ab8b3080b70d641ad888880af05540ab81a50286009c02d806900ae017448840578a8e015c4948747100a07dc491872104020684474405786e2106c405856100ad01a648a835d1331016e0d281a90322006403084c70dfa0064030805f009a01240318065051e0f6425784ab00b63cc482d8543066e1a042a840578b9a015a02ec35d12fd015e1ae8966804f015c013801900ba271c39a804d009619ec891405d80ae277c4cf80270032012c02387310e6a1a04338913b117a26dc36885bb20ce494c4a78f3111cd015e01380570032017c03284af01ea195c38f803c80af00643408387008e01a201ec04b008e018c148829b0482501201ac6250135009e013801900be019484d8825095d009e4cf8027130200d44f2852d007a015c030805d276e3cea02ec99f0a02277a02bc04d009616cc15589c6807b267c0138981006a2794296801909060184026804b008e018c4db8623224a21c44348815202a18544a7949312d227444e9870d138e194c03985b0806b009c4c0899f0032120c02f804d009600840328529006a150c255894f123e0eec204862f22ee26dc8db83b7009e3b0c78d85a31ff2271a01ac01f00c6474493388bd03da239c4db81e11d6d009e0138555004e106400c805f00ca0c847c184b0804f006402f806500373e0c2554019809a011c01a803d0032027c4b4895f0ab200d4013803d009a011c00c809f12d2257c2a3899f018612340e58253002a26040798e03014e253c30f852b096a213a00cc035004e00f4061804d008e052c00c84150036015c02e835d0b16243202ec019006a009c01e80c30296006c02b80a7008e108c0f3801480af187402f8063055a06f400582a11146424c44f401b803200d4013803d0186017c031801b014e0ab400582a111720f6482d401b808e013400c8415084600d400a806502a207ba00cc035004e00f4061801b00ae027c00c8085128e18dc02e894680af006c0a58035004e00f406187050c3a24cc0e680191076196c02b854706da31e40b34019803224ba0e6c14b0e0a24cc01a8027007a030c5b68085126105462a18ae4829700d4013803d009a011c061814b02a215644af4151809a011c0a884c1125d054689c81bc829700d4013803d0186013402384230036021426080198c3e18fc030805f009a012c031806512aa123c7638f2702960a7433388431ea64a6447680191e9240f44ac414b8c7e012c0238f95052225641b687170b4648da042c4230036094c01a8027007a030c30f8047002a01344af814b080e12242a38dbf010a054455c40858c7e1bdc422884306763d4c04281cd25322da481e81ff06e21e8411f4151806a0134023895f00960a74148819d07323a62054c5c11d65006e01a8027007a030c023801500be0134025801b00c60ab4054800b05420b7444d80f302a107be4b381e797c205420e5c05f00c60ab445e82a1001506f602f804d008e018c156800b0542105444d4151809a011c4ad8e028187027c4c780c3139e1bf44e9801d0036007c010895d0c8e15347c0897707b2416c49f864510061b8c36b84ff06da016c47d40c386ba248c1b4836702aa22c49f188dc80bb0f643854057809a011c0a893a8807b00d4a5e4027806a009c02b803d271a013402381bd12d2)) (q (ReplayFast.packedGroup 6 0x18dc02691770a3e0022050c6dd0cb20e1c30594a2809b162ca4780a1009a002432e88370a82304c004865d106e15046048543174a525461240a181422cac02680090cba02dc7b8948f106e1eec2a18af900ca2e5a05bc0a116560134004948f091e187c25f94951ee231345ae901117d10286050804d291e315a050c05b1656013400486370dfa186c05b816703b6001c004861b0dfa18dc0268b2b00b602dc362816703b6166c4008847102e05a4a1b8bcb01422e4a0b4c009102e3ec432e86370dfa0a749d986650bd218ec31e848302d2150c85181d10822113c34b8bed07fa16ba0b4cb931ff22ef20b3c241001218dc7e1827504de024c14e8167291e2f2a0b3c409091e08ac48340b78c3601c4120816703b609d405b80930812123c21a87d90fe20daa0b3c5b90b6e186c00380b71f6250cc379943703a20a745f694932626058205bc07104823f0c1ac8b4280b714a45954055980a1fea026c05b00aa01345b08b2b00121c4c32e80b71686150c41b40b78a9630bc5ba404d809a015602a805b8a820024389865d106d0156004863700aa1af4367863f04a6016c30d85c7016e29fc19582410b02490493a40b786e20d641458311151d016e5ad835915550156367863f0e261974595873522ea260c48e854b211a12dc54940099656059c31b88311f02002402d805505aa3cc494593e5063e33b419a8527096a02dc46c8169034216a462b41a1a2ea2d741db899523aa2ca20b4c169030f2d74a48906682d3315c312800703b615848bf90af0cfa482205bc80300ce45d462b40558342016c41882cb030e015462b81691796140c05b41698a5216a202ac8310f7645d4590805515f2419c40185b722fe2c1202ac8310a0605a402a41a190620b2c02d81870342140c0b48055016d068616581a10b1602da0d0c7bb16422be44ca8b28830f2c3c3dd8c24816f0d645c5405b830e016a052c33303d6167202dd4b5034a029441886370dfa2e9405b8ab300b6304c4ca8c1a816f0b2c21040a58d7a45d480e88310c6e1bf402a81bd2926200c403880f17721b6c5e0842100b708142ec85df034202dc01384bd0976029402d41bd972e2fa40ddd175132a176c87240558d7a45d47988543014e01545ab8359154d01565ec881300a906964188c25030e2feca5a8bcb00ce315a004c167034a059c7c0800903760dc441881bd009a3cc410f8c430dc6072a0dec37106b2463443c887f1fde1d1415e85b722ea18dca5a81bd063e149c2bd84830c9e0a8c9fe41cb8b52303a0dec1bd0a521b8c7d68a8c837b2a6c2498a8e837718dc2a5854d034a0d6454d8f31063e2e3c29385a9179d06960c3864d048245bc151808f14aa45ea004cf8102ce18dc0d2854b0a9a06ec5b0800917a506ee0dd91750d7a06f42c584f715be0ca469a8643011e08020ded01d030e2d220ddc36d06e6415c56f8065169106960b38f81034a162c5b091750d7a454c56f94b500ca2ce42498b4881871b3c061918c834b059c31b84b50a52069482b850323124f94004836d0dc6096407b8a6b130506960b381a503760db41b98ae700ca09041518b5308ae2fc425641bb8a521b8c20d8b43101605a47d68b52834b14a425a86f70d9e45d435e80f71306162417680190bde0c8c19587ed10b20e4415781f109aa1b8c07c83c705d623120d0c6e5043500260aa82450011061e12082a3070202e482e41698a8652ca0b3d48f02ce061c41b85430a4e05a425a81a1103e06ea0d0c1a102ce061c41b8543101606f45e381a5083506f6872917502b106860d081668377143c0dd8972834b0db41b89057168106860ac873524262b0c5818c5282cf05a460681691842069441b8543173e061c293863702ce06f40d08bd0837b1bdc22941a586da0dc482b8b5e834305a42a18b9f0ac21cd48c28697181a0f048434187830e152c0b4854d17a220dc2a18b9f02b21cd48c2869d181a0bf44ca9232830f056441b8543178e05a46108735242634c462989950bb505a62a0883682cf08e42f985f92026507c43e415f80520aec025910682a344844c84101841a0e0415c8ffe802b005408040c7802a031a022c0150089052e00a829881cb0054072412f802a2e0208ac01502d1044e00a90ba820b005463940f5802a0a9205bc0150551002600a8008813f00541cd409b802a1ce2047c015016d021600a823480f700541044073802a0df2034c015117d019600a808e80c700541614061802a0afa02fc0151131017600a889080b700544454057802a221a029c01510a9012e00a8852809300541aa4047802a1efa01ec0151f51009e00a807a80430054374401f9cce39542bc8e64803b39341a48e668037192c0894019903215ea00acb2b004e006c00a801d0a86150402f801900ca12ac00f802106ea0d3410f86e312f50086013801b002a00742a1854100be006403284ab003e0dcc807891512161b8c488401f809623c447588ef0dc60dc408a88e8803b006c00a805701360074460801f11d221241b2888c803f026c1ac88c0803b009c00a8713003a0d341ad801f1169007601e8015013600741bd88c6803b006c0318061002a026c19b801d020a00840328325077a28b201ec057002a006c01e806300c2026c19b801d020a012c0248875008e014c4638beb064a3bcc68584cb1de9014e0238027002a) (ReplayFast.packedGroup 6 0x2b7c570854b15d5056e15b8d1f1a29053e57e8613161e152458240df8d9e152c25a84ad22ea260c35e858905da00641c880de828f053c0a38b1f06ba0da457193e50591053e5388367163e00241b282c8828f0024164835b201e2b8a0a2c2d11cd5014e15d802905d21adc0ec815b00a504f61a09035286904ce72282db1d55005e00b8b991e92092412682c51139037e37180de825f14a434a411b82721ed207ec63107f6100c22640fb8c621142078cfd91bf63b3c5e6401b8dfe006a073c9970996391a070c119025d034e06e8072816f1c0405b40178702005a067c70501cd031e35580c68193032c00540c18ae20c3a003c625000d02d637c85ee8163393c16b8f06815f41ec0ea40a98a962d3a04fc7310dba1c92007c3df001d008e11680232766099c327811a80f701ec33f81d109e1025632e88fe80cf09f409e40638ec64bd202dc119147d015615184a904a600242c58b2b291e1ccc02d806300aa2e1c5a880f11709015600482a304a60d746358bf50a9a121c1b88f371e2209fc142819d03523b1c71180551d3639ec13480b11d661d941ac87972351018e00482711789016e2c58009053a018c033887110d220547a9805b166e2d1430e816080b70d7402d8bcd172a0dc4346406780c6162c00482a304a60a7403390ed00b62f345ca83710a9a33bc78890131e6e09fc142819d10fa3b1c02a8e9b102a09a40e081c3015217a2033d0ed1689018e2c5800900ce211442187430fbe018c04a90ff16a902563a187d7091e187c12980951c4603cc29a8f66812b162c00480ab01c215345258b8c80c700242c58067108a02542478dbf1b86187c0318f11013e101c1a2833a813f0dc41ae8bfc812b18fc32089b900b5019e247858b053a2ae499189070c7e29242db8b572416018c582836f1e21018e2478dc50012094c14e8285050e388c02a80f304421014031884526460d7402d4063891e36fc30f86fb0fae10d4293853900b60cec1a58e7b02da06a4593405b8c7e19045fe405595da380a027c52f061a3eb2012c4070c82187c3ed87e1102a17ec21a90c504aa058200bc655041a3d245cc829b07aa02d40314013800a005c38d801700b6001431884b50026150c01280550c4e019c1b28aa71516013c16a823d101211f4566820d1e920e041ea809e80cf40741b282d480ab00244fc8a650f760d64504901d1439004e00b800500aa004c7e4405586120132027cabf02662a9a026c0d3019d00d63a98859121d00c62b09296802f005c13c8004802f005c069801706ce092c00b8c6b069e12d42c286f918da1d0459a4017929650c41ae800906860302009c155116d00160ae86c7006214bc25a83b70026013c002803509a2135c31286f9009a1b9c00b404d809e0024636836702b900d612280090a5e0edc3128409096a16dc36385850df21fcc3f687f1104e1f6ca0f901510de46448c785fd0c6639040ed8093028609b48778f5b055e1a9c160875304fe16bc01a85b90db22cba01aca4b18c900160ae804f0012001428b4031809e05740048094800b013c0ae806700621fb4002836b02b900c6026815d0026013c0028067202a39040a3814505661b1c2c286f9096a1d4c40f852f0812165c0ee85950062094c02a803509a20fb43f987db231e0d8406492fd13c61d643de873d0ea211742d083cc80ab057400982b30d8e161437c84b50ea60134373836118d90136004804e800b05740278067015e00142fc85ed02ba0acc027825300261b1c2c286f9096a0edc29780070d2246441d38753009a20a437387dd0fea10cc0b380c900aa141a002c4b5000a02be027815d10424644033400582ba013c002806780120d845e640058026161437c84090c4a20e41db852f000e46441d38a15000a20a41f787dd0866032432f8461015d013e0ae900f01fa403c009815d0b6e013c5288067146e45fc52e404f8c4a0784003835f16e1004e02780130c36057436380fb104221a45eb8a290012127c5e640fb809e004c0ae84b50cba1b1c2c286f91796166457c80fb168e0acc3a986d117824fd41068c3e81f7053c07d8bcc829f002443b40fb8a6213ec2c58a28809f05740098693078614bc3638409009e0324247886d10424054720848901f609ac97e40fb86ca057204ac3671799004e009809501f503f6514835f168d03ee0098169176214a44a4894d096a057436380fb179a188c9428851289a053c82586f510de077c1da881b0fe215ec26a80cd01fa41a207dc5291292253425a86c7001228a431381e117ae0134410882910560ed41d990150e8a1fd43d394930a1e13542fc840d01fa03ec2be857b019a125483487e70fca1cf483b82b5039e4cbc10a826082d32ec425a815d012a05a40048a2917ae2084413886117961b1c2c286f90b321b6c2ed8af882d32ec404a8bcd0a5212d43638851289a21bc3f8880f09aa0b643478bca812b45d45e54013896a057436385850df210241db852f0c4a1a4c1e1886d0526013c410882907d615b480a87f51c8214440b3808101f6267400987ff1645004e064802d0f9e1d6c24b809508c2117441c83a30476004a0b3c4b50a5e0edc288812909a105760ae8a99157e019c55384b50a5e0a4c2db917f170505768ba8070816f12e40ae801481431af436b86f70bde0bd44c1404d8d8a435c26840098142))) (q (q (ReplayFast.packedGroup 6 0x2b6c057820f11e9096ea478b47167209b412c8adb0a9e096a136cb39096a02bc298948f168e3d745a1425b80ca2cda12ccb43167a02bc28a8b3a84a3283c93c8a0c83e7057c0f9835d16c907cea36836702bd013e02781fe816f09645d8853b0411021e0f086b9012e2d940438b47149614ec438886f0e46205440782010dc2335c32a8b5704b60c2c2a385b7220a482c1ea8aeb016e0c9c0144097812e2d5c7b88b70812f078429886b921c621bc40787230402025c1eb86eb0da64de2043c1e10a7e297c4908b710a8e021c5ab41f19cd2001659581191e7607c40cb818b032a064c3938f7d1cfe3c54713808303e6393c094850104da09ac165800506720944783426d86860dc420041f18232044462581af03e23c52135c0eb16ee519a0fbc1f714220da40ff41f786ba013a002c00503ed073600281cc813f001404f404d800a013203ac00500e909a600288d084cf00141444263800a31ea130c0050f5d097e0028bde83ab00140ea4259800a28f212bc005156909560028d8281e300140784099800a0262126c0051f89092e00293fa849300148cf4247800a4fe2122c0050ead090e002923084830014860423f800a42fa11ec0050e6108ee0028732847300144be4237800a2ba211ac00516a908be0028aa4845b0014531422b800a2f22113c00517f108960028b888443001461e421f800a301a10cc0051845085e0028b62842b001460c4213800a2b42106c005157908260028c44840b001459a41ff800a2dba0f7c00518d907960028bae83c300145c641db800a31920ecc005165906ee0028bf4837300145fe41a5800a2f320d0c00518d5061e0028a6682d300145c24163800a2f520afc005184d051e0028c1e8257001455840ff800a27da07bc0050a8903b60028b9481a700145e240cd800a2e8a05dc00515ed02d60028a96815f00145a240a1800a289a047c005148501c60028a3480df0014527406b800a286a02bc0051821014e17289ad01a6337a027c0052989011629b8529000a48c41ad8b62806b00148df402980e200d4a478028806b2cac0028035151201c436787130bd629d425c8f8310d607fa01ac00506ba2bc2014ca8b060229e200cca01291e0014504802913fe335c4fe8a070d860062014c0051412152c503911f0d9e281200cc005140e03647c189fa802700140574009800a291a003c0050eae50dc9184005a91e2cac009800700520dc400280090dc60d6401a807113d218d42a18018806b3cc40de82048053004c00380050012403c50c8035037a279a009c007000a00247c08013201e283a009c0091f0228e4520803513da3cc450f849314560d0c0328168800f00140048f81148a2944532803522ea27e47988a29100628dc0328005001229948078ace800b001479881b9000a3cc42a18007165618d401a80191e6200d4a47801280331af48ba8529096a260c07b86cf0a9602d416f8589003204ac3f68859090603340f0946509aa3d3c1d883e501da03fc11190310ee223243a74007800a18d47c08f31291e001c01a91750d7a2acc1ad8a7f0052076410640298c8e01ac54d40079f020794038400596560014003948f1f020d6c5b08b3916b62d94249899520ce02ec5a44007800a2caca088f81000e2a3c014948f156500a60388f8109262a6c022806514e9001e7c081e4800b001480e8006800b001c10484b5165600143719059101621fc2a58371207a077a002c029291e001401a801280530d6c014404b8da2243a014c209000e2caca478029171606ec5bc4029896a1b8c2a5905906e2202c08081ee800f523c05094110096082459580a1009e00a40ed8007044900a601483130d4e495c177806f243a05f497c811318fa45d484c404b84122cac050804f011e14bc25a8147000e076c02581a12131012e01482bb02c6012c0298056828f315c0af8b5c811f082459580a1009e023ca47909922ea200c0c388d8811f45a4a4c8663028605cc72085e5100e076c407800718ae4f4c0a3404f896a1b8c82c880b10fe28cc0de925b18ce023c1b883731602013a050cb2b0412084c05081a50756051a050cb2b04260824038854b0dc645d405090e514e1084e1b2948f05a90826807836504262cac10a8713037a082210ac35b291e2d1a109c35b14f5004e0098ac6841b407453641cf9e2e3a841c9800a8397073c0e5420b841e2b72104cb43040b087c5e541ff951629f42498a7a83f33c4c78b856f1d2907de19c80e71a5a284c4da93f883e70db4a1e81190316064c0bb81791ba60b1c9339195165602bc248852d1c4e38241b480f283e30db474f8b150722505478341ef90fe275201ad48f06b200d419580091f020d948078a0f130628420f5c0650152295a0f0d1750a5235d201acf810596079437c832b0d7e004c3dd84b5028e40745bc82b3006a167c0f040358b0e3134368803483cb0d6480781e481cf3c24739850d1e0d013e5a18b75009e2d4a001c0e7132e000c79041e78c9e0a020b4c169141d079653f83650012283a0f0cc4d002e051a0efc017040107767258f1d099a3cca0ecc373065234d20e7c323072e31820e6c32b1561072e630838d1d19070607782f8837b45d429486bd0d9e152c05a84b513060abc2c4832305d61fb4a2d4005800a315a0d2c1e1000d05a61a689fe82cf2d942a48b5682bb) (ReplayFast.packedGroup 6 0x47f2069c1e30061033e4d68030818f50e401840c5a16a00c2061d0270061030633c8030816719cc01840a98c9e00c2052c6310061027e2538030813712740184089894a00c2036c6830061017e345803080bb15d478340298052026a027c3ff01f900c6013804f02d20d6410982210062051ca4781a1037a0562027d01d03b208840188147009e158c2b081a103761b5c256404f8f6640740ec804f297e06841b9837b1e2d013e018948f04960682018c15700621ecc7b940318ab2013c25c886b037608847c180d3090e12a4018404fa91e12e40d082210a9a21ac0dd404b8122022474a83971dee08cc02f802702ae013c0b8817302720b846fc93f1014a3c5474a81a7033e3c5c0258e5f0bc2087c3c5852f1759013e04880891d2a0e5c77b805f05963914092804f02ea37e4062805d00da397c26c876b0eda1d843c581c509da38740d381f901ca3052036ce950346067c78b8e1d01823c441ff83f91e261334786405d809e05d46fc8e450122022474a83971dee08cc02e8e5f0346067c0368f171c3a038c0608f1080bb022474a804f02ea37e40628e45024a0e5c77b805f0596024426c876b0eda1d843c581c5015213b470e404f9c8a02440448e95072e3bdc78a818901b6013c02e84cb1e25013e78a815700be465404880891d2a0e5c77b82330596009c03b83491cbe068c025804f014e0912044c05f012205bc0b6816b1e2a37e472282e7032206340c580691e2e387472f83db0ff21fac06f8f0e80bf02240b5805f013d022674a83971dee046c04440a9834e035402e81f8813f0024129816d031a02946fc408980be027c013807506b2085c0a1808903fd027e02f814300ea009c095820d01131744a1e804c80bf3914013824f232a017c77b839705ae3a540b6808927b6091a044c091004e4ec49f880fe80bf02448ca824f004e08cc04f81ed026603fc9f880db01123604318805f03a5027e19193db02a10246005809f1bf209740488c891d2a00ac78980a50326063472f8e750246096c14a40a581e6387204fc09119123a540158f1302f605dc78a84cb1c8902460488ef6813702d4095852b04190266247848d01d9025e34183f90989021e32684a1052e3262025cc4b01362c9a015cb4b291607240258099287a00ac191813f232a021c345805d282a176410782b91ffe2cac0fa802719be093401a81bd042a126c02b40878132465419184ff037e025c10782b91ffe07d404f80271656029410c81ef044a14a404340a5814a057c35e8f710b4e06e48bf81da814b18fc4c182170d7a0dc469a409f9656056401381a1037a051a043c371010d012e02580998702025e8a69146810f152c5f2404786b202ba01dc13504524d5a00dc38d00760e6400587b30076006c0e5800b008e3b5c33883391e8e08f2025c23d0ac6027a023c00b0906011c3d98c9b0c0a4ffc004404780164cf43d98ed90cea19b42bc824904aa293408b401b8076072c023800b00361ecc33d8ed7083e3b642bc8b2a8037011c01d800b00963b5c3d98c9b0c0a32847d3800b0f6608f400d863103ee15dc65c80cf01ed012e023800b0f6619c45a6823c808f0e6401dd48f047a3a52018c23b1e6d00a604c85330a722aa2013d00f010e031ca47802906ba2cac11e80b30062151c01d81f3171645d404b8b87004e057428a8b78804f42cc32685df014a009c1e784a1052e49da01dcb2b06ba021c018854701661b0c02380c70052152c5b0853722ea1b3c0a983ad0dde4f4c1918adf0b5a07a437280e08063011c05480b316560d74a47808703e62e2c01d86f522ea4a34057885b012e0e5c0258b8700620802059cb2b06ba523c043808d016607cc5ab81fd16f102cea478b2b06ba021c0468047015317c4595835d008e021c5b080c3072e25aa046c0a902cd01565508e9e808f0e2ca47823d0016031c1518b2b071a0db4043802906ce0d74023849100aa45d45c5837315cd0156825854b1716025c5834047857251647f686e5023201947ff8055050652ac023832f16fe086a043c0c7291e021c1c5823d0016055c15180b3227245f402a4087a91e0d740468b8b0d860234063808706ba52d4057836906ba0adc06c8cd716a502761d48f44811b523c04e802906ba2de40468515041e2baa04ec087013a1b3c35c802906ba2cac29b83ad121e083c118409d8d9e1ae4063802906ba188c5958537246a145463c83ad10de1534487820b24f602740574087a91e0d741038087170e0e148c688790e862dcc4dd8b6a810f187410386b906ba523c128870710d23d4c18a9175010d094629b8b2a840f0d74a478029171605643618b2b0a6e3eac1078ae681bf0fcc78840c786d20d74508802906d20d740638a170c3a523c50e90ed10d23d4c94c8019041e019412840c786ba0da4508948f06ba0da450e80df14161b0c06380d919ae283206fc35d06d228447c180c786ba0da4063865d1126523c50e888f04f6037c8dd40c78a6e2842023c4bd008e031a067c1570aad00a6014948f201900a6014826506ba0d9c067820706e629a4540861d2126019453e42078052099431f835d06ce033c1038254805300241ae8367005252d453d402984de01341ae8367019e3fc453e8065005109be1b3864b1e8e00a2136c17f088a060a12dc75904b31de46b640cf819e29fa057c25b04b2)) (q (ReplayFast.packedGroup 6 0x6bc74a8119201e01e2010c02d03090016a47823d005a06b40d78063004238cc0be8004804300b40d681af00c601fc002d48f035e08f45958559023213bc002802518d20084026407fa91e08f40d7817d071a3912011c02300fe523c11e81ad005a384c0d7806b023204441c983910016505470d407fa91e08f40118e0f0362397c016838d1ca901ee04080eb20ee1db43c192ff0662052412982cb06860022011d48f005a08f401181a9034639541c68e5e80c7138c0d9405b8ab203da011d48f01f200b411e817f0306016c0d78e551ca62bfc1cc800b00460dfca33402399f20b2c16d80231cad016ea47802d015608f40d9805b1cde0e3473a405ba91e00b411e80631d2a0e5c77b805b0121018ea4780eb010602ac016823d068e05243c2876f0cc2018c1c68e9080c700ec02d8290805b523c11e819d033606440cb802d02f205ec0318e5f1c1e38bc7298de7068e03ac03d4063a91e00b40bd81790322066c0ce823d00c638347228e311bca0d1c077807b91f22c443c34063a91e00b40bd81970322066c0ce823d00fe01ac708806300f501fe2ac948f005a05ec0e3823d069220b416582d705b61ddc83b80f708464d9c028cdef144637da016d48f032e06440cd819d038e08f40038b2b200e00b4047807f00a2397c78a80971c8901fe7138e0d099601fc7124051a91e001c11e81c70322065c047808300a239a471784cb1cce00ac72e8ac905ae0d1c1354051a91e001c11e81c7032201440474097823a04ba021c0430489023e73f8e31099639f403fc509009e0912016d48f047a066c0cb8191033a071c0bb808f005a01ec03f8e7d00560e24739407fa91e05dc11e8b2b01060d1c0288e691bce026405e87630159014604183530f0a1e1c3bc87671ada014497a407b9c22383c7128ca706a600ac3c28e1b0ef20702016d48f047a075c0168e111c1e018e6538094805b523c11e80071656018c73f8de91ca634442b9802d00fe02f44d381231cf6002c05980c100f63a0c1f7809b20ee4d9c9908423012e39da04dc7770e920434108822305e60cfc739406389fe020c1a3809503e2379c05e8063013341dc3c18945029902561a9812304b21e12047d48f02ee08f4595806b1cea397c78a8df9010603bc0478f13078a1b2a047d48f165614a40854079804e004a038d48f276e493c099406f9fea03fa035d48f047a387202ec5390a56085a02bc6010c1201b2029c0a900a60e048eb8aca809b14a42484025810e0ce4748805d1e09006604d80f6800f001c5954017804e0752003c027291e005c1a18007003200240c381d503de45d435e92730202076a00cc027002e0d0c003804d291e02740f98019017606e200ccf7103dd001e00b802706e201ac00c823f16d221e47f780712926001c30d8056800f005c1b8806b004e006411f8b69291e147c43e806f00e2094c40a86fb02c20a74a1b8007004901c60b18359045e06f4113406f86e208fc5b488791fde0d6c0389493011d0066035801706e2523c28f802700f2006405c8e1d06b6046c121806f01e63c5478884451bf101e605d806b291e147c02380f7048a123c79a8095098e02d2035c1571ec6005c1b8948f0a3e009c0358079015e006478a853f013102be013801700d60dc41a1948f0a3e027404c838104d101e629a835b008e0274038406b802e0dc437d948f0a3e15347bf887d201215347c18025891a011c9a78dbf0049005ea47851f004e403c0f0801700d602744cd8047015e1064071848f046a3cd42a685191e6d01aea478027201e078410b84b50a5201ac11a84ad086e1b540ef823680d7403c0138217002e094ca4781e10a3e02ec05c8047081201e200bd48f004e403c0f0806b001203544218f53253208dc10780170199035631082a10c7e244c99181610906011c2ea823480f3187c10b81ff0a9614ac24780790fb615849c080f31c5102ee12980b9291e147c05d40cd83d6275205dc0a70d42074205bcca51cf9027689c816507f20272050c1bf04da1722026c04d291e028453781d48143523c28f804d014102d6023848f03e23cd4083934f051e158407a8c4a814303c407b8f3b22ea07ba026d48f03aa0284a478047091e013428f820f016e4c7c07b80d51e690286a478208808f011c013948f0349011e0138713008e02841314099a69e02647884047a03a02ec02380b48177083c066822b037a0792050c0a1203a02ea050c71305e6098c2c580a106ca504405a413fa01e002206fc2610c2615240dc40998132037a09ac17d229a0454a278075264e052a099c23d00d9048611e8f16821703bc11e802b1dee04848f8810b01021ddc6fc876d02ee1984722412b8aea3892057c535015d04962958f40806f3954735856f1ccd00660138019070e2c641bd812500d60db41c082370c420a8436b80370b6e002c143827f22ae08042df8224824b0dec0f0406f890601bc246848f00e202842b0846a8237061c037808f0dc6028200cc35b0032009c180822c80330e0400c4087804e091a018c0870061025e04b803080a7014c018406780ce00c207dc0fb0061013e0278030822f079c018410585ca00c207fccdf006103f65b3803081eb197467e40ed99ba00c2072c7e900610006000803081c7197464140e1820a00c206fc65d04ad036e07a803081b330d401840d58cba) (q (ReplayFast.packedGroup 6 0x2cac007ce090ace15a400d8e06801b002c001800d032a064c0c5800f059600940ca91950316374c00a4025a91e08f47058e811e2e38a40bb80831ca20d1c135812702523c240158f3c801f523c006818b0016000c11e800f1c1600a47a0400f801a062c0058dd3291e062c0ca8003047a0464696833901ce3bdc0f9900f04e50036a47800b000608f45958b271722312a005d48f000a000c11e8b2b001605ec0ba817d1d4238cc0068e55001e504400a813519323a7449e84cd1d2d0056a478b2b0232005200fd48f00062cac0a58b1b002b009c06f400fa91e000c11e817b02ea28c4748944f010d0036a478003047a001c0838349036e06d4165800f014e04fa005d48f047a37ac0e3816f02f237a46f2800b1bce0d2416582d705b60142005c0eb038e06540c98df9194e0d1c0a487850ede1d746fb802b1c0e325c165813c800b523c001823d165606fc0058015000a00347058de7070615c409b801b898e380a006d48f000608f4595801f0ae20034222801b1cc90036a478b2b0ae205d40df8003047a003464c8e65026a0464013900f01bd0036a478b2b0ade05d40df8003047a34dc6a580dd1fea0ffc01b80b71c9a03dc285811500ea0b2c030814b06623214177803b243a1dac03e800d13463424765886705e647d200fd48f000608f47358e510036007c69b893d07fe3c942668f3c803f523c11e8175037e2cac64c813501ed006ea478175047a001c59580a50142029c22281370a124edc06c93ab00d90056a4781bf000608f45958b2718960ffc00d893d2056028c00f8ddd1cd6139426e83af0232139c00a8a310043021c784401fa91e000c59581bf047a312c59383ff0ad64a4c734400ba91e000c11e8b2b0016007c0b981710035007ea478b2b047a000c005815702aa007c0ba8e0b1bca0424046401fa91e06fc001823d16562c9c625818907fe40ac053800905960d24728856b1c9d002e08381bf000606dc00581b48037382c2b58e088017523c0df8003047a001c595800b001e001459380d71895003e0bf812d01a201bc067400ba91e06fc001823d000e2cac052800b02fe060c136843f021e045a005d48f037e08f40038b2b000a312c02792f8800b06fc0be8e0b070615c43d88e028007523c11e8007165600b40028003001e05cc0be8079001637ac64a8e07197a37a402d80890876110404f80ef1bfe00cc1f3801b15e6019c064401b823e01049a28211072e00f46fb400ba91e000c0078007047a05f403c8005005a2cac0be8173000e006c008892700b6022404f8397073239cc089800a80373a74737812300b602046b68423012a1ddc74a907703623334996401181de00fc5d5400fa91e003c0018005005a08f459580110ab203dc00d8579003e111422481dc803f05fc0d4838d0095006e2118e4d069220b416582d70eee3c1483b8339203a002412980a722da381a008d48f001e000c002802d047a38cc5958559105a03dc89b8777084611042249077197a3a6c9b388731c26069c737400fa91e0014016823d001e38cc0748349105a0b2c3bb948b0eda1d74748400fa91e136c270823d00220e5c0074011883e0504010400fa91e000c2ac80f708460014083823d15fe137c7218eff105a1ddc83b801100ee003c7808d371bee01ec9b38e73034e386a007c82d0ef6003c70d81b1071a3bda008c82d0ef61f343bb87a5005e532c28493b7098e3bf41ed8f0b1e020e845ee808b0b7a0ee2001d48f0006006c002823d0022393c1a482cb291602c2008d48f0ab2000c26f84ff000a041c00d823d008a2bfc2a38b2b0a6e070ca47852903e608e40b182190d9e080c35e887b22a6203c0868f570dde1bac3bd9349065a00447244003a91e011400d8005005a08f45958b13106a0d24416800305961ddc49e802520ee060480e81a70012333400f8253053e38242ba8e06808b523c00d802d047a38cc74f8559291e0014016823d16560d2426582cb0a6e14a474e948b04320734748401ba91e00b411e8b2b00363a7c029941100aa156412280a700890156a47802d003608f474f8b2b0a52523c016801b00a6040c11e8e9f1656156429b80431a5e0862029d48f047a3a7c0268007030a317c0d481a701860022026c17100530124807802396560024053804700520d6402e401ba91e008c00d813b005a08f4595850907fe0e5c9ee4049809201d2011c01b16f6136c270948f027608f4010c4c7000e015c02f8c3b0436505200dd48f0042006c002802d047a001c5958b13127a03740118139065e01cc02680cb017e002c00f8233282a09f40708052809b047c020804d1cfa3c8475a8f3f01de00cc10e83e92689013608f80410aea39fc7918eb71e862eac1f381fb0ef5008e631857500a9008600d8020803f04ac713401ba91e08f40aa81570352069c0b8838d00d637e478a801b291e2cac2ba823d0206010c62e401b9a7e0022002d48f005a08f40118005034639547178173009a39a2002d48f004600b411e8b2b000a3954717801f02fa006c734401fa91e008c11e80051c5e00b472a8007165601347348079003e016c044809f07320e5c00581131cb901e63d8831916f6156407b806381da03ea026cb2b003715dc2ba8e650f62399a002c04d000a523c11e802d02fe04c40d78119071a006c1cb94151ded0136a47823d005a) (ReplayFast.packedGroup 5 0x24013800100ca005400380051656000c006854b201e099a003c001001650440028b2b0ac2001c008800e800f001c59585610062001400981030a12326400c8c4a802704641798561059600140018b2b028a152c10c9175003a43d458d400f800e504400182670a96106c40580e5103e011a005cb2b000a00042b08065000e005c00194110026099c062854b024a011a002ccd70001000e00d800f00060014a08800a80370194000401781ee00540bd80070002034c8f780c6802b1584000401381720002008d48f0025003ea4781d48017523c3dd4009a91e08f2002d48f0409000ea4781ee8003523c11e8003000a0024000804700163d04122842f085a48547928caf1e6d002ea478001000608f400380f70016001400480030126523c11e8f3d000e403c082917500690006004800500060054000948f047a108c0498007001e00440e381411d420e5c7844011a76e532c031400fa91e08f479b8b2b1e7a32640bc816f1ca23a04094887301d61d643aa876f0f020164a334001a91e00540048005000608f4003808908761104000800f02f24402007d48f047a3a8422080070112108c0088e6b0222003c06d81ce801f06ac0074011a91e08f4880817300223a02000d48f047a3774003827721ea3a847848391024200048614015a91e000c9df8423047a00246ee80050126001c7a080150112005c8a6804321ea01a409d8f0921863a841c8812118a200e40004017a91e000c004823d000a2cac79e8c4b002e06540c781991cd63a0471481231ada41bc9b34017a91e00240028003047a3c5c0078193031a39ac7408081012900567a08b2b164e3cdc0e3857300863cf2007cbe11c51003619c80208013523c0048b2b001a07cc2a4802703710036a478009000608f4003800b14de403c00b400b82ae3ebc3058603277e4c7c07e8071038e0032004d48f000608f40038009263e002c9df8157200e3ebc07e825f0c06182c0768071010a00360888a5a80172cac013824080132cac013854d048229bc8078268800b523c001823d16560014005800d001e3a846f58b271896395406e924f277e056c00482cb28220d240468e33060205c4a27814e8013523c5958003047a312c59380dd249e029c74f804d001205540c1400fa91e00340058003047a2cac0e380150036003c705401ba91e000c11e8b2b02da05dc024900f00463d0400f835901190056a47800d000608f416580151c1639ac0bb83491ca10056a4782cb038e0034005823d165600540bb801f02da159c00d802b0039007e73483491c9d006e2e9801e802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32892 : (runProg 6 (evenMask 217) (s32892,get4 s32892 0) p32892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h64 h78 h79 h87 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32892 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z944 87),(R Z5095 u112 112),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1863 68),(R Z5818 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),(R Z6868 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3950 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1161 87),(R Z5333 u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2029,Z5994,Z2029,Z2029⟩,⟨Z2905,(R Z7396 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z472 78),(R Z4359 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,(R Z5461 u124 124),Z1363,Z1363⟩,⟨(R u42 Z2254 42),Z6250,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4648,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5580,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R Z2479 u64 64),(R Z6531 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z5131 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,Z5834,Z1919,Z1919⟩,⟨(R u53 Z2757 53),(R Z7021 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4162 u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1197 32),Z5368,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2062,Z6050,Z2062,Z2062⟩,⟨(R u121 Z2935 121),(R Z7487 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4404,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1393,(R Z5498 u114 114),Z1393,Z1393⟩,⟨Z2345,Z6326,Z2345,Z2345⟩,⟨Z3258,(R Z7811 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z743 79),(R Z4673 u114 114),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u1 Z1663 1),(R Z5684 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,Z6618,Z2621,Z2621⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5169 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1961,(R (R Z5850 u112 112) u124 124),Z1961,Z1961⟩,⟨(R u53 Z2809 53),Z7124,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4256,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),(R Z5403 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z7604 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4502 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5528,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u78 Z2384 78),Z6394,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3325,(R Z7850 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u32 Z777 32),(R Z4700 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5701,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2672,(R Z6670 u64 64),Z2672,Z2672⟩,Z3629⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,Z5189,Z1099,Z1099⟩,⟨Z1985,(R Z5866 u124 124),Z1985,Z1985⟩,⟨Z2878,(R Z7271 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),Z4306,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z5424 u112 112),Z1328,Z1328⟩,⟨(R u107 Z2221 107),Z6174,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R Z7666 u64 64),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4544 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u30 Z1507 30),(R Z5563 u124 124),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u107 (R u79 Z2445 79) 107),Z6474,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,Z3382⟩,⟨⟨Z882,Z4730,Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z5738 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u114 114),(R Z6730 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u87 Z956 87),Z5101,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1879 53),(R Z5822 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),(R Z6880 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4128,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1166 87),Z5338,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2033,Z6008,Z2033,Z2033⟩,⟨Z2909,Z7430,Z2909,Z2909⟩⟩,⟨⟨(R Z514 u15 15),Z4368,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1369,(R Z5482 u114 114),Z1369,Z1369⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6272,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3205,(R Z7731 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4653 u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5584 u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6578,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z5137,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1936,(R (R Z5838 u112 112) u114 114),Z1936,Z1936⟩,⟨(R u53 Z2761 53),(R Z7035 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z277,Z4169,Z277,Z277⟩,⟨Z1221,(R Z5390 u112 112),Z1221,Z1221⟩,⟨(R Z2077 u112 112),Z6070,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2939 121),Z7514,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1401 32),Z5502,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u42 Z2349 42),Z6342,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3263,(R Z7826 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z747 79),(R Z4680 u114 114),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1694 65),(R Z5688 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5173 u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1968,(R (R Z5854 u114 114) u124 124),Z1968,Z1968⟩,⟨(R u117 Z2833 117),(R Z7157 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4271,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5408,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2147 42),Z6126,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7625,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4509,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u30 Z1453 30),Z5534,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2403,Z6414,Z2403,Z2403⟩,Z3351⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4710 u124 124),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1788,(R Z5705 u124 124),Z1788,Z1788⟩,⟨Z2678,Z6678,Z2678,Z2678⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,Z5313,Z1114,Z1114⟩,⟨Z2001,(R Z5870 u124 124),Z2001,Z2001⟩,⟨(R Z2884 u64 64),(R Z7289 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z5429,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2228 107),Z6190,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3072,Z7680,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z641 79),Z4552,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5567 u112 112),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2456,(R Z6492 u64 64),Z2456,Z2456⟩,Z3390⟩,⟨⟨Z895,Z5076,Z895,Z895⟩,⟨(R u4 Z1834 4),(R Z5742 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6778 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z5108 u112 112),Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z5826 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R Z6931 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z4134,Z225,Z225⟩,⟨(R u87 Z1176 87),(R Z5356 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2045,Z6022,Z2045,Z2045⟩,⟨(R u57 Z2917 57),(R Z7443 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z4392,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1375,(R (R Z5488 u112 112) u114 114),Z1375,Z1375⟩,⟨Z2318,(R Z6292 u64 64),Z2318,Z2318⟩,⟨(R Z3209 u94 94),(R Z7786 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4662 u112 112) u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1612 32),Z5659,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3477⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z5143,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1943,(R (R Z5842 u112 112) u114 114),Z1943,Z1943⟩,⟨(R u117 Z2782 117),(R Z7067 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4176,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1239 57),Z5395,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u112 112),Z6082,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7551 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4484,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1418,(R Z5506 u124 124),Z1418,Z1418⟩,⟨(R u42 Z2354 42),Z6354,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7833,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4686 u114 114),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z5692 u112 112),Z1712,Z1712⟩,⟨Z2662,(R Z6650 u64 64),Z2662,Z2662⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3835,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5177 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R Z5858 u114 114),Z1973,Z1973⟩,⟨(R u117 Z2843 117),(R Z7171 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4286 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u30 Z1294 30),Z5413,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u42 Z2157 42),Z6146,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z3001 57),Z7635,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4524,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1496 u94 94),Z5538,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2423 u15 15) u43 43),Z6430,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3357⟩,⟨⟨(R u65 Z840 65),Z4718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),Z5728,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2689,Z6694,Z2689,Z2689⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R Z5321 u114 114),Z1125,Z1125⟩,⟨Z2010,Z5958,Z2010,Z2010⟩,⟨Z2893,(R Z7342 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z415 65),(R Z4344 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),(R Z5448 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2235 107),Z6212,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3077 u64 64),(R Z7687 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4628 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1557 32),(R Z5571 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2463,Z6510,Z2463,Z2463⟩,Z3417⟩,⟨⟨(R Z914 u114 114),(R Z5082 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1848 68),Z5746,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6824,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z5112 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),Z5830,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),(R Z6981 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,Z4146,Z251,Z251⟩,⟨(R u87 Z1180 87),Z5362,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2056,Z6034,Z2056,Z2056⟩,⟨(R u121 Z2931 121),(R Z7473 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R Z4400 u114 114),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1389,(R Z5494 u114 114),Z1389,Z1389⟩,⟨Z2323,Z6306,Z2323,Z2323⟩,⟨(R Z3234 u64 64),(R Z7796 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4668 u112 112),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5680 u112 112),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2581,Z6602,Z2581,Z2581⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z5165 u112 112),Z1023,Z1023⟩,⟨Z1951,(R Z5846 u112 112),Z1951,Z1951⟩,⟨(R u117 Z2789 117),(R Z7117 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4184,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1265 121),(R Z5399 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6098 u64 64),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2947 57),(R Z7566 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4493,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5524,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2362,Z6378,Z2362,Z2362⟩,⟨Z3318,(R Z7842 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),Z4694,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1735,(R Z5697 u114 114),Z1735,Z1735⟩,⟨Z2667,Z6662,Z2667,Z2667⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3858,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u30 Z1087 30),(R Z5182 u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1977,(R Z5862 u114 114),Z1977,Z1977⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7226 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4294,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z5417,Z1302,Z1302⟩,⟨(R u42 Z2162 42),Z6162,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z3014 57),Z7655,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4536,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5559 u112 112),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u107 (R u79 Z2440 79) 107),Z6450,(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,Z3375⟩,⟨⟨Z859,(R Z4723 u124 124),Z859,Z859⟩,⟨Z1814,(R (R Z5732 u112 112) u114 114),Z1814,Z1814⟩,⟨Z2698,Z6702,Z2698,Z2698⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1156 87),Z5326,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2025,Z5974,Z2025,Z2025⟩,⟨Z2901,(R Z7382 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z440,Z4354,Z440,Z440⟩,⟨Z1347,Z5453,Z1347,Z1347⟩,⟨(R u107 Z2239 107),(R Z6232 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7707,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4638 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u79 Z1591 79),(R Z5576 u114 114),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2472,Z6522,Z2472,Z2472⟩,Z3425⟩,⟨⟨(R Z940 u23 23),Z5087,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1857 68),(R Z5750 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z6855 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z948 87),(R Z5096 u114 114),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1864 68),(R Z5819 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z6873 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3954,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1162 87),(R Z5334 u114 114),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z2906,(R Z7397 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z478 78),Z4362,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1364,Z5462,Z1364,Z1364⟩,⟨(R u42 Z2256 42),Z6262,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7723,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4650 u112 112) u114 114),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u87 Z1597 87),(R Z5581 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2480 u64 64),(R Z6532 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z5132 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5835 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z7026 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4164 u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1212 87),(R Z5370 u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2066,Z6054,Z2066,Z2066⟩,⟨(R u121 Z2936 121),(R Z7500 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4408,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z5499,Z1394,Z1394⟩,⟨Z2346,Z6330,Z2346,Z2346⟩,⟨Z3259,(R Z7814 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z744 79),(R Z4674 u114 114),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1680,Z5685,Z1680,Z1680⟩,⟨Z2623,Z6622,Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3826,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z5170,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R (R Z5851 u112 112) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z7127 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),(R Z5404 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2137 42),Z6114,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7611 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z599,(R Z4504 u124 124),Z599,Z599⟩,⟨Z1447,(R Z5529 u124 124),Z1447,Z1447⟩,⟨(R u78 Z2394 78),(R Z6398 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3331,(R Z7851 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z778 32),Z4701,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1765,(R Z5702 u124 124),Z1765,Z1765⟩,⟨Z2674,(R Z6671 u64 64),Z2674,Z2674⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3863,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R Z5190 u124 124),Z1103,Z1103⟩,⟨Z1986,(R Z5867 u124 124),Z1986,Z1986⟩,⟨(R Z2880 u64 64),(R Z7277 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4308,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R Z5425 u114 114),Z1330,Z1330⟩,⟨(R u107 Z2222 107),Z6178,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3040 121),(R Z7672 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4546,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u30 Z1509 30),Z5564,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u107 (R u79 Z2446 79) 107),Z6478,(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,Z3384⟩,⟨⟨Z885,Z4731,Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z5739 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6744,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5103,Z958,Z958⟩,⟨(R u53 Z1885 53),(R Z5823 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),(R Z6882 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4130,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1167 87),Z5339,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2035,Z6010,Z2035,Z2035⟩,⟨Z2910,(R Z7433 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4376,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1372,(R Z5485 u124 124),Z1372,Z1372⟩,⟨Z2295,Z6274,Z2295,Z2295⟩,⟨(R Z3206 u94 94),(R Z7732 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4656 u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5585 u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6580,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5140,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R (R Z5839 u112 112) u114 114),Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z7036 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,Z4172,Z281,Z281⟩,⟨Z1224,(R Z5391 u114 114),Z1224,Z1224⟩,⟨(R Z2078 u112 112),Z6074,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2940 121),(R Z7538 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4418,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1407 32),(R Z5503 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2350,(R Z6346 u64 64),Z2350,Z2350⟩,⟨Z3292,(R Z7829 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4682 u114 114) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1698 65),(R Z5689 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6638,Z2649,Z2649⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5174 u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1970,(R Z5855 u114 114),Z1970,Z1970⟩,⟨(R u117 Z2834 117),(R Z7162 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4272,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R Z5409 u124 124),Z1288,Z1288⟩,⟨(R u42 Z2149 42),Z6134,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2979 121),(R Z7626 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4510,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u30 Z1455 30),(R Z5535 u112 112),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,Z3352⟩,⟨⟨(R u1 Z814 1),(R Z4712 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R Z5706 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2680,Z6682,Z2680,Z2680⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,Z5316,Z1118,Z1118⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨(R Z2885 u64 64),(R Z7291 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4324,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z5430,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2230 107),Z6202,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3073 u64 64),(R Z7681 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4622 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u30 (R Z1525 u14 14) 30),(R Z5568 u112 112),(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2458,Z6498,Z2458,Z2458⟩,Z3412⟩,⟨⟨Z901,Z5077,Z901,Z901⟩,⟨(R u4 Z1836 4),Z5743,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R Z6792 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z5109 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z5827 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),(R Z6945 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z4135,Z228,Z228⟩,⟨(R u87 Z1177 87),(R Z5357 u114 114),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2052,(R Z6026 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2921 57),Z7457,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4394 u112 112),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1376,(R (R Z5491 u112 112) u124 124),Z1376,Z1376⟩,⟨Z2319,Z6294,Z2319,Z2319⟩,⟨Z3211,(R Z7790 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4664 u112 112) u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1614 32),(R Z5660 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2572,(R Z6597 u64 64),Z2572,Z2572⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5145 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,(R Z5843 u112 112),Z1945,Z1945⟩,⟨(R u117 Z2783 117),(R Z7081 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4178 u124 124),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u57 Z1242 57),Z5396,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R Z7556 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4488 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1422,(R Z5507 u124 124),Z1422,Z1422⟩,⟨Z2356,Z6358,Z2356,Z2356⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7836 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4688 u114 114),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z1720 42),(R Z5693 u114 114),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2663,Z6654,Z2663,Z2663⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3837,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R Z5178 u114 114),Z1076,Z1076⟩,⟨Z1974,(R Z5859 u114 114),Z1974,Z1974⟩,⟨(R u117 Z2844 117),(R Z7187 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4288 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1296,Z5414,Z1296,Z1296⟩,⟨(R u42 Z2158 42),Z6150,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 Z3003 57),Z7639,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4526 u112 112),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1497 u94 94),(R Z5539 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6434,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,Z3359⟩,⟨⟨(R u65 Z843 65),Z4720,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1802 107),(R Z5729 u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2690,(R Z6697 u64 64),Z2690,Z2690⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),Z5322,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2011,Z5962,Z2011,Z2011⟩,⟨Z2895,(R Z7352 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z418 65),(R Z4346 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨(R u107 Z2236 107),Z6214,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3078 u64 64),Z7700,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4629,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1560 32),(R Z5573 u114 114),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2465,Z6514,Z2465,Z2465⟩,Z3418⟩,⟨⟨(R Z915 u114 114),Z5083,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1851 68),(R Z5747 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R Z6828 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z5113,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z5831,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),(R Z6991 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z253 u14 14),Z4148,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1181 87),Z5365,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2057,Z6038,Z2057,Z2057⟩,⟨(R u121 Z2932 121),(R Z7478 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,Z4401,Z546,Z546⟩,⟨Z1390,(R Z5495 u114 114),Z1390,Z1390⟩,⟨Z2325,Z6314,Z2325,Z2325⟩,⟨(R Z3235 u64 64),(R Z7802 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4670 u112 112),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 Z1623 32),(R Z5681 u114 114),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2582,Z6606,Z2582,Z2582⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),(R Z5166 u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1952,(R (R Z5847 u112 112) u124 124),Z1952,Z1952⟩,⟨Z2806,Z7119,Z2806,Z2806⟩⟩,⟨⟨Z334,Z4186,Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R Z5400 u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6100 u64 64),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2948 57),Z7573,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4496,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5525 u112 112),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u42 Z2365 42),Z6382,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3319,(R Z7845 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z756 79),Z4696,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1760 u106 106),Z5698,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,Z6664,Z2668,Z2668⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z5183,Z1088,Z1088⟩,⟨Z1981,(R Z5863 u124 124),Z1981,Z1981⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7237 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4296,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1305 30),Z5419,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2216 107),(R Z6166 u64 64),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3036 121),Z7656,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4538,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5560 u114 114),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u79 Z2442 79),Z6458,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3376⟩,⟨⟨Z864,(R Z4724 u124 124),Z864,Z864⟩,⟨Z1818,(R (R Z5735 u112 112) u124 124),Z1818,Z1818⟩,⟨Z2699,(R Z6706 u64 64),Z2699,Z2699⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1157 87),Z5328,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2026,Z5978,Z2026,Z2026⟩,⟨Z2902,(R Z7387 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u42 Z450 42),Z4356,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1349,Z5456,Z1349,Z1349⟩,⟨(R u107 Z2240 107),Z6234,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7708,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4640 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5577,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R Z2475 u64 64),Z6526,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3427⟩,⟨⟨Z941,Z5090,Z941,Z941⟩,⟨(R u68 Z1859 68),(R Z5751 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6858,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,(R Z5099 u124 124),Z952,Z952⟩,⟨Z1871,(R (R Z5820 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6874,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z3963 u124 124),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1163 87),Z5336,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2031,Z6002,Z2031,Z2031⟩,⟨Z2907,Z7423,Z2907,Z2907⟩⟩,⟨⟨(R Z490 u106 106),Z4364,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1366,Z5463,Z1366,Z1366⟩,⟨(R u42 Z2258 42),Z6266,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3158,(R Z7726 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4651 u112 112) u114 114),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u79 Z1598 79),Z5582,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6570,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5135 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1925,(R Z5836 u124 124),Z1925,Z1925⟩,⟨(R u53 Z2759 53),(R Z7030 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4166 u114 114),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1215 87),Z5371,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2068,Z6058,Z2068,Z2068⟩,⟨(R u121 Z2937 121),Z7507,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4412 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1395 32),(R Z5500 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2347,Z6334,Z2347,Z2347⟩,⟨Z3260,(R Z7816 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z745 79),(R Z4676 u114 114),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1689 65),Z5686,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6626 u64 64),Z2634,Z2634⟩,Z3521⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3827,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z5171,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R Z5852 u112 112),Z1965,Z1965⟩,⟨(R u53 Z2818 53),(R Z7144 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4259,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),(R (R Z5405 u114 114) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2138 42),Z6118,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7617 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨(R u30 Z1449 30),Z5530,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6402,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3337,(R Z7852 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4704,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1771,Z5703,Z1771,Z1771⟩,⟨Z2675,(R Z6672 u64 64),Z2675,Z2675⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,(R Z5191 u124 124),Z1105,Z1105⟩,⟨Z1995,Z5868,Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R Z7282 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨Z1334,Z5426,Z1334,Z1334⟩,⟨(R u107 Z2224 107),Z6182,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),(R Z7677 u64 64),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4547,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5565,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u79 Z2447 79),Z6482,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3385⟩,⟨⟨Z887,Z4732,Z887,Z887⟩,⟨(R u4 Z1831 4),(R (R Z5740 u114 114) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),(R Z6747 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z961 87),Z5104,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1891 53),(R Z5824 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),(R Z6900 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4132,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1172 87),Z5352,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2038,Z6014,Z2038,Z2038⟩,⟨Z2911,Z7435,Z2911,Z2911⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4380,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1373,Z5486,Z1373,Z1373⟩,⟨Z2299,Z6278,Z2299,Z2299⟩,⟨(R Z3207 u94 94),(R Z7775 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4658 u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5586,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6586,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5141 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,(R (R (R Z5840 u112 112) u114 114) u124 124),Z1939,Z1939⟩,⟨(R u53 Z2763 53),Z7042,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4174,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1234 u96 96),Z5393,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2080 u112 112),Z6078,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2941 121),Z7541,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4420,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1412 32),Z5504,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2351,(R Z6348 u64 64),Z2351,Z2351⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7831 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4683 u114 114) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1703 65),(R (R Z5690 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6642,Z2660,Z2660⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3831,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5175 u112 112) u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1971,(R Z5856 u114 114),Z1971,Z1971⟩,⟨(R u117 Z2835 117),(R Z7166 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4282,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1289 30),Z5411,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u42 Z2151 42),Z6138,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2999,(R Z7629 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4511,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1473,(R Z5536 u114 114),Z1473,Z1473⟩,⟨Z2409,Z6422,Z2409,Z2409⟩,Z3353⟩,⟨⟨(R u1 Z823 1),Z4714,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),Z5707,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2681,(R Z6686 u64 64),Z2681,Z2681⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),Z5319,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2005,(R Z5872 u124 124),Z2005,Z2005⟩,⟨Z2890,(R Z7292 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z395 1),Z4328,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1338,Z5446,Z1338,Z1338⟩,⟨(R u107 Z2233 107),Z6206,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3074 u64 64),(R Z7684 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4624 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R (R Z5569 u112 112) u124 124),Z1553,Z1553⟩,⟨Z2459,Z6502,Z2459,Z2459⟩,Z3413⟩,⟨⟨Z911,Z5080,Z911,Z911⟩,⟨(R u4 Z1837 4),(R Z5744 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z6801,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z5110,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5828,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R Z6958 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4136,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1178 87),(R Z5360 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,(R Z6028 u64 64),Z2053,Z2053⟩,⟨(R u57 Z2929 57),(R Z7460 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R Z4396 u112 112),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1381,(R Z5492 u112 112),Z1381,Z1381⟩,⟨Z2320,Z6298,Z2320,Z2320⟩,⟨(R Z3232 u64 64),(R Z7793 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4666 u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5661,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2573,(R Z6598 u64 64),Z2573,Z2573⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z5146,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,(R (R Z5844 u112 112) u124 124),Z1948,Z1948⟩,⟨(R u117 Z2787 117),Z7087,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4180 u124 124),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u57 Z1244 57),(R (R Z5397 u112 112) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6090,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2945 121),(R Z7560 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4490 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1423,Z5508,Z1423,Z1423⟩,⟨(R u42 Z2359 42),Z6366,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7839 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4690 u114 114),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z1726 42),(R Z5694 u114 114),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2665,Z6658,Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1079,(R (R Z5180 u114 114) u124 124),Z1079,Z1079⟩,⟨Z1975,(R (R Z5860 u114 114) u124 124),Z1975,Z1975⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7201 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4290 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1299 30),(R Z5415 u124 124),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u42 Z2159 42),Z6154,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z3010 57),(R Z7642 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4528 u112 112),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1498 u94 94),Z5540,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u107 Z2438 107),Z6442,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3372⟩,⟨⟨(R u65 Z849 65),(R Z4721 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),Z5730,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2691,(R Z6698 u64 64),Z2691,Z2691⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),(R Z5324 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2012,Z5966,Z2012,Z2012⟩,⟨Z2896,(R Z7369 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1342,(R Z5451 u124 124),Z1342,Z1342⟩,⟨(R u107 Z2237 107),Z6218,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7701,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4632,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1566,(R (R Z5574 u114 114) u124 124),Z1566,Z1566⟩,⟨Z2467,Z6517,Z2467,Z2467⟩,Z3422⟩,⟨⟨Z917,(R Z5085 u124 124),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5748,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6831,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z5114,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),(R Z5832 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),(R Z7008 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4158,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R Z5366 u112 112),Z1182,Z1182⟩,⟨Z2059,Z6042,Z2059,Z2059⟩,⟨(R u121 Z2933 121),(R Z7482 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4402,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1391,(R (R Z5496 u114 114) u124 124),Z1391,Z1391⟩,⟨Z2342,Z6318,Z2342,Z2342⟩,⟨Z3237,(R Z7807 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z741 79),(R Z4671 u112 112),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5682,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2585,Z6610,Z2585,Z2585⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨(R u53 Z1032 53),Z5167,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z5848 u112 112),Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z7120,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4188,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z5401 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6102,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7577 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4498,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1444 u124 124),(R Z5526 u114 114),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩,⟨Z3321,(R Z7847 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),(R Z4697 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5699 u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2670,Z6666,Z2670,Z2670⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1090 30),Z5186,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1982,Z5864,Z1982,Z1982⟩,⟨Z2859,(R Z7247 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),Z4300,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1312,Z5420,Z1312,Z1312⟩,⟨(R u107 Z2219 107),(R Z6168 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7659 u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4540,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5561,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u79 Z2443 79),Z6462,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3378⟩,⟨⟨Z873,(R Z4726 u124 124),Z873,Z873⟩,⟨(R u4 Z1822 4),(R Z5736 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6708 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3677⟩⟩,⟨⟨⟨Z175,Z3884,Z175,Z175⟩,⟨(R u87 Z1158 87),Z5329,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2027,Z5982,Z2027,Z2027⟩,⟨Z2903,(R Z7391 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u42 Z456 42),(R Z4357 u124 124),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1352,(R Z5457 u112 112),Z1352,Z1352⟩,⟨(R u107 Z2241 107),Z6238,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7711 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4641,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u87 Z1594 87),(R Z5578 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2477 u64 64),(R Z6529 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3428⟩,⟨⟨(R Z942 u23 23),Z5091,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1860 68),Z5752,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6859,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z954 87),Z5100,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1874 53),(R Z5821 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z6877 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4126,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1164 87),(R Z5337 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨Z2908,Z7425,Z2908,Z2908⟩⟩,⟨⟨Z493,Z4366,Z493,Z493⟩,⟨Z1368,(R Z5481 u112 112),Z1368,Z1368⟩,⟨(R Z2267 u43 43),Z6270,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3179 u64 64),(R Z7729 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4652 u112 112) u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5583,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6574,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z5136,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z5837,Z1935,Z1935⟩,⟨(R u53 Z2760 53),(R Z7033 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4168 u114 114),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1218 87),Z5372,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2072,Z6066,Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R Z7511 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,Z5501,Z1398,Z1398⟩,⟨Z2348,Z6338,Z2348,Z2348⟩,⟨Z3261,(R Z7822 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z746 79),(R Z4678 u114 114),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1692 65),(R (R Z5687 u112 112) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6630,Z2635,Z2635⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5172 u112 112) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,(R Z5853 u114 114),Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R Z7151 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4260,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z5407 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2145 42),Z6122,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2955 57),(R Z7622 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z619,Z4508,Z619,Z619⟩,⟨(R u30 Z1450 30),Z5531,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,Z3341⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4708,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1787 u43 43),Z5704,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2677,Z6674,Z2677,Z2677⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨Z1998,(R Z5869 u124 124),Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R Z7286 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,Z4312,Z387,Z387⟩,⟨(R Z1335 u94 94),(R Z5428 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u107 Z2225 107),Z6186,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3060,Z7678,Z3060,Z3060⟩⟩,⟨⟨(R u79 Z640 79),Z4548,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z5566 u112 112) u114 114),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2455,Z6486,Z2455,Z2455⟩,Z3386⟩,⟨⟨Z888,Z5074,Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z5741 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6763 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,Z5107,Z967,Z967⟩,⟨(R u117 Z1900 117),(R (R Z5825 u114 114) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),(R Z6916 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4133,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1174 87),Z5355,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u57 Z2914 57),Z7440,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z4390,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1374,Z5487,Z1374,Z1374⟩,⟨Z2316,Z6286,Z2316,Z2316⟩,⟨(R Z3208 u94 94),(R Z7781 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4660 u112 112),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1611 32),Z5655,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6590,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5142 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,(R (R Z5841 u112 112) u114 114),Z1942,Z1942⟩,⟨(R u117 Z2781 117),(R Z7052 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4175,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R Z5394 u124 124),Z1235,Z1235⟩,⟨(R Z2081 u112 112),Z6080,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2942 121),Z7542,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4472,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1413 32),Z5505,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u42 Z2353 42),Z6350,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7832 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4684 u114 114) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1706,(R Z5691 u112 112),Z1706,Z1706⟩,⟨Z2661,Z6646,Z2661,Z2661⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3833,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5176 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R (R Z5857 u114 114) u124 124),Z1972,Z1972⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7169 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4284,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1290,(R Z5412 u124 124),Z1290,Z1290⟩,⟨(R u42 Z2154 42),Z6142,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z3000 57),Z7634,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4512,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1495 u94 94),Z5537,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2415,Z6426,Z2415,Z2415⟩,Z3355⟩,⟨⟨Z833,Z4716,Z833,Z833⟩,⟨(R u107 Z1796 107),(R Z5726 u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2684,Z6690,Z2684,Z2684⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),(R Z5320 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2008,Z5954,Z2008,Z2008⟩,⟨Z2892,(R Z7306 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z398 1),Z4340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),(R Z5447 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2234 107),Z6210,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3075 u64 64),(R Z7686 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4626 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1554 32),(R Z5570 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2461,Z6506,Z2461,Z2461⟩,Z3415⟩,⟨⟨(R Z913 u114 114),(R Z5081 u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1838 4),Z5745,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z6805 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z5111,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R Z5829 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z6970 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4142,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1179 87),Z5361,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2055,Z6030,Z2055,Z2055⟩,⟨(R u121 Z2930 121),(R Z7467 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4398 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1388,(R Z5493 u112 112),Z1388,Z1388⟩,⟨Z2321,Z6302,Z2321,Z2321⟩,⟨(R Z3233 u64 64),(R Z7795 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4667 u112 112),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5662,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2576,(R Z6600 u64 64),Z2576,Z2576⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3800,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z5147,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,(R Z5845 u112 112),Z1949,Z1949⟩,⟨(R u117 Z2788 117),Z7096,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4182,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1248 57),(R Z5398 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6094,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2946,(R Z7563 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4492 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1441 u96 96),Z5521,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u42 Z2360 42),Z6370,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7841 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4692 u114 114),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z1729 42),(R (R Z5695 u114 114) u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2666,Z6660,Z2666,Z2666⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u30 Z1081 30),(R Z5181 u114 114),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1976,(R (R Z5861 u114 114) u124 124),Z1976,Z1976⟩,⟨(R u117 Z2846 117),(R Z7214 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4293,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1300 30),(R Z5416 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u42 Z2161 42),Z6158,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z3012 57),Z7654,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4531 u114 114),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1499,Z5541,Z1499,Z1499⟩,⟨(R u107 Z2439 107),(R Z6446 u64 64),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3373⟩,⟨⟨(R u65 Z851 65),(R Z4722 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),Z5731,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2692,(R Z6700 u64 64),Z2692,Z2692⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),Z5325,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,Z5970,Z2024,Z2024⟩,⟨Z2899,(R Z7376 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z436,Z4352,Z436,Z436⟩,⟨Z1346,Z5452,Z1346,Z1346⟩,⟨(R u107 Z2238 107),Z6226,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4636,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1590 87),(R Z5575 u114 114),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2469,Z6518,Z2469,Z2469⟩,Z3424⟩,⟨⟨(R Z938 u23 23),Z5086,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1854 68),Z5749,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),(R Z6838 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z5130,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z5833,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z7015 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4160,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u32 Z1196 32),(R Z5367 u114 114),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2060,Z6046,Z2060,Z2060⟩,⟨(R u121 Z2934 121),(R Z7485 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4403,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1392,(R Z5497 u114 114),Z1392,Z1392⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨Z3247,Z7808,Z3247,Z3247⟩⟩,⟨⟨(R u79 Z742 79),(R Z4672 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z5683,Z1659,Z1659⟩,⟨Z2613,Z6614,Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3808,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1044 u23 23),Z5168,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1959,(R Z5849 u112 112),Z1959,Z1959⟩,⟨(R u53 Z2808 53),Z7123,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4254,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R Z5402 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6106,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2950 57),(R Z7587 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4500,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5527,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u78 Z2383 78),Z6390,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3323,(R Z7848 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4698 u124 124),Z758,Z758⟩,⟨(R (R Z1763 u106 106) u114 114),Z5700,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2671,(R Z6669 u64 64),Z2671,Z2671⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u30 Z1093 30),(R Z5187 u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1984,Z5865,Z1984,Z1984⟩,⟨Z2865,(R Z7264 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z377 68),(R Z4302 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,Z5423,Z1317,Z1317⟩,⟨(R u107 Z2220 107),Z6170,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3038 121),Z7662,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4543 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u30 Z1505 30),Z5562,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u107 Z2444 107),Z6470,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3380⟩,⟨⟨Z879,(R Z4728 u124 124),Z879,Z879⟩,⟨(R u4 Z1825 4),(R Z5737 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6710 u64 64),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1160 87),Z5332,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2028,Z5986,Z2028,Z2028⟩,⟨Z2904,(R Z7394 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z461 u14 14),(R Z4358 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R Z5458 u114 114),Z1358,Z1358⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7717 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4644,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u79 Z1595 79),Z5579,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2478 u64 64),(R Z6530 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3430⟩,⟨⟨(R Z943 u23 23),Z5094,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1862 68),(R (R Z5817 u112 112) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R Z6862 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32892 ok32892)
