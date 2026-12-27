import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39540 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195197) (lf 8191147090228696973344) (lf 155653)) (node (lf 95119098552483) (lf 98967589650476) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 1022425976996937748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 8191075022739054264334) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646725) (lf 3539307) (lf 8117360117232259432486) (lf 1646725)) (node (lf 12550758563) (lf 8855401021365870575662) (lf 12550758563) (lf 12550758563)) (node (lf 6241787917) (lf 1044959919126413348) (lf 6241787917) (lf 6241787917)) (node (lf 16175177901) (lf 720657308266528788) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1035923580733145134) (lf 7674737348549831868472) (lf 1543675923)) (node (lf 132503030849709) (lf 16107044918) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704738771141) (lf 1022431477776384068) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131109) (lf 8191048005539336503318) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111115) (lf 1026937272199315540) (lf 14698111115) (lf 14698111115)) (node (lf 11511025036863824265240) (lf 139652607492186) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765561280206010400794) (lf 8117360102938608271372) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 8191327228716233981974) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3440973) (lf 8191210140623480274976) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 981879282807193644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 1022424877619511318) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 8191147080333092323342) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3449251) (lf 7674728331454972461094) (lf 13624254603)) (node (lf 130304007577765) (lf 1144009971320422446) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965257) (lf 138000520937520) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 7010510426915794632724) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836929063844724740) (lf 1026919680147488820) (lf 936856480001851452) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1044959922616074328) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 8191093041535610290198) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017735316) (lf 15301910628) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911276699) (lf 1022395190134030348) (lf 105015911276699) (lf 105015911276699)) (node (lf 761947) (lf 8191210129628363997196) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 6789194537325686030362) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155205) (lf 3211609) (lf 8560289137286418513952) (lf 1155205)) (node (lf 3288670245) (lf 8855473077860397006892) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022421579353014298) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 8117423154432903200782) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301739535) (lf 3506559) (lf 891809487940714544) (lf 5301739535)) (node (lf 34637770711055) (lf 117659824472116) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 1022425979412856888) (lf 14430150867) (lf 14430150867)) (node (lf 16175145137) (lf 7969822183543728963604) (lf 16175145137) (lf 16175145137))) (node (node (lf 83573018345606) (lf 442373) (lf 7674737351848366751806) (lf 83573018345606)) (node (lf 101716973740181) (lf 16107044942) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 7231790286609372577804) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 8117360108436166410262) (lf 2056411) (lf 2056411))) (node (node (lf 6375563287) (lf 1035953267547095140) (lf 6375563287) (lf 6375563287)) (node (lf 4228341807) (lf 1022438071088152588) (lf 4228341807) (lf 4228341807)) (node (lf 139652943790294) (lf 8559955861018387841038) (lf 139652943790294) (lf 139652943790294)) (node (lf 3309861) (lf 7674701303260138422298) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335879) (lf 3457381) (lf 855774093315112996) (lf 335879)) (node (lf 8560118009301034123428) (lf 1144009971319881774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 1022431475360464928) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 6789077440436839301140) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 1035922479140667399) (lf 8560226095687728234544) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 9371981916323250487348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 124809334456380) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007267) (lf 8560181044298291658772) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 12483354682) (lf 8191345268403510935620) (lf 10805780631)) (node (lf 65425170178103) (lf 9371972926716181774420) (lf 65425170178103) (lf 65425170178103)) (node (lf 12691900403601495359512) (lf 7674566187574735667212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783935) (lf 7231979443291280621590) (lf 17114783935) (lf 17114783935))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 1564849) (lf 1022425976594284558) (lf 1564849) (lf 1564849)) (node (lf 13134604255219359170628) (lf 6125012664882062114830) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3424565) (lf 8191093047033168429088) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 7674674284960909033504) (lf 548871)) (node (lf 99517413531813) (lf 810742498980167724) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 1022439171136667668) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 8560027918612425900046) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384601) (lf 3441009) (lf 7674674288259443916838) (lf 1384601)) (node (lf 24741897609229) (lf 126455514972206) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495245659191148556) (lf 124805710315558) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7584211047) (lf 7674566191972782178324) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 1144009971924451374) (lf 8117540271112959230008) (lf 1812127763)) (node (lf 11879686313) (lf 125352379449398) (lf 11879686313) (lf 11879686313)) (node (lf 121510330671253) (lf 1044959921273897028) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 6789122477532624715798) (lf 958549) (lf 958549))) (node (node (lf 10805797013) (lf 1080980467727859796) (lf 10805797013) (lf 10805797013)) (node (lf 12416622761) (lf 139653278580836) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 7231952416195958210572) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 6789122479731647971354) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3408207) (lf 8560172043696106668064) (lf 1204363)) (node (lf 127005338443943) (lf 116559775957036) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 972859989528608790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 7674674275065304383502) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3375485) (lf 8191291208715307974694) (lf 11476885643)) (node (lf 1062946280693907620) (lf 1144013269854765108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131955422724240) (lf 936845486160740400) (lf 131955422724240) (lf 131955422724240)) (node (lf 1974385) (lf 6789194534027151147028) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645284720644) (lf 1080962875541815348) (lf 1044943972181000252) (lf 10182981059645284720644)) (node (lf 837768498751226002) (lf 12483231802) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038389123694614) (lf 5460875833932270125068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 7010510428015306260502) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 15436144742) (lf 2214813719) (lf 2214813719)) (node (lf 1126004372998013082) (lf 1022405085738827788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 8191327223218675843084) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7969786158045244817434) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3342681) (lf 6789194542823244169252) (lf 1105927)) (node (lf 7046832169) (lf 6862999539014284247086) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1022435873004388378) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 7674737325460087685134) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96216999387275) (lf 810742499852582956) (lf 999895880608219184) (lf 96216999387275)) (node (lf 97318524510351) (lf 9371927873127721943092) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698602707) (lf 1044959920468590648) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 855765297222090772) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 125353251864630) (lf 8117504245614475083838) (lf 1253401)) (node (lf 134702322458773) (lf 1080990361923141710) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 5903633720499123699724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25502318652) (lf 7010591492808599076886) (lf 25502318652) (lf 25502318652))) (node (node (lf 4228046863) (lf 1080989263955099748) (lf 4228046863) (lf 4228046863)) (node (lf 69823216672815) (lf 1022399588314824718) (lf 69823216672815) (lf 69823216672815)) (node (lf 17047478486) (lf 6124994650483552600078) (lf 17047478486) (lf 17047478486)) (node (lf 3326247) (lf 7674728324857902694426) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335897) (lf 3408231) (lf 1044925280483246116) (lf 335897)) (node (lf 3959791659) (lf 837765196256067630) (lf 3959791659) (lf 3959791659)) (node (lf 647243) (lf 1044959918857977888) (lf 647243) (lf 647243)) (node (lf 2056429) (lf 7969669061156398088212) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 94566053412871) (lf 855785088431390776) (lf 9731956877)) (node (lf 1450033) (lf 1144016568389681206) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 127550328954940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 8560262109091584475156) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 119855827861582) (lf 8191327255104513048646) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 125358687682646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374647496) (lf 7010501415318493364236) (lf 119311374647496) (lf 119311374647496)) (node (lf 9408965512754617893054) (lf 8117423158830949711894) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013838499) (lf 6641611587432091074604) (lf 12013838499) (lf 12013838499)) (node (lf 1515681) (lf 1022438071222370318) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 7231817309306648477710) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473719) (lf 7010510433512864399392) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 855771894291857440) (lf 286739)) (node (lf 6641602578041397330052) (lf 1144008871808253996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182403) (lf 1022407285433204758) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 7674593210272011567118) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 3391859) (lf 882796790993616934) (lf 1138699)) (node (lf 33538393350157) (lf 8486529190285791756334) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 936839988602601510) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 738671706776043540) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 837768495663366196) (lf 8560289150480558047288) (lf 14161191059)) (node (lf 16174686353) (lf 1144046255204073526) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 1022439174492110918) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 7674566193072293806102) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832328853) (lf 14362402902) (lf 14832328853) (lf 14832328853)) (node (lf 34638710399019) (lf 16107110512) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956933029675210) (lf 8560117989505461846028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 8117288053041151606810) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3424597) (lf 8560181050895361425440) (lf 1597587)) (node (lf 1035920284480454790) (lf 119858310889516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 1130525562327777302) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 936826793187835918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3020038157) (lf 3473789) (lf 7010591507102250238000) (lf 3020038157)) (node (lf 1062946280693858444) (lf 9371783757939645825076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1022438073504071728) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 7674638249566820237332) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147957909) (lf 1144013269854748679) (lf 1044949469739221052) (lf 12147957909)) (node (lf 33538930286613) (lf 1144016568390189114) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 7010402336126691033100) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 7969741119849947774998) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214780943) (lf 983045) (lf 2214780943) (lf 2214780943)) (node (lf 4094124085) (lf 1022418279878557708) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451407) (lf 5903624714399380570126) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 7010591495007622332442) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3473755) (lf 8191147092427720228900) (lf 581639)) (node (lf 12416524455) (lf 8412526041208705155118) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1022408385615937568) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 8560226076996030562318) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95667109314694) (lf 94567060127788) (lf 8191210149419573297200) (lf 95667109314694)) (node (lf 105015240155279) (lf 12080578612) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 124807723647036) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 1044916484390223892) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 139646903238710) (lf 8191327250706466537534) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 8486466160781729382484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 7010438364923710062604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 855766396733718550) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844508694) (lf 1144039658134208519) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 17114325179) (lf 1022408384407977998) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 7010438366023221690382) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 8560226083593100328986) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1106053) (lf 3178857) (lf 7674728330355460833316) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 1026916379263615022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 90166597746724) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 6493947549655459119124) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 95666437537838) (lf 999900278654730296) (lf 10805715085)) (node (lf 62125695688721) (lf 1035944469373550646) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 1130517868430622782) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 5903651740395191353366) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 126452897726542) (lf 8191345275000580702288) (lf 14564139161)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 7010510422517748121612) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 8191237156723686408214) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 783720901215895596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1022407285298987028) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 8559982882616152113166) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277113) (lf 8191102054232423186464) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 999887084515196960) (lf 1138821)) (node (lf 8412526040113757855876) (lf 102266124582956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 82470016352278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8781695141208057757862) (lf 792711603769704462) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812062219) (lf 3252619) (lf 7674701309857208188966) (lf 1812062219)) (node (lf 97318390292645) (lf 8855473078959908634670) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 1044959919260631078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 8560027921910960783380) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 12080685108) (lf 972881979022753852) (lf 12013756563)) (node (lf 3959857203) (lf 12482887738) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 1022438075651555408) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 8560009908611962896406) (lf 2023543) (lf 2023543))) (node (node (lf 14832377997) (lf 14630821978) (lf 14832377997) (lf 14832377997)) (node (lf 11584834534455804051498) (lf 9371981942711529554020) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224371956382669815962) (lf 990868890009960460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 6494001596149522546714) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3408215) (lf 8560226086891635212320) (lf 106501)) (node (lf 2751782949) (lf 131952938975276) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 1022408385213284378) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 1044913185855340558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11611021453) (lf 3383707) (lf 8191183127821809025072) (lf 11611021453)) (node (lf 26941189349391) (lf 1144013269854961716) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151171) (lf 124806918275128) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856721) (lf 8560081965106489327636) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 8926117942) (lf 1044956066809086012) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 14362001486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 5903624713299868942348) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164312) (lf 792716001816215574) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375612431) (lf 17046683653) (lf 6375612431) (lf 6375612431)) (node (lf 1564735) (lf 1022424876948422668) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 7010429358823966933006) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 855768595756974106) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3514795) (lf 7674674287159932289060) (lf 1630343)) (node (lf 15637749925) (lf 837765192095285294) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 124805307662368) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 5682272796012252938260) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 11543814188) (lf 7674737344151785357360) (lf 3288473615)) (node (lf 105015105872015) (lf 1026919679140855860) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369477) (lf 124808529051708) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 7674728321559367811092) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 981886982274367546) (lf 7969930296323065118788) (lf 3825475609)) (node (lf 31339772796967) (lf 126458065109076) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 6125039685380314759180) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884026638398) (lf 972859988790181910) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 158331889188880) (lf 126452763656294) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819308721) (lf 124804099702798) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 8117243010447808053262) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 6493992592248802672672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3342697) (lf 8191327236412815376420) (lf 1646727)) (node (lf 11611234443) (lf 1144009971320078382) (lf 11611234443) (lf 11611234443)) (node (lf 5033730061) (lf 1022431475628900388) (lf 5033730061) (lf 5033730061)) (node (lf 1859755) (lf 6051252713483388846100) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 981880385204600878) (lf 8560145035292481929272) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 14630469686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 1022438074443595838) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 7231817313704694988822) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426299748362) (lf 14227767301) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 66524279136297) (lf 125358956118106) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232909905947) (lf 792710504258076684) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 7969930271034297679894) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 810742496161595436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 81370504724500) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 720654009731645454) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440955) (lf 7010555469509138186272) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 8560081971703559094304) (lf 90119)) (node (lf 99517413499043) (lf 8412526040109193527340) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1022431474555158548) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 8560009904213916385294) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1253521) (lf 3285391) (lf 8191147093527231856678) (lf 1253521)) (node (lf 12550758539) (lf 963865985822670894) (lf 12550758539) (lf 12550758539)) (node (lf 6241689613) (lf 1022413883576811558) (lf 6241689613) (lf 6241689613)) (node (lf 15906676909) (lf 7010483405318030360596) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 1080959577006932014) (lf 8117504242315940200504) (lf 1812111379)) (node (lf 11879702697) (lf 983094) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 1022435875822960708) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 8559982887014198624278) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698373275) (lf 1026937272333533268) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 126459138850916) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765570287405265141786) (lf 8191147079233580695564) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 8191345243114743496726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3457357) (lf 8560145022098342395936) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 11543363628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 1022425977131155478) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 8560081961807954444302) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3473785) (lf 8191237165519779430438) (lf 10403045515)) (node (lf 130304007577741) (lf 837768490630168628) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965201) (lf 1022421580829409328) (lf 7583965201) (lf 7583965201)) (node (lf 17114718439) (lf 7674593213570546450452) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981044251920580612) (lf 1035926879268028468) (lf 990899676335603772) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1022439175968505948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 8560027923010472411158) (lf 8523800679) (lf 8523800679))) (node (node (lf 120957017735308) (lf 15301640199) (lf 120957017735308) (lf 120957017735308)) (node (lf 102816351084699) (lf 1022398488668962828) (lf 102816351084699) (lf 102816351084699)) (node (lf 761941) (lf 8191237151226128269324) (lf 761941) (lf 761941)) (node (lf 3211543) (lf 792718200839471130) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1220741) (lf 3227993) (lf 747687702123823140) (lf 1220741)) (node (lf 3825541157) (lf 1035922480349102124) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022424877887946778) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 8191210130727875624974) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5301723147) (lf 95666437472263) (lf 936845484885508144) (lf 5301723147)) (node (lf 91277957943850287122169894) (lf 8855401024664405458996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698586323) (lf 1022431476971077688) (lf 14698586323) (lf 14698586323)) (node (lf 132506789224625) (lf 8117396136133673811988) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963853893275631750) (lf 1089590) (lf 8117459209618201296958) (lf 963853893275631750)) (node (lf 101716973625493) (lf 983118) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 7674512144379207122956) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 8191147084731138834454) (lf 2056379) (lf 2056379))) (node (node (lf 4228079631) (lf 1035953265466703879) (lf 4228079631) (lf 4228079631)) (node (lf 69823216705583) (lf 1022439170599796748) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967062742) (lf 5682272792713718054926) (lf 14967062742) (lf 14967062742)) (node (lf 3162407) (lf 7969849208440028119066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3506533) (lf 936838887815741476) (lf 204817)) (node (lf 1400875) (lf 837765193437495342) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1022435873407041568) (lf 15638143177) (lf 15638143177)) (node (lf 1630363544824922154) (lf 675621311992741908) (lf 1630363544824922154) (lf 1630363544824922154))) (node (node (lf 3288604689) (lf 1080958477495304236) (lf 8191327243009885143088) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 1080962874669400116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 122052435230780) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 7969930269934786052116) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 1026922978548154426) (lf 7969930297422576746566) (lf 12416393367)) (node (lf 31339772698647) (lf 9371981933915436531796) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900403601361141784) (lf 8191075021639542636556) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114718431) (lf 7305766419586253045782) (lf 17114718431) (lf 17114718431))) (node (node (lf 2885984291) (lf 1144046255204073479) (lf 2885984291) (lf 2885984291)) (node (lf 1564833) (lf 936826794463068174) (lf 1564833) (lf 1564833)) (node (lf 13134604255219359170596) (lf 6493947546356924235790) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359031) (lf 8560027928508030550048) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3424579) (lf 7969822190140798730272) (lf 155659)) (node (lf 125905692598437) (lf 9371756731943835041836) (lf 125905692598437) (lf 125905692598437)) (node (lf 6778691653) (lf 1044959918052671508) (lf 6778691653) (lf 6778691653)) (node (lf 131407277777063) (lf 747675607495917582) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646745) (lf 3457393) (lf 8191183122324250886182) (lf 1646745)) (node (lf 33538124898317) (lf 131953073193006) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232238784583) (lf 1022421580158320678) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 7969714097152671875092) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 98959670804485) (lf 8191327247407931654200) (lf 10134659219)) (node (lf 11879686289) (lf 1144039658134208566) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 1022431477910601798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958517) (lf 720658407778156566) (lf 958517) (lf 958517))) (node (node (lf 10805797005) (lf 116557159006292) (lf 10805797005) (lf 10805797005)) (node (lf 12416622745) (lf 131956831289446) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 7674674273965792755724) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 720660606801412122) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3440975) (lf 7674737335355692335136) (lf 1335435)) (node (lf 127005338427555) (lf 9371900847131911159852) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 1022435872735952918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 8191183109130111352846) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3391869) (lf 8560226090190170095654) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 837768491972378676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16107839632) (lf 1022431476434206768) (lf 16107839632) (lf 16107839632)) (node (lf 62129454063665) (lf 792714902304587796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 98964972961844) (lf 972891874627551292) (lf 12147925139)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 5903597691702104670220) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 7231871356900223533078) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813711) (lf 16107217008) (lf 2214813711) (lf 2214813711)) (node (lf 1126002723126591642) (lf 1022407284762116108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909938767) (lf 8191345237617185357836) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440927) (lf 8191147086930162090010) (lf 3440927) (lf 3440927)))) (node (node (node (lf 122887) (lf 3359067) (lf 792723698397610020) (lf 122887)) (node (lf 7046897705) (lf 810743595673223214) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022438072027676698) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110461640) (lf 8117459183229922230286) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783705509597364358) (lf 810742494416699399) (lf 1044931877553012784) (lf 783705509597364358)) (node (lf 105015240155303) (lf 125356405981236) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 104460248924220) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 936830091722719252) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 126452763508790) (lf 8191291221909447508030) (lf 1677910037)) (node (lf 828761849185206420) (lf 8043744303011894837332) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 6124994649384040972300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208914994659388) (lf 7674674279463350894614) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6375530511) (lf 125353252028516) (lf 6375530511) (lf 6375530511)) (node (lf 8523341879) (lf 1022401787338113038) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 6493929531958414721038) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 8560172040397571784730) (lf 3244331) (lf 3244331)))) (node (node (node (lf 598041) (lf 3424615) (lf 7674701308757696561188) (lf 598041)) (node (lf 3154468899) (lf 9371783754641110941742) (lf 3154468899) (lf 3154468899)) (node (lf 614467) (lf 1022408385884373028) (lf 614467) (lf 614467)) (node (lf 1941707) (lf 8191029990041315360788) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 1144008872278605868) (lf 882806686598266936) (lf 10805715087)) (node (lf 26941189365801) (lf 116553870327862) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726246480931749908) (lf 127558583386172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 8191345242015231868948) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 638981) (lf 8560262136579375169606) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 126458199326806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 977398781112287384) (lf 7231862344203410636812) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089201) (lf 8191210135125922136086) (lf 2089201) (lf 2089201))) (node (node (lf 11476983971) (lf 783720896786710572) (lf 11476983971) (lf 11476983971)) (node (lf 1450145) (lf 1044959917650018318) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 7674539167076483022862) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522871) (lf 7305658338692754096160) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 891800691847692320) (lf 548883)) (node (lf 8412490009117514285188) (lf 837764093925867564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 1022408384944848918) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 8117315068041846112270) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3424627) (lf 990883183661121574) (lf 1006739467)) (node (lf 33538124849165) (lf 8855464071760653877294) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 1022431475763118118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 7674584206371291693076) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 98964972617780) (lf 882809985133166652) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 139646433427510) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002017000365523092) (lf 1130525565549002822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 7969714098252183502870) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832328845) (lf 1026938371845161046) (lf 14832328845) (lf 14832328845)) (node (lf 34638710399003) (lf 139654083887216) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675162) (lf 855760899175579660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 8191075029336124031002) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3473749) (lf 7969930276531855818784) (lf 1597603)) (node (lf 1035923583082487942) (lf 8855419034664868462636) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 963880284776317062) (lf 1044959918186889238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227497) (lf 972855590743670798) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 7231952435987167510576) (lf 9887652990688889487364)) (node (lf 1433647) (lf 981883680853704756) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1022439173015715888) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792259289136) (lf 7969786154746709934100) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14295441557) (lf 1144013270459334708) (lf 999917870841004092) (lf 14295441557)) (node (lf 31339638464533) (lf 963886874261880910) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 7674485122781442850828) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 8191102048734865047574) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128791) (lf 1089656) (lf 4228128791) (lf 4228128791)) (node (lf 4094124077) (lf 76972458213388) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 6124985643284297842702) (lf 6376087631) (lf 6376087631)) (node (lf 3211553) (lf 7674674281662374150170) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3490139) (lf 8560081973902582349860) (lf 1171591)) (node (lf 15637749927) (lf 8855247898978539700270) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1022413883174158368) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110232232) (lf 8191327224318187470862) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1187857) (lf 837764097616855084) (lf 8560145030894435418160) (lf 1187857)) (node (lf 131403519221903) (lf 139650057355316) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 108858295500860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 7674701299961603538964) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 139647037456438) (lf 8560262132181328658494) (lf 2214797333)) (node (lf 1098977826827436180) (lf 119860995244116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 7674521151578461880332) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 882787994900594710) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10551960982613844508686) (lf 1144039658738401380) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 17114325167) (lf 1022413881966198798) (lf 17114325167) (lf 17114325167)) (node (lf 811043) (lf 7305586271203111387150) (lf 811043) (lf 811043)) (node (lf 3408175) (lf 8191327230915257237530) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187975) (lf 3211625) (lf 8191246171619522560036) (lf 1187975)) (node (lf 11745468587) (lf 1035923578652573742) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 124805576097828) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 7674539170375017906196) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 837765197128482862) (lf 1044936275599523896) (lf 11879456909)) (node (lf 62125695672361) (lf 1144030862041055286) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 972881979761164350) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 6493947550754970746902) (lf 2056371) (lf 2056371))) (node (node (lf 7969822190145161576596) (lf 8926462030) (lf 8191345279398627213400) (lf 7969822190145161576596)) (node (lf 31339772813353) (lf 8486529212276024311894) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311240331416) (lf 7674593209172499939340) (lf 119311240331416) (lf 119311240331416)) (node (lf 3227907) (lf 7674737329858134196246) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 9371729710346070769708) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 1022408384810631188) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134705543946405) (lf 6125039686479826386958) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309881) (lf 8560036935707285307424) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1044923081459990560) (lf 1204357)) (node (lf 1368103) (lf 8855274919476792344620) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 124804636573718) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076843046387410583718) (lf 7010555459613533536270) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722763) (lf 3375481) (lf 8117423167627042734118) (lf 9597722763)) (node (lf 97318390292621) (lf 1035923579860729902) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1022418282294476848) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 6494001592850987663380) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 12080701492) (lf 990896377800671292) (lf 14161240211)) (node (lf 3959873587) (lf 1026922976333381690) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1044959922079203408) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 6789140491931134230550) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832279693) (lf 14630838362) (lf 14832279693) (lf 14832279693)) (node (lf 11584834534455804051482) (lf 1144039658134372452) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1810525) (lf 999876089398919180) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 7010510430214329516058) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3424599) (lf 8560262115688654241824) (lf 172037)) (node (lf 3288670247) (lf 11543707692) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1022418280818081818) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 7305766415188206534670) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774698310208405636) (lf 3408255) (lf 8560118009296671146032) (lf 774698310208405636)) (node (lf 34637904994343) (lf 116560312827956) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151123) (lf 1022421581366280248) (lf 5839151123) (lf 5839151123)) (node (lf 16175177905) (lf 7010591491709087449108) (lf 16175177905) (lf 16175177905))) (node (node (lf 5838921751) (lf 116557158711350) (lf 1044957166320730172) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 14630469710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 6051198665889813790732) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466164280) (lf 7010555464011580047382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375858209) (lf 17046741118) (lf 6375858209) (lf 6375858209)) (node (lf 34638576148527) (lf 1022425976460066828) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604055) (lf 7231790287708884205582) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 936833390257602586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 57349) (lf 3375461) (lf 8117396144929766834212) (lf 57349)) (node (lf 12416589993) (lf 95662746550318) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1022421579755667488) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 5903633724897170210836) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 11543830572) (lf 8191246178216592326704) (lf 5435957263)) (node (lf 131403384938639) (lf 9371972909123995729972) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369429) (lf 118753900298300) (lf 48933972369429) (lf 48933972369429)) (node (lf 13651122103079349665842) (lf 8560172037099036901396) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972959257) (lf 12482723845) (lf 8191291225207982391364) (lf 5972959257)) (node (lf 31339772796951) (lf 131955623329876) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426865737) (lf 6493974566855176880140) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884494345342271550) (lf 990874387568099350) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1319065) (lf 1144040757645852677) (lf 1319065) (lf 1319065)) (node (lf 12819308705) (lf 855762001170251790) (lf 12819308705) (lf 12819308705)) (node (lf 1859747) (lf 8191029986742780477454) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 6789140497428692369440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3359083) (lf 8560280132286187012132) (lf 1187973)) (node (lf 11745452195) (lf 8043735274921919152174) (lf 11745452195) (lf 11745452195)) (node (lf 6241738765) (lf 1022435873675477028) (lf 6241738765) (lf 6241738765)) (node (lf 1663147) (lf 6125039689778361270292) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 11678031918) (lf 7674728341350577111096) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 119854821228598) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510599237829) (lf 1130525565012131902) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056518695862450) (lf 7674539171474529533974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 14228168788) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 126458467762266) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765570287955625001034) (lf 7010555458514021908492) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 8117504223624242528278) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 7822230229749414133804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 124804502355988) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 7010483402019495477262) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 7231916398394055458848) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3309885) (lf 828750296393383968) (lf 155655)) (node (lf 125905692565667) (lf 8486313016404165951532) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778560579) (lf 1022435872601735188) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563847118798886) (lf 7674584203072756809742) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1384593) (lf 3375473) (lf 8560081975002093977638) (lf 1384593)) (node (lf 6862972516324592599178) (lf 119858445107246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495245659191197764) (lf 1022418281623388198) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 131957302001836) (lf 7231844334202947633172) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 3422724115) (lf 95666438078510) (lf 8191291218610912624696) (lf 3422724115)) (node (lf 11879702673) (lf 17046683702) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771093) (lf 1022438074846249028) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131061) (lf 6125039690877872898070) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073868939) (lf 1035944471454072916) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289750265880) (lf 131956697071716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610379350227) (lf 8560081960708442816524) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 8560289131788860375062) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3490125) (lf 7305793446681575456800) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1026915279751987244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1022431474689376278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 828740400788733966) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476787339) (lf 3187075) (lf 8191246172719034187814) (lf 11476787339)) (node (lf 130303739076749) (lf 12080037940) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839688) (lf 1022424879364341808) (lf 16107839688) (lf 16107839688)) (node (lf 16040911023) (lf 8191102047635353419796) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 1035926877187244039) (lf 999906875724562492) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1044959922884509788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 6494001593950499291158) (lf 8523800663) (lf 8523800663))) (node (node (lf 120956615032972) (lf 15301927012) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998078634) (lf 1022399588180606988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853205) (lf 8191246158425383026700) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7010555466210603302938) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3277145) (lf 7010510435711887654948) (lf 1351813)) (node (lf 7046766629) (lf 9371981911925203976236) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1022425977399590938) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659657) (lf 8560145012202737745934) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5301985295) (lf 8925921287) (lf 972874282441343024) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 119858847760436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 1022435875017654328) (lf 14295916739) (lf 14295916739)) (node (lf 16174948529) (lf 8191183112428646236180) (lf 16174948529) (lf 16174948529))) (node (node (lf 117657945956486) (lf 442375) (lf 8191246185913173721150) (lf 117657945956486)) (node (lf 134702591025317) (lf 17046683726) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 8191020978444014092300) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852499005) (lf 8560081966206000955414) (lf 7852499005) (lf 7852499005))) (node (node (lf 6375563279) (lf 1080989263820882020) (lf 6375563279) (lf 6375563279)) (node (lf 8523341883) (lf 1044959917515800588) (lf 8523341883) (lf 8523341883)) (node (lf 139652943790294) (lf 5903633721598635327502) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211559) (lf 8191210137324945391642) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3539301) (lf 990882084149493796) (lf 335889)) (node (lf 3154485291) (lf 102266258800686) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 1022438072430329888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958125) (lf 7010438369321756573716) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 1080958476085460999) (lf 8560262124484747264048) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 12482723894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 124809468690492) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 8191291198819703324692) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 1080966174076698682) (lf 8117504250012521594950) (lf 14563877015)) (node (lf 65424767508519) (lf 1144030862041350228) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441764553) (lf 8560009903114404757516) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114718399) (lf 7674701301061115166742) (lf 17114718399) (lf 17114718399))) (node (node (lf 11208532131) (lf 139646433427461) (lf 11208532131) (lf 11208532131)) (node (lf 12416589985) (lf 1022431474152505358) (lf 12416589985) (lf 12416589985)) (node (lf 13134604253569890156580) (lf 6789095451536813932558) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408183) (lf 6494001599448057430048) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 8191183119025716002848) (lf 286731)) (node (lf 125906229469349) (lf 837764092583657516) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 1022401787874983958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 7010510423617259749390) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646761) (lf 3482023) (lf 8560118003799113007142) (lf 1646761)) (node (lf 33538393350181) (lf 11677925422) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 1022424878693253158) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 8191075026037589147668) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 98964972421172) (lf 8191345261806441168952) (lf 10403094675)) (node (lf 16174686381) (lf 126451891093558) (lf 16174686381) (lf 16174686381)) (node (lf 8117540287063797563540) (lf 1022435875957178438) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852564565) (lf 7010483406417541988374) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832378011) (lf 116557293224020) (lf 14832378011) (lf 14832378011)) (node (lf 101716906541208) (lf 15436021862) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610245066907) (lf 8117396131735627300876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7010483408616565243930) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3457359) (lf 7969885240535582031904) (lf 1597579)) (node (lf 783718705347707014) (lf 117659287601196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118210990497987) (lf 1022438071759241238) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755017) (lf 8560117990604973473806) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 8560280133385698639910) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 102266661453876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955422724240) (lf 972874283179769904) (lf 131955422724240) (lf 131955422724240)) (node (lf 1657386792662138960) (lf 7010555462912068419604) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295408787) (lf 1144013269854748677) (lf 990906273405468732) (lf 14295408787)) (node (lf 31339638579237) (lf 1026922977675739194) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 6493893502061884063756) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128795) (lf 16107044871) (lf 4228128795) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 1022408384273760268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 5534689832924518449166) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490079) (lf 8560081968405024210970) (lf 3490079) (lf 3490079)))) (node (node (node (lf 188423) (lf 3391835) (lf 7010555471708161441828) (lf 188423)) (node (lf 11342766245) (lf 8043591159733843034158) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1044959918455324698) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461608) (lf 8117504219226196017166) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 79174434898054) (lf 810742499986800684) (lf 7674701315354766327856) (lf 79174434898054)) (node (lf 97318524477583) (lf 126455917625396) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 124807320944700) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 972858889278554132) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 131950321729590) (lf 8560226103384309628990) (lf 2214797335)) (node (lf 1098979476296319140) (lf 117661971955796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 6493929530858903093260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25502122044) (lf 8191183113528157863958) (lf 25502122044) (lf 25502122044))) (node (node (lf 6375858199) (lf 1144039658134208517) (lf 6375858199) (lf 6375858199)) (node (lf 8523341871) (lf 1022405085873045518) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 6789077437138304417806) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 7674737332057157451802) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598057) (lf 3457383) (lf 8191210142822503530532) (lf 598057)) (node (lf 3959808043) (lf 954858784151945262) (lf 3959808043) (lf 3959808043)) (node (lf 745547) (lf 1022413883442593828) (lf 745547) (lf 745547)) (node (lf 1941675) (lf 8559964871516177481748) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 1144008872412823596) (lf 936849882932019256) (lf 11879456911)) (node (lf 62125695688749) (lf 639030) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400518164) (lf 1022424880303865918) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 8560280123490093989908) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 1089614) (lf 8191345269503022563398) (lf 12416458905)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374647448) (lf 7674584201973245181964) (lf 119311374647448) (lf 119311374647448)) (node (lf 2081008) (lf 8560145016600784257046) (lf 2081008) (lf 2081008))) (node (node (lf 12013854883) (lf 95669054717996) (lf 12013854883) (lf 12013854883)) (node (lf 104465954111648) (lf 1022399588717477908) (lf 104465954111648) (lf 104465954111648)) (node (lf 134705812644005) (lf 7969687072256372719630) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178809) (lf 7674593220167616217120) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 936836688792485920) (lf 548899)) (node (lf 8412526037914533249156) (lf 7822257251347178405932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954873085387358340) (lf 1022413882503069718) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266394310) (lf 8191102044336818536462) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812045835) (lf 3473779) (lf 999890383050080294) (lf 1812045835)) (node (lf 11068316686594672508964) (lf 1026916380605972526) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 100949364581849158054887438) (lf 1022435873809694758) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 8117306064141126238228) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 954862085975212084) (lf 891817184522125372) (lf 12013723795)) (node (lf 1466419) (lf 954865381221711930) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1044959921408114758) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547829) (lf 8117288050842128351254) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805747853) (lf 1035945571099918422) (lf 10805747853) (lf 10805747853)) (node (lf 34638576050203) (lf 17046683768) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 882782497342455820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 8560009910810986151962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 8117504229121800667168) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 125355869110316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 1022405086678351898) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 990869989521588238) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731940491) (lf 3539325) (lf 7674674293757002055728) (lf 9731940491)) (node (lf 26941189349415) (lf 12080234548) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107603027) (lf 1044959919931719728) (lf 6107603027) (lf 6107603027)) (node (lf 16175194345) (lf 8117360107336654782484) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295670933) (lf 102258474139653) (lf 1044953867785797692) (lf 14295670933)) (node (lf 33538661720085) (lf 981901273039798350) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 8190993956846249820172) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 8560036930209727168534) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6375612439) (lf 983047) (lf 6375612439) (lf 6375612439)) (node (lf 4094074925) (lf 124803965485068) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 6493920524759159963662) (lf 8523604059) (lf 8523604059)) (node (lf 3244321) (lf 8191183115727181119514) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3539291) (lf 828752495416639524) (lf 1237127)) (node (lf 11879653541) (lf 810743598491795502) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1022418281220735008) (lf 14564270279) (lf 14564270279)) (node (lf 1080992018976014504) (lf 8191345238716696985614) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1140973581) (lf 954857687928700972) (lf 7674728336952530599984) (lf 1140973581)) (node (lf 96218744414351) (lf 8486529193584326639668) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 124807857881148) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 8191210134026410508308) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 102263507501114) (lf 8191345265104976052286) (lf 3825410069)) (node (lf 1098979476296204436) (lf 981901275053113428) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882133) (lf 8191029985643268849676) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 891795194289553430) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10551960982613441822734) (lf 1080990363332509798) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 140200551866543) (lf 1022418280012775438) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 7674521152677973508110) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 8191345245313766752282) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3260777) (lf 8117504231320823922724) (lf 1253511)) (node (lf 11611234467) (lf 1080959575597367342) (lf 11611234467) (lf 11611234467)) (node (lf 119860392116362) (lf 1022424878559035428) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958059) (lf 8191048004439824875540) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 95666437734446) (lf 7674701319752812838968) (lf 14026940557)) (node (lf 62125695672337) (lf 14362001462) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330785989) (lf 1022435875420307518) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 693636810013884438) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 963886877416013908) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 8855464093750886432854) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 8191102043237306908684) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8191246163922941165590) (lf 3260675) (lf 3260675))) (node (node (lf 29140078338083) (lf 810742494550982700) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 1022413882368851988) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 6493974567954688507918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 6789194540624220913696) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 7674701306558673305632) (lf 1335429)) (node (lf 30239724216359) (lf 837764096744439852) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276696404100) (lf 137998776107030) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870067985174806694) (lf 7674638246268285353998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 3408249) (lf 8191210143922015158310) (lf 10403029131)) (node (lf 95119232770189) (lf 9371981913024715604014) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 96763667513392) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 6789149498030877360148) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 1026919680013271092) (lf 999903577189630012) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 116560715481146) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 1022438076188426328) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 738672806287671318) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971266199692) (lf 119855693889626) (lf 87971266199692) (lf 87971266199692)) (node (lf 11584825526706189451290) (lf 1144040757646000230) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869909) (lf 7674701295563557027852) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 8191102050933888303130) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3490135) (lf 8191345248612301635616) (lf 303109)) (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 84669039607834) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 7674701296663068655630) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3441023) (lf 855780690384879664) (lf 1171471)) (node (lf 26941189316623) (lf 8412670159695316156468) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 882806688678707256) (lf 6107586627) (lf 6107586627)) (node (lf 132507057660081) (lf 7231952420594004721684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546404981246148614) (lf 116557292929078) (lf 7674728344649111994430) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 15301640270) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 6493920523659648335884) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466033208) (lf 7674638250666331865110) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812127759) (lf 17046683655) (lf 1812127759) (lf 1812127759)) (node (lf 4228341815) (lf 1022431474018287628) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 7674512145478718750734) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 999883785980313626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139271) (lf 3391845) (lf 8191183121224739258404) (lf 139271)) (node (lf 15637815465) (lf 11677384750) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1022424878290599968) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 6124994653782087483412) (lf 811083) (lf 811083))) (node (node (lf 2214731789) (lf 1026915281966759980) (lf 8117504237917893689392) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 8855473082258443518004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132995625029) (lf 124809065988156) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 7674737328758622568468) (lf 2023669) (lf 2023669))) (node (node (lf 5973155865) (lf 12483338298) (lf 8560226106682844512324) (lf 5973155865)) (node (lf 34638441930791) (lf 14228062292) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 6789122472035066576908) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783983) (lf 999881586957058070) (lf 17114783983) (lf 17114783983))) (node (node (lf 1319057) (lf 1144040758115811430) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 1022421578547707918) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 8559964868217642598414) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 738678303845810208) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3391851) (lf 6789194543922755797030) (lf 1253509)) (node (lf 12550791339) (lf 116559910174766) (lf 12550791339) (lf 12550791339)) (node (lf 6241787973) (lf 1022438072698765348) (lf 6241787973) (lf 6241787973)) (node (lf 9224444023323630321834) (lf 6493974571253223391252) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7674638256168252850316) (lf 11678048302) (lf 7969876246530466807864) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 15301640246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134705007239381) (lf 1044959920871243838) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 7969687076654419230742) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 14227767303) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119913) (lf 131956025983066) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765570287955625000986) (lf 7231916387398939181068) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 8191291199919214952470) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 7896017206044386557996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1022421578950361108) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 7674638256163890004000) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 7010591498306157215776) (lf 286727)) (node (lf 125906229436579) (lf 8855247897879028072492) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778593349) (lf 1022438071625023508) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563297027211302) (lf 8191093037137563779086) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646737) (lf 3408241) (lf 828753594928267302) (lf 1646737)) (node (lf 1417261) (lf 125356003328046) (lf 1417261) (lf 1417261)) (node (lf 1495245658788495372) (lf 91266109374502) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 1144009971790233646) (lf 8560226100085774745656) (lf 5570207763)) (node (lf 16174686383) (lf 1035953265466703926) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206597) (lf 1022439174357893188) (lf 134705007206597) (lf 134705007206597)) (node (lf 958565) (lf 6493974572352735019030) (lf 958565) (lf 958565))) (node (node (lf 981886983751221386) (lf 1035944471588290644) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289616048152) (lf 15301804132) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350171) (lf 828739301277106188) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 6493974574551758274586) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3359055) (lf 7674728328156437577760) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 7896161321232462676012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 1130517865746268182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 7010591488410552565774) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3219847) (lf 8560181054193896308774) (lf 13624270987)) (node (lf 792728653582860428) (lf 98964100005940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027391120) (lf 1022425978875985968) (lf 14027391120) (lf 14027391120)) (node (lf 17114718383) (lf 8560036929110215540756) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645083369476) (lf 1035926879402246196) (lf 936857579513495612) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 1044959923018727518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800631) (lf 747680005542428694) (lf 8523800631) (lf 8523800631))) (node (node (lf 120957017686156) (lf 15435874309) (lf 120957017686156) (lf 120957017686156)) (node (lf 1126004372998078618) (lf 1022401787203895308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832845012) (lf 8191291194421656813580) (lf 14832845012) (lf 14832845012)) (node (lf 3326231) (lf 7674638252865355120666) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3293529) (lf 8560036937906308562980) (lf 1613957)) (node (lf 3825606697) (lf 810743594062610478) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1022431474957811738) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 8560172033800502018062) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81605370723237347941498886) (lf 783720902088310828) (lf 990888681219260464) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 8855419039062914973748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 1022438074040942648) (lf 14295916691) (lf 14295916691)) (node (lf 8892402629997261095088) (lf 8560117993903508357140) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657878806662) (lf 1105974) (lf 7969930293024530235454) (lf 117657878806662)) (node (lf 134702591025301) (lf 1035953265466703950) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 8559955859918876213260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25502318684) (lf 828744798835245078) (lf 25502318684) (lf 25502318684))) (node (node (lf 6375858203) (lf 1080989262411497479) (lf 6375858203) (lf 6375858203)) (node (lf 4228309039) (lf 1022398488803180558) (lf 4228309039) (lf 4228309039)) (node (lf 17047478490) (lf 6051207674188580175886) (lf 17047478490) (lf 17047478490)) (node (lf 3309863) (lf 8560145018799807512602) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3359079) (lf 999889283538452516) (lf 598033)) (node (lf 3020251171) (lf 8855274920576303972398) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 1022439171941974048) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 7674521155976508391444) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 94566926450732) (lf 8191345257408394657840) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 102262634922038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 138003608223804) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 8560226080294565445652) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 102263507845178) (lf 8560226107782356140102) (lf 10805780629)) (node (lf 34638307581975) (lf 119861129461846) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 738667308729532428) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114587327) (lf 7969849206241004863510) (lf 17114587327) (lf 17114587327))) (node (node (lf 11476967587) (lf 139646433427463) (lf 11476967587) (lf 11476967587)) (node (lf 1515697) (lf 1022435872199081998) (lf 1515697) (lf 1515697)) (node (lf 130307766132933) (lf 7010456380421731205134) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 6789149504627947126816) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 8560118000500578123808) (lf 548875)) (node (lf 125906229502117) (lf 11543167020) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853827) (lf 1022405086409916438) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288167) (lf 7305658328797149446158) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7379454317793767374980) (lf 3359091) (lf 855775192826740774) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 1022425978204897318) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210991) (lf 8560009907512451268628) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 98965106638900) (lf 8560280143281303289912) (lf 12013707411)) (node (lf 16174686377) (lf 1144040757645852726) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406036) (lf 1022438074980466758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564533) (lf 7231844335302459260950) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094669) (lf 1144030862645379156) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 8191183108030599725068) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7674566195271317061658) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3375445) (lf 8191246169420499304480) (lf 1335443)) (node (lf 8486285992611741450374) (lf 8855401020266358947884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520195) (lf 1022439171270885398) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642341) (lf 855761998687207438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3441021) (lf 828759092486406192) (lf 1155085)) (node (lf 1062944631225090188) (lf 8855274923874838855732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131955422724240) (lf 1022435874480783408) (lf 131955422724240) (lf 131955422724240)) (node (lf 1657386792662138928) (lf 7231916391796985692180) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283283) (lf 1144013270325116980) (lf 999913472794427452) (lf 117110136283283)) (node (lf 33538930286629) (lf 9371972912422530613306) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 639588116927201292) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 7674593214670058078230) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612443) (lf 16107233392) (lf 6375612443) (lf 6375612443)) (node (lf 33539064504365) (lf 1022413881831981068) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087639) (lf 5682263785514463297550) (lf 6376087639) (lf 6376087639)) (node (lf 3522847) (lf 828746997858500634) (lf 3522847) (lf 3522847)))) (node (node (node (lf 319495) (lf 3440987) (lf 7674638258362913259556) (lf 319495)) (node (lf 11879653543) (lf 98967723868206) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022407286104293408) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 8191291195521168441358) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95667176464518) (lf 94566925910060) (lf 8117423173124600873008) (lf 95667176464518)) (node (lf 131403519221927) (lf 131953475846196) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569923) (lf 107758783856700) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 990873288056471572) (lf 958515) (lf 958515))) (node (node (lf 3825410071) (lf 8926462006) (lf 8117540274411494113342) (lf 3825410071)) (node (lf 1098979476296319124) (lf 8412679184486756958292) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 675616913946230796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914994659388) (lf 8560117995003019984918) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6375858191) (lf 1144039658604183652) (lf 6375858191) (lf 6375858191)) (node (lf 12819325103) (lf 1022407284896333838) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 675618013457858574) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 8191291202118238208026) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 8560145024297365651492) (lf 79791760605869320014184452)) (node (lf 3154468875) (lf 11677581358) (lf 3154468875) (lf 3154468875)) (node (lf 6107553867) (lf 1022418281489170468) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 5903651739295679725588) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 810743599364210734) (lf 990893079265771576) (lf 14026940559)) (node (lf 62125695688745) (lf 14227767350) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510599237843) (lf 1022431477373730878) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056419) (lf 8560289130689348747284) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 1105998) (lf 8560262142076933308496) (lf 14563942553)) (node (lf 93696104730988573316399126) (lf 14362280022) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 977398781112287384) (lf 8191093036038052151308) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162371) (lf 7674728322658879438870) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 8486285994806401679404) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1022405086275698708) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 8191048001141289992206) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227961) (lf 7969741125347505913888) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 972865486348320800) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 7896044227642150830124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 1022418280549646358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 8560036925811680657422) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2885787659) (lf 3506547) (lf 1044926379994873894) (lf 2885787659)) (node (lf 11068316684945203691532) (lf 9371972905825460846638) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100949364644900102929465358) (lf 1022438072832983078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 8191093040436098662420) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 981883683739484212) (lf 936853181466918972) (lf 14161207443)) (node (lf 3691421747) (lf 981886979388588090) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 8191075027137100775446) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832378005) (lf 1080981567373705302) (lf 14832378005) (lf 14832378005)) (node (lf 32439015923739) (lf 1035953266674679908) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 936825693676208140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 8191093043734633545754) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8191291205416773091360) (lf 1089541)) (node (lf 1384489) (lf 126455380754476) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1022407285701640218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 999877188910546958) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11610988683) (lf 3359103) (lf 7969822198936891752496) (lf 11610988683)) (node (lf 34637904994347) (lf 1080962874132250676) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107619411) (lf 101161714024504) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 8191147083631627206676) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230218758660702340) (lf 102263507337270) (lf 999920069864292412) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 14227767374) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 8559928838321111941132) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 6789194535126662774806) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128783) (lf 1106040) (lf 4228128783) (lf 4228128783)) (node (lf 1423171021246464044) (lf 1022421578413490188) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825364418639) (lf 666610814203101198) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 8560117997202043240474) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3318163) (lf 7010591500505180471332) (lf 1368199)) (node (lf 12416524453) (lf 9371756733043346669614) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 87967574491168) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 8560289127390813863950) (lf 909411) (lf 909411))) (node (node (lf 2214731791) (lf 981879285692973100) (lf 8117450194722365145136) (lf 2214731791)) (node (lf 105015105904783) (lf 8855464075059188760628) (lf 105015105904783) (lf 105015105904783)) (node (lf 51133264076883) (lf 114355853721660) (lf 51133264076883) (lf 51133264076883)) (node (lf 811091) (lf 8560145015501272629268) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 954865384510095418) (lf 8560181070686570725444) (lf 5972893717)) (node (lf 34638441930803) (lf 125358553464916) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526426882121) (lf 6493947545257412608012) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563509310) (lf 936831191234347030) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1318945) (lf 1080990363466727526) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 78071969841166) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 7969669057857863204878) (lf 1892579) (lf 1892579)) (node (lf 3522863) (lf 6125057710773940551712) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384583) (lf 3309929) (lf 8560226089090658467876) (lf 1384583)) (node (lf 12550774955) (lf 95665565319214) (lf 12550774955) (lf 12550774955)) (node (lf 6241738821) (lf 1022425978070679588) (lf 6241738821) (lf 6241738821)) (node (lf 1859787) (lf 8559982885914686996500) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 954858787440328750) (lf 8191210153817619808312) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 1035945568885194806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785941) (lf 990896378270679102) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 963886877550231636) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136309) (lf 8855473100950141190230) (lf 66524279136309) (lf 66524279136309)) (node (lf 52233044189211) (lf 8560036924712169029644) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 8560181045397803286550) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 6862999537914772619308) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1022418280415428628) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 6789122473134578204686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 792721499374354464) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 8117423164328507850784) (lf 1597573)) (node (lf 56628540203047) (lf 9371783753541599313964) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 855766399216762902) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8117360104038119899150) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3424633) (lf 8560145025396877279270) (lf 11476770955)) (node (lf 97318390243469) (lf 9372026949020989390894) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 124806381404208) (lf 5436465169) (lf 5436465169)) (node (lf 17114734831) (lf 747678906030800916) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 1026919677798285319) (lf 1044939574134423612) (lf 1220629)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1022439175700070488) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 7674584207470803320854) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889287708812) (lf 15301640197) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11584834533905444192282) (lf 16845135932) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241869909) (lf 8117423153333391573004) (lf 6241869909) (lf 6241869909)) (node (lf 3326229) (lf 8560036932408750424090) (lf 3326229) (lf 3326229)))) (node (node (node (lf 565253) (lf 3178841) (lf 8560280130087163756576) (lf 565253)) (node (lf 7046766631) (lf 9371972904725949218860) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 124804905009178) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 7969849201842958352398) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3154255887) (lf 3473791) (lf 882802288551755824) (lf 3154255887)) (node (lf 34637904994319) (lf 8855392017465150701620) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107586579) (lf 1022424879901212728) (lf 6107586579) (lf 6107586579)) (node (lf 16175145169) (lf 7674674278363839266836) (lf 16175145169) (lf 16175145169))) (node (node (lf 118207768879251) (lf 117656670355510) (lf 7969876249829001691198) (lf 118207768879251)) (node (lf 101716973740197) (lf 15435874382) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 666609714691473420) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 7969786155846221561878) (lf 2089211) (lf 2089211))) (node (node (lf 4228079639) (lf 17046757502) (lf 4228079639) (lf 4228079639)) (node (lf 69823216705591) (lf 1022435872064864268) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 8191020979543525720078) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260709) (lf 1044919782925107226) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204807) (lf 3424613) (lf 8560118002699601379364) (lf 204807)) (node (lf 15637881001) (lf 95665565122606) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 1022425977802244128) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 6493929535256949604372) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 1026915279751708679) (lf 8191291214212866113584) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1035926878395613236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 120952923586620) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 8191246162823429537812) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 12482723847) (lf 8560262135479863541828) (lf 10268893333)) (node (lf 34638441930775) (lf 139652204838996) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048106303450790821912) (lf 7231844329804901122060) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783967) (lf 1044917583901851670) (lf 17114783967) (lf 17114783967))) (node (node (lf 1335331) (lf 1144040757645852679) (lf 1335331) (lf 1335331)) (node (lf 12819243169) (lf 1022424877082640398) (lf 12819243169) (lf 12819243169)) (node (lf 57731139018789) (lf 5903651735997144842254) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 7674584212968361459744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3457387) (lf 792724797909237798) (lf 1384581)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 5436383245) (lf 1022439172210409508) (lf 5436383245) (lf 5436383245)) (node (lf 16175177957) (lf 6789122476433113088020) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 1026916381478387758) (lf 8117450199120411656248) (lf 1204243)) (node (lf 11879702701) (lf 15435874358) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 1022425980218163268) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 8117261029244364079126) (lf 991349) (lf 991349))) (node (node (lf 12550627467) (lf 14228185172) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119897) (lf 14630715482) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765570287955624935450) (lf 7674638245168773726220) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 8560226081394077073430) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044227608580) (lf 8043591158634331406380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 1022424877485293588) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 8117288046444081840142) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8117360113933724549152) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p39540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f328d4d1a90db54ac60fb8c72a55f08e464c52a1a54201ba956c69d0c2d21ae26185a50a2520ae43588a11055218644688608f0722643c1806ea3e701bc8f981f8a557217c45088aea553058c04742cb859608ba3d0c8a50f41224645688910db51e163c2806ea38f21043cbc8a70f2d1e2e3c591c705f94a9e1d88a18a54b282c1d88a1ea54701bc05992a1a5221e02421c84311324a7e3da81d8a53b168c5a9529ba5362d142d58b70a53716b42d88b38a5332cec2db8b66822304443c547e791421f9a94bc70f1127228444986daa52b2264421529390da1fea948c8a70f154a3e0b780f7011d4a361d983b111914a2e07c808ea51302e415652879342269404751f38f761e023c2c7850246220c3cd49d380de47cc42247bd91321ef24e7c9cf13a6023a942c171011d4a0e188830f011d4a06180927f8d420b8a28ac7090e8d143628686e30a2949ae3a085950b2619cc935527d87fa0fd428552638e5a498a41dc8a1107521f6346849d0cc621f424947ff90121ffa93dc2ff05bd49e617f82e2a4ef1fa4436c88d10d9481e33192070ff5480e1df9202a4eb0c6c1de8398916f22dc3fa875524e71b541cc52718d521db2937c39b24db469c454526b8dd61da2934c1830751499e0c19186904f22e441346078b9e181a932c6770dea165a931c13b06dd489e2118602909b2134913526181da03328bcc45d011d0eae3a19175075645e4192832724591ea645287a8a4bf47cc03751758e8619ec140828322e949763da87ef91321fba92dc2590ca521f643e88ad10511fce42b87f2a4b312dc29252578c22194292ac68b0ea521fe43f8662a4571d0c37c8325064e48ac2cc51778e86164c37c83ac91571d0c2ca85930cf645da3bbc7771155494e24e86b0a4a34864923477d8efa22a43a443a98e8609f41e783a8a49f09f433e517d88da45f291cd2391075493637286f90a1d0e963a1827d07aa1a9c1d286ed0ed1212e45c884aa44f15fc2be8659244d492e3a18283030a0eaa924c6970eb1491e3938756909b22dc45d877d0eee22a4426857d248b1b343a352438226051a920c743075148fe1b882e907d915b628181a08ad315a4045856ca47b131426380348a9f04ec1e3821f1e5115262a786eb0a9148ee34c872707921d5291cc8a1117948de3a387d7246b1c8c3488754a467094c12685f6a463175c2ed822e90f71df443d86628fa7198c161887d115a1f4a8bfc663115222e443d48538baa1b948bf91b504a617da3bcc77910a5467e3a183aa895716842d884ab0e8e22a43be884b116e467a255c5b108de1a5c36486cd0ea612ac2bd522f915a2132916c473245711c401a44ab89562132914d20f1179489e3698752a44b17642ed8034a4471c942db8752a44322c4411c88d1045487e35788ab115a221a90ec24b048a415a90dd17b1109486623688bb0eee213445b877d115216843a386cd0af5485e3458754a42b07b411a521384fa0b8a908c5d50d0647523ebd1fb116d1dee3bd87d6a41f2284435520d84ca0bb4161520b8cea19941545183a306198a303c4230c0d48263318851240f223443f5205861a0aa2901c31b07314806136831b073d47fe0b28140a3fb212c8fdc8b911511f5644687d4a3f31f5444688bea3ef08b43528230a3eb015c11686a523690e161c2806f0fe247ce44187848c170fd421a42cf80ae182c167822ea3e3011c05080ba86ab011412681e504290d2e1a586e506a9044645387b2821f044408786faa3df0c7c1d251e98dda1be42a3452b8a5614c437d502da3d240b421f9032a3db47b47fa824b200547b61238249201d47ae8f5903b089a40ca8f5c44f089640e28f4c441089640aa8f3c04302d2023a29fc61108ae14fa8f2c5d70c2619f28f1c1e5042547861a7834b0e2a096432851df869e1c5c2f58418a3b301648ec51dd8baa176420b51db849e093415451d7a3ae40a42229038a04b4094818843d205140962218449204947661fd8432a3af11342249026a3ab1d0c13b867ca3a705c423191cc9faf3f5c7f982391fc53f5e11f82451fad474611d82491fe514fe02b853ea39f09241228fd8a39b015c128808ea397091c1c051c9831e3a028e3c8a70fb114fe1188033086d14ee29f853b0df5471622984aca3871afc25751c180b2115c04751bf8bae1cfc39786faa37b06541a951bb87ba0f9c7fc51b988c21afc32947bb914e1eea8dac24d236946de1ed83e5217946d602b81e5046146ce16591aea363015c1288231003a023a8d7c057049e08ca40bc8a5102d46b639383cb0eb546ae230808ea353224c45087f8a34f22e43fa51a586361c9c1cf91970ea912ae3bb88ba894b129404384aa8c9b19342cc5113a226364c23f9116a30f1d0c8c3518f8b9a1c3c8c751a3863e0d4a2fac5d50be9468609a81a0a33f1a5c23787530da615ea8cdc177073d074609d81d0a3271c2c1da87488fef464c3be88a923361fdc3bb88bb233b1d5c3648748a3370e6c8ccc6cf0e91465e45d9195915a1fda8c9c7f5116e0e6c36a8756a3230c641cc518f83ee17928c6c7430749462e22e8652a313212c3be88a90e8d461e13b83a8a30b1a6413287550cc622ec8c1c8ad10f9460637f8748a2ff0c94118517d896a167c2bd517b917222da8bcc59722ef1be41d551758b2e193626784d10069192e325808d0c99) (ReplayFast.packedGroup 6 0x9dc8c65377863e1bea9b0c71b0dfe4d829bad35f11754dce3838746a6e30294068536f84ee47ba9b6c28126d70a0c91e536984060aa29b3c4b50a294d961fc8414a6c70f3c98a5361a31215ec32c935d8e8e1f5c3a947118e22224a28ac7090b3e14548c4857b11764d729afc7770e8d4d7632c87529067102c38684b309d220cc4178861106e1784291935b8c3e107c30a535984ee060c8cf53478b461d1a24fc0c108d2127c24b52338c2a186c33286a524664d1c11653578986142a9aac7d70e914d4e3528614a6a307a4108534f83060eaa9a6c83511654d2e0c18596a6931a1433e534783ca17da937c3f5086520f693787488db720f436d53458d461cbc22a84630c294d0e351872f0c3a18541298654a683130428540c984fe0324171533f8282153299ec25304594cee44a87392673216444d53378146032a99ac10b02814cce3bb889ca663044c997c16302814cb638086230e754cae13b919ea653097c32953278cea4902992c2e305ca09ec11853238fbe1e02990d3170afd4c7e05180d0a63b1e043ef82faa637188c8ef5319917648bc8be5317a3fa1d3a98ac27d231914563bb8514a6271c4c2fa53118b361d1a987c0a324c14c3605180cca61703e42545309860a0c0c047530789861642982c4e9106a218a981c6ff260316848c492faa5ff03bc06752fd8a5e15c297dc4b70b4211b42bd52f984aa086297bc25d0c9d4bd625a92ef88de15ea96ec30b0612023a96ac03102814ade0898140a44f11b42bf520d8f021f7c17e52018a92151c2668140a3f713242c851df881617828e4c26d073d46ee12e8652a34b03b406748b984ca21da456c3f5086d229e3118738914b1dbc3ba48a18aaa1ce243ec46910f9227e02391de9133014c977464d8e82193244bc3c725a922563949226911f0efc8d2488d8b9e4b72445c681256d220e34091fa8597015c165485380ae214a440c68f241921fe1dd920090f3117c253487583164722433c3e9237517862e685e0824300ec09046038b9e180a0fdc03d03f507f601e81fc83f300f40fc440d807e1032059c039016504f6026813c824b00ec09240c78096031a111c04f0445089602782248443013c1104129807604a20ffc03d03fd089e0278226824f00ec09341238076048a213c051084d10a60288428884b0144212442b80a210aa302c5cf0c092176456885c8f0f22e43c348599172219a41bc8b9106d1f8e45c87e2802f220c00b4811910620423dfc8830f7d1e3e441878e9037220c43a47dd91061f72404c88310351dce44c87728f3322643cc47eb90121faa3e8c8090fa11ebe40487ae907b216441e483590b220d2412c85910491eb642c87ac90ef223443f485f911a222a1f9c8a107e5215e450889e8fc322843f04831914220c240ac8a110bd201e40388149093201c43c481f900e2122407c807103d202e42b8876900b215c40247df90ae1f7a3e3c8570f8d1f0642b87c08ee3229c3b84801914e203a3e5c8a710011dbe452876e8f8722943e146db912e1b6a3c4c8950db51e1e44786da8cc7220433143f390160fca138c7cb04e101be3c4806e8f031e1c037477f8f0201ba3bac77f00dd005e3ba80168ee71dcc00b47718ee2005a979c40b0e1a121c05782af03e617922f1c5cd0bc517962e685e4a5b7016496d52d980a64b628ffc05523fd49860299260a55b175c956528184e64a0290ac05724290b3e12782cea3eb09348fa51f780ae47da919c5d52465182e02c860aa487015492152238d2e488a8f7c74323dd478e12691e28a7f094c29f51b984be46e2116c057045908be02b822e8463015c118423580ae08d221bc059086d10e602c8438886b016421a443380b210ca3b4c73f0ed108ce02b82328427011410945958e8216522c9c7410b250eb63a183ac8b331d042cc45918e8216422cbc7410b2d07c62ed81f08803176420040d180a6034230ec5d70c39050e02a8142828f01540a3414580aa0512067c053019d032e02980ca819b014c06640bb808202ea09bc043026d050602a81408bef17542fb45fb8baa17ea30dc5d70c3518662eb86188c2f175c30b46158bae1852108c045042108660228218842b011410a4217808a085a20bc047082d105602384148837011c20d4419808e106220ec04708390e9e3a183a68bf317542fc45fd8baa17f2012c04500494ace34092b2a4cb1d04932523180ae48c28eec04723b91dbe3b78016a5e3038c0739008a5df032c05292ed814e19f2975c4370bb20ff437d52e98df6047497152e78cf20a0c14086fb25cb132c2668034a5c719e433b80ad24494b8683f90af06c63ce296fc1a70342027405d52dd8d22181296dc3fb08694b6605380cca5af014c02b82e0a5ab1a642de80c5235a47e68fc82c6a5a707dc14a52d180b21522967c27703160ab2966c4c10a21009603b802504293b7e7728dbf091a3b7a965ce43229612348a252c58b9e1a5439592c4a5931c1c963c26d25870f0c96152c5843e1812961c69910594b062d18956a57f087c84752bd8e0e1d228fdc30d04ee0aaa821d0551e3a0d8c82147cf911a1f3a8c8c043008a2fec6398333197122de1369190905b1d248fd88b68feb2234416477d8efa1fd295dc3290df54ae613683bb07314ade18682b0a56b010c02291a2a5670104022830104e60aaa3e6c85f1142)) (q (ReplayFast.packedGroup 6 0x53ec39c55218e724ce4301410f8646043c1a9551f8eaa196c1cc44db8fc2215c449833b09b61cf2a8ec73b10ae2222a8dc73709d15466a1d8754aa2f4d9420a83f50a8d545622e841caa270c5c3c3551188ba105a8a2c4232289543e0bb857ca837208c3e7848528360a52a86c2690731542e30f82e90d5d54260f2822c90df1a2c38d862f10de1d529b5c6f929be4dac8cf550788e2105a0e8c3cb03a15416376834ca9df53bc45f5503841e1a0c154550190ba221aa28d451117953fe2608570a9fb18bc2f054fb90ba2272a7cc4c3026a144aa7bd17b0ea953d6191812b069d53ce15882ad040609e401a54f1898616949d354ef90be1abaa76d17b0ea553ae38583b10e914f6618a8175073d4b9e34193d8a4371d0c973486fa4361ab23f5d2c5043e21bc3f5836ea9d328a42cf8a30a9cf045c08a86faa9cb1a9416f54e3a99e1dd2a70c4e502020492a6fc3250502467aa6ec12129b70e04a6cc7f30f39535e3008222a9ab00ac019841701761c4c10294d38d0617daa68c16304a20e323e4c601044610ac40787c8a99f1f0c11082b30195533601c80e10ee9532e3048434a993183429a8436a98f037401c804d02021e12a4cc25f02e25262a62c06d00d20194a6181d90f661ed43cb8801252a04a409185630e0a004c08381050e3e1e1c206885b0bc5530e036806900ca210c2ae54c188c619442fe86530cfe1942a5fc7150bf91e9e40787a6a97b01440268f74a9771a8c3b442f98f021f7c17c5497a92e1ee2a5cc653296f02242b854b589de1beaa59c0fb095d52c60418570a95f03d425654aba956048aa56c6dd0dd6143aa55c8070f3d52a60b78570a94f110c3c154a58cd619ec15454a387120fb2a0ac25f282952860ab81010a3e04f21c1c1e100c601943e387f30f8208941c1862303f9527e27885010df51e264368788a93b179c20b549b86460e32a4cc3210719525e3e18222a8af03a4a2b54958bde1062a49c5ef082d524608c86faa91f0404091548d83d208521a4c259005e043c1a4948b8bda0852a44c5ef0ca91e46035806700da07e43e0879d0f22521e090800b016551ee0358067001a0044a3d5485a8d607e2a41c537028552063068650a8ff1ef4a3ec78d016551ee0599427024551e60818122a8ef15042195475895e190c20b54738f2e048a2f5c5eb082d51c621a8643095151be035806d03fa51b6094946b8f821e72a34c36303c20892a33c6830cfa0a742fb54658bd6140420c5463813603a40665461a32e0e62a2fc2550429487e90f8746a8bb1c5c09a834f06a6516e12b8212a8b307840fe82250bba17fc3285179808e45e2a2bc09b017551562cf8b7aa8a713242a54e919d563a441478d3ea8a3215c39d544f8b5a4d82a26c717247a1442a25c7871135512606c80d71ff9511e07280db1be9511611d8226a887112c68d4c959a1a32543008d20a883138c091543f8e121d22a1ec6ed0df2152a162c26d058922b622888aca877215c45e543983c207e2a1bc29f042550d66058335190150ce3839236957f2afc3b64897843e225aa18c161028950be07580cea79b06f46fd4abfa79a16fc2c3859b0b4a1d9c9e98abf115e20ec5b68b5b17221c7c25993df160150b6122925ea8571bfc3a54abf957e1d1aa14c4b327bd509e3c7879aa84b11b424354238e361d5aa10c1130285507e18b836aa78309949e0541d82760daaa0dc1f3080617f2a0cc71b27e1505e38b86faa82b118c32a541383ee1c3c2f152478796491aa08c3171125503e1e68756a8170f34a05540d876222daa05c6990eb1502638e8892a80f09cc156540584e60b8aa01c2e903ae0fb2a00c1f706714ffe25a857ca7fb1a9c1ea8768a7f7102c2f253f9841e0d4a9fbc191031a3a0a973c31f25ce47ba9fac13527314fce237869b09311dee351861c858f031423482c70ef6198a9f8c7470fae1d5a9f7c04500860d2a9f6d2e7233d49461e59250a7d712d48c4857ca7d31ccc37d53e78e2a17d29f2c65d0af54f5e38593d6a44f05d491353d5813600d29c5c6a72715489e8c49226a35b1a449ea88bd23592afe3858709157d4f261e793c8a7c71a5c8d653e1841e0d2a9efc13b0aaa1492426d18910994f760af8140a7b70c7c8cf53cda79a171a9ecc20f0bed49de93b8368a7af0ed43a753d58b9e1cac44953d3863e0e9a45cc69b11714f369e68b7ca7a31c5c09a8510a79f0a0c92053cd8b364f345938b9102ee11b437f939b0e8d4f363b3859b172211b437f87471152212c5a0857f0af605d436b83a924822a2c131869b10f54f2e30f8616a79309f48f753c782763d9a9e2c269076649d29e1c8570e794f06062869b05894efe401879902414ef60a39243022a0e9a9ddc78711514ee618d9262a76f02340448572a76b0d8c39e53b383ba023a9d8c67b0559496609d872d24b14ebe23780c50d36125a1cdc31b07354eb60b2814494cf0f1c1de8a66a757094411953a9810e105a9d3c717026a143a9d2c7132747114420b53a18a1e14349cfc713082d4e76260850ea73747f42bf53998e2e0d3a9cbc3e123194e56140918ca7270c7c1a753918e621da2993d3270ed14e3e1f08768a71b05840a0538b87a61da29c4c7970efd4e1e10793858d0617f29c1c0830ae54e061e8936ea6ff09a418c839ca6fb12cc274537b8a2605bc22d8570a6f3) (q (ReplayFast.packedGroup 6 0xcaca62d5611031045e0b194c5022e327c650966320fe08e4825963f0e660512b31c1131f4608dc017822d2cc63fdcb3c81ad2cb7596c70c5663805246dcb2f81132cc63e8aa62c237005e5314865823f2cfd531611b8029193e3284a6294e70e2a1944043846108ba430c85f847d08fe431c6bc81991fee5a0eb3c9655819a3862a62c10b1d56044c7d18115046e008c00d86dd069e0d4c0b181f3298a023cb2a81dd1fed59560b181af2caa150c86454c58c3e3274230846308ba430c86290bf09ca11f423f90c71af20664a628ff6ad03045c01794e72c7e522ab3fc23120fd59f60ab80312cee03fc09187970f6601940ec567b9c3259e60d881ab1e72044c7d1567789aa1394b3ac415217d59ce1fa8451082915ae22d856aace31cdc1f490aeacdf10fc212566d84be023ab35c5a52cd3130c2cb5667890211fc86384fb217d59961f190bcacc7070c70c56619c32597e07580ccacbb4c3470c565b85b242f2b2cd4631c31595e2d285c2acab06a40a28f38aca7117cac256518f660762b27c10b0285593612c91c0ac9710cc86056498986164ab23c45f0ae1529e02894a6ac8b006c011808eac8707a4194564180320084047563f868a0cfc37d5487a522521aa6cc1550662472ca6c8128ac7b117cab2563b87ee105ab1cc45f2c6f14bc219563588c2470ab19c06d051e51ec0fd87bd0f7e1e343cd80b30016048ab18c33f042958be12f8650868f16845bc4341826e0d041a386faac5b054ca3c562b813e028433e56298a665882b13c45f02ca14cc2b55625807607643d987b50f2e1e0c0028122a92b1174a4a555b849a556a3c2c03b0f09588e01d815708961e12b10c1652841587e2608550ac3b0104078808eac37117c25756199002206294ec5a125390b2616482d30cf9585e27287950245585608183330241584e041808b094d5846044808b0c22194ab07c4570c224b6aa44c45d291158362f68354ac171e04b04c7f30701581e3e38224ac0b040c0ab84e32c07048c8e3d1c70ab9580608991feabff090c1af8380abfb08e40f081fcabf7097c12b85f6abf3114493751ab81f646aaafbc2cd045e00ac06555f5807e111c92f55f397e6180460055f18a3e30ca42ec5e310ba21a2af7c0a3244957a633c95e8abdb56fc6378cb9066a2fda5f2c0d717c957ae21d94af2b7157a6157945f0559579e3558c60abcb2fbcaf1c15718c5578636284a4abbf064c0cc8c34abbb0cc40aa8120abb7117ca5955bb8baa175c56a8ad90c4e2b5aadcd5b91a12111468d52afab764abc64055d9866a50e2aebc6c10c9557560ad81531809574e33c85d70bb6476e8ed8230aba31e6c09155cf81d256baae6c04500820abaae5d25f0e6e1fc41c355c981ba571e04a80b2a8bf17542ed945eab8b05ac27f8572ab87039c06c8be495c717542eb873715c5570619a8abcab7f56fc5fd832f17e156fe198833318e556f6644833117e556ee122823f18d556e622684491a0147ce0f091f2ab37566c3bf55b781ba03945de55b58f061dfc3c694878f2e521aacdc79702513026284841a96932d246044b338dd21bd42a38bef18c2317c631959b1666319aad9c3432b0156c6027804b17a156be04d80ca85f31aac17c55adab5a32d411d8c98ab5b092411f8c82ab2b1154aca4b498bae302c6018bf517e61aac600848b0c022d22599c48b0a362ccaad5cbfd09ca33b2571cadf15b2188457155a995ae2b763118adcab0317542ed9580ab4f569c5c1862f1715569e3118627170956962ef8c5cab4720443d255a180a201346114b5181c648325a7c5d50bae2d443118b4eab3f1ba437a85d70bb210d42a6559d8baa176c12c8214ab3731742728c62ab3317542ec84fb0831565e4058780ab2b175c2ec852f086d0be615e82f8ab27116420b559186c6303aabec0432af9563e22c94aeab1b31bc2ef8cbeab1708c416f5589a6460bdaac3c35505bd561607a84a6ab0716f459c558184ae085294cc75125364a6268fcc55189e0ccc5f74d119a22347c28f8c2eaaff093c117557d821a0274912557b8baa175c04580890c9d55e623086c3296555de0c0817d006955d6345871b0ea94b9e38a92e6a4af115c92b49d393a61572ab9c6650cda0b8aab8c44107e21394214855f2adf2024422556d83da0ca2ab5c3552ab655a634185f4a9070594a41556782ca14dc22a856eaacb03e4253525784a6495aab1c3f508311516a7381408a7b14f42a286faaac31e5c090555fa9ce051aaaec2510461556e0f28210aab30b0483f5557842a0d5412c8616aaab1bb437285f507ea48ca9cac3252729554e30e933d0c2955462fe82590be906160c293cea9fb1c04a7e554f9b36419c14790c8aa9b1b141f6554b81d64cdaaa4c5bd14dd48ae37c922aaa8f19ec14082830c99145625a85b10a2955163938754a9db53b444d55438bae1ccca0bc4c1282d550644d873ca62f4bec2d09316aa7f4d543a948958b9e2252a9ec1c91bf116360b081428b0b1be42c2858d22ea0eb2a9dd1fd0b0154e63a391fd25dd4cce3a393330e7154de2df8768a6771a342e78627267554d60b18144aa67216445455319162217c356552f81060502915c59908e648aaa96c4c90a8d4a7e3c1929eaa5712742348492aa5318bc39c5527865e178aa92c8bd10ae1ce2a91c0df05ee02cc94887d8a9f7) (ReplayFast.packedGroup 6 0x32843d281151d5600ec08b802f2ace15bc86085170a7214cc02894e72d0243243ba948b23c2122c40b85ff085558de0698083010e054c08b80ff01de3864025878509aa13942b990c48f4b089c79c8031193e328421d87a521820d2485f84472b4743141a2c5370865089e0188c9f19420d148608457069242fc1138447088a4314861963929c34324b4e949b82de03e4b2242279942327c1a290c1069242fc22b8023044e526c04185ed29c23fdaa4dc01b238252060b78ff70bdb115c01881b52c6e4322113cca1193e0d148608349217e115c755814b009a04e408b80ff0052006c01790c509ca089c2f485ed04225204ad191c102e61e14b2e8199218e11f4a4d565d9af20ab406a82732cb7032c70c55a389ca052c026811701fe034c3c254818296013408b80ff29021e12ab0c08329c3587407c8d7908fe430aa40c457003600c406991c102da3fdc0729471218517b611385ed1d56328464f834521820d2485f814b009a00ec08b802900360cac191820f29c20d3c3cd925f01a6470405d816d1af203747fb42279942327c1a290c1069242fc22b8eab0296013409c803b022e00bc10a832b064653843ca879b0f86497c069948123c20d3c2ff86110dc641fc970811d044e02fcb2e5481805e085422b8031193e3284328860d2c7e1334219544d8052008c00d802f28990d2622b80290046006c0178031292a17bc91e821506461c5ca4086fa868b3aac01887a5068a43141a49399a17e227e22e94928c1f038486143498a3e052c026803b022e00a401783f109ca183ca70832b042a1774206880d1002205c1a4877e8c1f147c026811700521e543cd881724be0d2621280d3018259521a2c7a506923aac0a5804d0076045c0178c9f1942118c30790bf07e255843ba9399102e085444f8323068a47842ff91c70851558609c8023003600bc069808f02e205bc85792e11fee0d7c11680d72cb54e662ee83f108c6052c026803b022e00bc3ba806f102e201c20684d50ae6118c09c808302e242bc970835f046208b485e85ff0c860b642138e19091a12a486147a5888210f4862860f217d0d26755814b009a00ec08b8349218a118c30790bf07e21e94ab0806f100e4e642ee840d09aa15a29ccc02f27320852ab0c0290046006c069808f02de3fdca62c0d72ca91e96231804d022e03fc011801b0a2e04f43d2925f01a6023c0b78ff701ba03946bc949bab0a430a9ccc3231d560d24862860f217e0fc4231814b01fe327c650889f068a47842ff87a7238f145c2b447a7827a1e9c21443458646118c0148023003600bcab083450ca24b949f4489f8646118c6508717069e5a2caa186508c1f118c0178031292a17bc10a83232936227a1a4c14b01fe00bc01894a10f461e5c1a490bf292a17bc26a8215065604921a4d4a10f461e5c0a594c529c217741958214822f00bc11b806d022e3ce4b4d90af0486092c82590cb0c1e115c231845d2182431485f83491d56471c1958373042a1774a624349ad3642bc12590cb0486412c11e907f046e00bc64f8ca10691183eb4d90af0496432c121904b047a41fc11b802f193e32849cc83498692183c1185399ad3642bc11e907f046e00bc9cc8230aae306f470c54c589ca0fc4a5095a308194e66018969b215e090c825824b21964e64a4a90bf1d5608f483f81171e7201a42ff86112182531486291c70a3e0df4ab854c5ad3642bc121904b0496432c9cc823d20fe00bc11b94c50c1e522c08b8f39193e3284b52856f02de3fdcb5486fb02365a9ab54c1171e720464b53c1a91f455a96b4d90af0496432c121904b005e08dc10a85e92916084411e907f022e3ce401480230036327c65092e528e61bec15681191f4606a47fb96a382de5872a62c0312d3642bc121904b0496432c9cc9495217e3aac11e907f022e3ce4036806901fe0cac19191e10bfe184486083f1238e43142b48517298a10a29ccd69b2d460c8c9cc56a38046006c0178029247a3aacb4d90af0496432c121904b047a41fc11b8215291617bc28882312d3642bc121904b0496432c2f790bf0bba008c00d802f005248f426a823d20fe01b464f8ca10bfe184430790c10df60fc408c840d1f46203440388170f3e10a4b16851729523fdab50c02f045951ce01782730459157e2af94731081526e22e8031194205c4b4594652d32526c1a995432d3f17bc328569d836a3fda8e3c51f00da01a4a7084e5238d5a6e08b8f3907d23fdc0d983dd21795a660b8838cac3310a4b0c840cad2f1844118568380525a0ab4ac1b521915a4e308969188ae10d2b47c45d08315a3622b8436ad1705c4b44c4630ae1598601481b3039259847fb5687a186114c219567d842255a410a556182e2118c2b74117846e55848578163022d5836011801b08b24a2aab0c10b1d565584045816502c24314b3e8ff6aac3092c8658237005e08f483f82310c22430401882432096327c650860f29ce583438b9495217e0fc419585ff02163aac036806901fe558486284e5024a1e54b42c8170852598e28b8144aac300c4121904b0496432c64f8ca1046e00bc11e907f0462183ca73960d0e2e525485f84630ade08dc28b9561215e045e08b838caac3042c755806d00d208dc07f802f193e328411e8243049641fc82590cb0462184430785ff2182539c1f8960d0852)))) (q (q (ReplayFast.packedGroup 6 0x207c227855c8f473ce40268179219611ac862844f07e63aac01d811710421e8c7fb94a128e64ecaa50c44f2902013401d811708b2430c072929ea90300c4b3b48218062145c28f90c108a210ca3d1c7a32182114479c804d02f2432c23590c5089e0fcc755811701fe00c441090af02da5204b224821a182114422780ff00621cdcb3b855e8f473ce40268179219611ac862844f07e63aac08b80ff00622084a5087a30f421e5c09184e3218e06646bc94cd2917430c22c96769043522c4108d78a5c3203c03748219e724b840bc841f005e47dc11886150dda1bac410548b805e05e48658f3908d643141f98eab298e08b4a4580e101aa430c70c960d05b205b4a4dd0bd06be42baa45c04d2916113c08b80ff00521e1427190c729365952a63cf3925c341fc9708367236d53162ff86012cfd526e0de818d1f45522e227811701fe00c4043948181a659dc3c2547381ca274a2f5c0db1c3111ae2358ff70bd6430422a8031086614dc29796951e715166089819ca8371aa4252434580620d122f5c46b1fee17ac9d9d0c3005259e4b4d8e188bd70fcc0bc90cb1d5600ec08b846b1fee0394a5387b50bd547863b385c68bd711ac7fb80e507e60762235c3f302f2432c7558023003605bc2f590c323c23ce402693b308b642fcb40844d022e03fc3c284e7218e066423551e182de47848608455097947860bc90cb0bd6430c226816f07e63aac08b80ff0046006c0188051056242fc22d808f01a61e142f6c4d508290ac6158846b88fe35e21f9ceab0292054c0a5815702aa3fdc79c90c5215e0fcc6bc846b217e11fc86185eb88be526a235c1150062327c650845b08d6539ca4f84190e2a0e32235c5390ae10fce7558157218a054c7fb81490046587422d845f217e430c158c47d2cb9089e246965482f33aac0118179044e054c0ab8ff705624312113c179044e412c755802300360fcc862846305623fdc235808f01d259ea235c02305623fdc231811701fe00bc0b281711e7242bc19981210f2a1e6c3ce87c30f7e1fccaff90bd08d608b416c967a88d741fc970945887e73aaca45817900620fcc2f580ff02461e6c3df81170bda430cb1180e51fee0664863846b08ba4782235c1790052066486380bb044e11ac8f0c47d217d17b611381791d56522c01883f30bd600a405d80ff02461e6c3df811708c2591423590bf2bea506c15482730bda17f43d4c6bf0ca917b68f085ed0f51506e23086830d7219528f0c6e50dc60584410c18b02391ea67fb81a101ae4cdc70c45ed805206647fb80d72cb511ae01884170bba179c23545eb822e03fc06980f52c46430a235d04b022e0a1c15481fb28e6078483f43f389aa59d20bcceab291635e48f0817908d643140ab87a901fe045c01885eb0bda0fcc3c284412c951ea608b80ff0876118430787848bdb145c6bc91e101fe3aac0bc846b218a055c09187950f421b9437186dd0bd6591409f8f39023a04f42a6802f261a5a5c70c92e12cf205b47fb45eb81fe055c091879b2916045c01880d32bea17ac85f446ba916045c07f8023003600c42319465217e11ac79c814b0bda023c2b880d30f0a10f422290c1218614bca7045ed8296045c0b794811fee430421e94c688d7118ca45811701fe008c00d8165011e034c2358785087a430425ec5370ae111ae00d84630046059404781532ac23fda0bcceab193e32840bc814b02ae055479c90c5215e5314a7341799af205e406983f381aa386401480cc82f335e48f080ff1d56048c3cd878f0f2a1ea43d0948b044e412c01d81170052008c00d802f0062327464f8ca10f0a10ec2f685532c46111c22090bf2182105420b923d0a1e179c2cd968b29ce1bec79c81191f465a5c04a907f01660784144801708d61214a0d88210ff60fcc25c84bd027a49d40bc45ed9d5635e48f0948b01fe045c3c2843b006243142f690bf082a599c27d90c32936069a2f6c43b0062327c650843d088a430486194c92936539c7fb85ed1e715a7621d85dd080e105c85f569b81de0332b45c60d08694786755803109aa4784862967589ca42fcb1bc45d0829478626a822720963aac23191e11e72044c0b28fa30ade0d242998ff7035e4322a4ac7f3070d47860a58463007603fc1a48ff701ba47840908333215e05c42b951e1809a118c08b80310f36497c2b99481218210f4b3a434982de15ca158c4632d450a9e153866d0561089e75582271e7247847fb834902c200c426a9495217e139486287a588c615ca1a4ceab044e3ce4b1b948b23c23fdc0b087a5022e03fc011801b06921e1485f80d3011e1184861968181c211f46bc965d8332431ab1bcc9f1942055c0aa90c5215e5a04a62c5392d15522e01796368693089c79c91e11fee05843d28eab022e03fc0118c9f19420d248bc90c101a64e660288784a3c300c49cc8eab044e3ce40a987a5022e03fc0148023003600bca4591e1218611840478165218a1394b1b94c50f0958de028804f21825a5c83f51e1a9161e941138f391d560394ab390c502ca118c8f0556781ca054c08b80ff005213943c2804b2ca9522e75582271e72044c7d181530f4a045c07f8031010e020c06996372186478486284e50f0a01440d790c128ee43228f0ceab044e3ce40a987a5022e03fc8f084d50f0a15c40288537218147861138f39193e) (ReplayFast.packedGroup 6 0x164023843b183a306c7ab844b089a3d647af94c92ce6105c26a8503293e1774731810f023218246a7809d05ae00d2304cc1d1eae112c7ac83f5087611347af94c9183659cca4f810f0232140c73184170bce177426a94731e3a0164023806b00ce0b5cb1980351e7202ac05180a904ba4a3c6e7867d1e1606e43048f5d0a5e22b2087cf5708963d64b3984fb1eb6043c2408d4e821f51cc78e8f5708963d642268f5f2ce6135460e83f50876532460d949f082e17742818e6305ae179ca328059008e043c01a94cb2c550b5e0ef949928de0ccc7a3410f80d6398c77a810302461e6c3df843b29923c7460e8c1b005e00a40879493010a097416b94a50175524eb4c96971e8e3c9c19995fc85af398c035806d0876307460d808504a6097c12e8f271e8e3ce40f08333024a1e543ce87c32c120d747a894931b9e532c33e82d70195524e036843b057a088c2ff8434a9170c8401a5485851e1e42a39c3f5087651cca428f56a8e70fd421d9493291651caa48c5f1082d522ea45948face6140c27d843b094e03e40d3548b8876522cac28f56a9170fd421d9485889a524c7af54818066084aa39cf59089e3d7a9d2c0ef094d4df6a56850f0a1a4e942a6528b82c24a2a9bbc74326ed4cee99591d5236f05fc0bd9224913303b444c50c18b464df2242c469090942fe229843485cb021ca5842dd85ca19d416e507f8b9e1a2443d4fa384e60bfcab982ac9af31a9c1e9827d07d60b8a0e8c5bb03a11eb645888610bc910662ec85d50831074e3d681d2994303ac986488f899216fc2c841d1a48e07443d6c7ad11811e8e1f586c6897b1ca42aa933a85631bfca9f422784da223a09fc69d0c29045e0a5948e802b00541588f39027e0224b314015822e43141588f3902163aac09f808d006259dc08b90c5002a430411391b705623ce40858eab01fe580a215c67f0bed045e00a81172181089e1588f39027e023401882272196113cad1422780620ac479c91b702163aac09f80ff04a6096412f907f209642bc1998117218a1e8c092879b0f7e5a74afe411785623ce409f8089011a12f200ac2b11e7204fc044808d0062327c6508015088210f422190c5217e432ca3285710a72539a00ac2b11e72042c75591b7027e35e483f824d2096094485781131f4658540428029044e0ac479c810b1d56045c8db879b0f3a1fcc3df8795102e04fc6bc907f04a242bc126904b0666094c865842b084a00540fe93b38c460e1a6bcc13f010a00a46bc9654a7330a1c10b4d79827e02140148d79044f089c861813f010a02342534d7985623ce40898fa300a246dc0858eab0076045c07f8d79002a109440c88170f2e1dd406d90c3024613543d190c52c4e07148644d7980a246dc1588f3902163aac01d81131f4604fc08b939908561804865825904be412c85783331af2497c3cd96149af346dc1588f3902163aac09f8085022e03fc01480d51af202ec090828729094e661588f3902263e8c04c8051236e042c755803b027e023407f803110321e5c3b883f1217e105426a8122a36f0ac479c810b1d56044c7d1813f01120214046802902ae43142b88533219203340e28e189043046ca48481f81aa35e23d1c13f011a5202158c2b11fee5984b32446b853a19f21f9c48b2cdd0ac609f80852d0505e601f844524bd04fe09f810d02163e8c79c817903523fda0fac455011d05e609f816702f259140868fa302163ce4075957082f304fc0858f39010e04347d18029037a595209fc11701fe008c00d8eab02f2432c1f9846b218a113c3d1813f103e05840fa90c301f2583404790bf08a613949cc90c083eb1e8c40f816108d6431475582b109ca42fc0fa80510096430470c845101d659120faceab08d64314158803103ea021cb3b41f59d5603fc01487a302263e8c40f846b218a0ac427290bf09c6431c1f981792196113c08b813f0076497c3cd812106561dfc94887750f860584011801b005e023c0cc84511af2430404a80b3050e0844825833303ea42bc8db81c31c32032c15994d729a241fa158c7a3103e058409f8179219611ac862844f07e63aac08b80ff0046006c3c280510096430470c80eb011e114415890be903f04fc3d18179219611ac862844f07e63aac08b8ff7103e42fc2729624903f044c7d1844f022e03fc40f878500a206bc86090c90a8257e240fc44f0076045ca4084512182183e028929e8bd71164ac2413f8f4611ac8628eab006204fc27284e3217e431c2f58ff701ca522a2f5c1612c1a0664307413f81a61e8c011801b027e023c0b08ff701ae03749d9413f82f2432c23590c5089e0fcc75580ff027e430c0728ff702461e7c40f96710ac504fe045813f218205e4865846b218a113c1f98eab01fe00bc22c90bf07e2585c40b85eb298a10a22f5d6630f4504fe06987a308d64314755802928e6208409f964508a6430c06685eaa8e713542729673217d183e3078d7890430fcc75580ff0246034c3d18179219611ac862844f07e6008c00d879f103e208485f8451011e058c85787370ac520860698179219611ac862844f1d5600c44108ff72ace5a1a410c7a301a60584a3996448f4705e4865846b218a113c1f98eab022e03fc0188f39009a1e8c85f84e50f0a208428b851f218210cca39c4532186038406d93b3acb235e2410c1230f3e)) (q (ReplayFast.packedGroup 6 0x540435756b187ee19f2b57c68f0d5d5ab60d380f325bd5aae1038034ad530fdc20a56a78e3e155439e56a58c3e07cc2fb569f80b210c401a485990b22212b4ed30d05b95a5e0b28142ad2b189c5cc5109a2123b0c27290fead1712d42c05687ace617d422b9680a2ef45dc33d8594a4c30b7c93082e6ad0747a48ff8550ad03554432985f4a6731c7434486270c0a4ce439d567f8bee462c2fe44bd8e0612f2b3dd54724560eb2b3cc5fd2aa20842b3bc4570ca959d6136831b043e59c61b482c30faa1fa2a82c6dd2a094da613a9368aa171a9416f950b0c2d599e30f86aeaccb4c7c06880a5233d598ea9a814502be0d3ab30c65b0ea9597638385e2a45b1be4191922d0b31596eb2c95770b26165426884730069596626784710b214e6e23685a127364dcab2ac03500b25272b25c03307fa5272b1cc20303e1261e2eb8987244958ce18f932aac6318bc430885f29fa11f4356562788e211ccabb803502560682b12c34b294a0a9c0c78596ac2f1d2493ad26d24e9585634082770551583631794512ae9582612f8654a9df1a2caba862f29dd49de10f92772c07188c96255ff87621c2c18c92bd2bef568ca39c8a90cb651caafac2730d0219f2923c7490fae491aaf4d1930fae502aab8c70f0c5e55ba0e9c6990b7a03140e9875aa64311b42d09320aa3b5474357485d8c422174ab855d9a87655d2ae9c3b504ca0bb48c992d30fa222d2ad1d3550ea95666a75926d281955c631092c4aa1b0c641d7950caadf0ddc390873a858f1a6c16353ed82a658922afc74327d90d060ab855e82d305a41a055678cce574aa6ec15529b91f2622187c8a8eb1164a3a54678baa519a9efc72d27bd4bae02c92eaa1831c2486042b18e360ac2a60c25f298152e623194b88fd71cac3f554298e5a50a2a4ec6a3293955163459544aac7058c1c647a982aa1ea2945c055251555860aa9614aa7f08e4aec550981da57daa70c15302452afe2d48abea65b1c7499653e782ca4f9a7aac2591ea9182612c8608a9af05bcb23544d825e5132a68c2572c61532e0af964ea9130964a4454c984be5a62a63c2532d2d50e611c9438a8ef199caf448958d262252a24c45328ed50de12a9436a88f036ca2453e381ce511a446c5bd27c51c8e391888c8597093c16554c5849a5422a5dc4512ac552c622d9598a9431cbca5d53878e2a4e1a8fac1e523e9182e228860aa3c701148f1549d8e5e554aa4cc1b1036a38aaa49d3752a89522e191948aa91f055cb0154858602501a9d7c5b3275d51ee3ff88b50e9551ce8d38398a8e359cc30a546fa58a2d62942c25b250951b620b802d0175519612a8210a883097432a53e78a72050a9bec8910fca0da28e1c7130bf53d5622e969e884b146c212956f0ab9109628d848b08493d4e399861a818f08449f38212801f003c0634d4f84fe0b6c97648ad81de4c32304c5ef0429162e0818157288113e634086c6823303b499b410f821e3d4c2228f570876129c0878f53087a3d542238f59087613e408c8e6302d615c42978f5d088a162c7ab44f989f23bd40878f53088e3d6421e8f55087615cc2b4808302de14bc9be8f0a8233043c7a9843d1eaa111c7ac84491ebe11147ab843b0232011412c86090ae2470429788ac8c13043c7a980830c11046626a81191e391e46a3d87908233043c7a984491ebe11147ab81192af23ce208cc1191a9e043c7a9806b00ce101cb1947a9866604a208cc10f1ea611147ab80f5089204647af41118222076227cc7a9021e3d4c22284f91ead1ea60878f530c1311247af84451eae046621d91c2821f043c7aa843f08863d5c7af86bf021e3d5421f8f57023203e421d84ae8bdb4d0c32541198bda04640878f5508823d642b6c4fb0ad917b60878f5508863d7c21f8f5708823d64035806d023213542818e630bda3c74304825f04a609747a38f271e720ccc0f094851a9e0274306828728da50e2304c11909aa043c7aa84411eb2140c73185ed1e3a110c7af843f1eae1ea42ee86bf021e3d5421f8f5700d6019c21d958f296618246a747a9821e3d542218f5f087e3d5c21d87a8a4df009c20b51ab85fa3d6e3ee87b68bdb043c7aa84431ebe10fc7ab843b0bde09643d44119821e3d5421f8f5708823d6421d9383094d043e21d83f50bda10eca39810f02323d7c2278f59291e03d4a32460d81ea02ea08cc1190c1a3bd260ec25d235518361fa843b082e043ca3884f981f203bc78581ab1b9d04661fa8059008e10ec60e8c1b0232398c0868f5b1eb2113c7af94cb293a59cc27c860d006a02ae05580a90cf918361fa843b082e59cc3898f59089e3d7ca4e94cb183a306c015860d0df607bc33e926f08ea163c2a54f5b87ea140c20a411982323d7c2278f591eb6043ca39843b28cb0fd4b398417095e10ae389842aa6fb3d740dc930d1b9d3d6e1fa810f2c7222b67ae858b81f203bc78582d78372373a08cc119023e0b5c2c58c1d08760fd4a658c1b293a19f40238059015200d414081ef2ce6105c389860d0df6130c0c3460d88765a2a2c5c10f07ea10ec055967324de523c23a84c10b164df216bc1191a9e043ca398f1d07ea01ac033843b183a306cb3984170bba1c4c410860d05ae1826b198f3885af1b0c8dd4119821e51cc1fa843b013a03d405d9673082e1a0c38994710bed043ea398f1d07ea) (q (ReplayFast.packedGroup 6 0xc6c0bb9108afa7189c301544b8e364952969c7030966512a3e6c2ed28261f34969482f86320cf2274c787105e226c27457d1879a1d52be7c3c52a190cb6317871b0e0622fc45e97cf10c2215c2f1832d0e755c265b4970917055f3e31785cd0e361c0c45f88bd10c2215c26c8892af9b127459d56b588160bb4b5a57cba34e216abe4d5370ce6223abe3c1b91c5d5f1634d846910f541fe237907eaf8728f41da8ad2af831d54bdfc8bb0eee4d1abdec0170f6d5eee33a82acaf7316a434c82b0af6f19fc2fa57b58d2e2ce2bd9c69705615ec60c084730b315ebe58c97ad8d2e16f43a957ab8d020ab2bc0c2ff055a518ca025281861a1a0494082732f014d862da9360a2fb1d1c454884b22fa2d12961c3b304d24b0abd4cb81158a1c6cafbc3c507620c64afb94eaa3f347e43aa48b988d222e445857a7959e2d0451c8a8b076a031455f8e34af4b021c9a157a389aa4a72bd0c5a90a455e7e3178b828a471c7c2aa84b31076215c291935b11415e76560978f14fd5e6e5678a8b078222da91fc6272df648fc357543f876650fa45bc3b1116d5e662e194a0af2f5c5c4575795878242f297ac7030e8e22bc454885710965bec5bd92f5167d5e4e0d081a7013a061abc8cb21150a5e3c5625509849e5422b9dc8a910965ceabc7c3c12b315e360c3819caf171a8c33e57898dc217548f1834caf0f246c569922b2f0b168cbb7578383d21beab91d46305c1546e4578831116221843818af52e462bf4259951aaf03518c156577faa2a107422c86c6aefb2b3cbbdc49d15695de639886faaeef16f49f8577584d2585abb9d41914795c8e3818af52e461d1a75ec04700863af2bb8c5cf0d2645fab1bd6ab2c6d5dbe2d493f0aedb13242df8598aed719ec2cb5769808a010c1a9576789aa15a45168a231472155424e9146aecb13542b49119222e15545b69763893a2ce2bb0c6a72a6f1cc4a9b44ed86e2102c381881510624fec8ef81f30e6e0d2c08f84ecaebf3fe479d81b11c355d7637687688e971c0c562874b15f15d6eb8288ae8abf1ccc2af47d38b9e1a5410f87d2a8e3190ca3885f4aeb31a643aa55838b76560aba8c6992ea15d5e34595a2a9ef53dc45457558ff222f4a8f5753aea616f42da8b3aaea72e042d98b44aea31a5c53748b7a8f622da2d8c5b116315d3e5908b2b0e365d362da9366abeb1a84afa574b88b615caba4c54b0a92132c21a524f8e7e1a9c92757478c4e2b32ba2c18327a512f658f8b19097a2c92ba1c5910dd61da2ba0c4db115d5cfe8c4917cae7b190c363572595822ad456684b30aaa1c7c2dc9724ae772c848be8b18add70c7cb9954259152212c45788311162208c25a90fd081605d4b759424ae7339047b481b1203d4b9638a873125c95cdeb4f9552ae6b21b4302573387aa4c52a89c7212a255cc63518614a8971c7ca2588a0ae5f16a4a5056ab808e01142fe52e58baa4b92b1bd6ab2c6d4b969bb831f0996157cb1b817f040e4b92b96ca2d1ea628da982c70308164c14b78572ba4a62c62b94c2a703360d2ab93c73720355c962118522ae4722bc42b96a6aa37477c205951aae43515c0ce56f984364ab2a04c5cf281113a645096f909d114f602c92e50a7a0472b8fd6730be95c76916971b8cee1beab8cc6fb245b0c84916564fa9161bea098c1312c9d5c5e38484b30e515c560f993faae270104021819eae23167c9ff568b8b3e5a2aa0ec72d28395be630f84030be956aead58cf489d75be4275570f88d221da83fc69b10ed0e56425859f2dca11bc1ca907eae1b168c24e9148a29f15548a744d98e721364a7e570b80ae016430e56bf8d125afab84c62711415c1e046822e8e975c14457874aa5eb16cc97a56e5896a5b92b82c721062e136ab81c1832c65181634486270e3a1812b80d30d05c554b6398952cadff1a8c3979638adfb040c09056fb8c4e1c7439d47298b9e1ca295dc03100664aea242c49d09095be608f80af03395bde2398471291600d4101834cadeb132437d54258b3a5092450c70311415a9e38196a6ade71a34b7656f1881653f2450c71f11415bbe6c5847d1b115bb624e86acaa0353f4a8086acadd713ac057811f03495ba625a8177221243f2b3bc6172cee1872394c729112558e69c396b104ea59ccaa942c38faa217c16186af2797086c9e55209864258e2368c4b50d1e09b487e92090da21b6488456e78d461cbc30b56b7a61a0b9a884c84f10aa224c3ff865f073d136e38184daa1fb1674b5b4ebda1fa3af488456e588de1602904c59d08da4822820d0411c06072c78c563984ea58e2b71c2732d63175434193872d625b6ab70c04500820a9ab6fd4a10c955b7610d8616ac6f52fcb1b85f6adb74e1cb1b92e6adb300c40c356d79042061a9fcc71527f15b56153818f06953636881847f1b1950463909410ada759cc2fc56d1818a16cc71556cf81e602ea904d2092d6d0d0e0c78343054d5b366fc8f0b03964062b65c3f708e943f688484e309ce43f2b64cdff1e2a072c81e42d7ad8e0b5c7ae56c7836a06c471b56c5a9325b1275ecebd09c23b02b62d00d1e12072c6fb5499a9323d340dc8dccad87396c74681cb1b61494e3469252a2fb16cc8be56c18372372a99cc21f26715afe31386aead7b0f54b5dc27d24815ae6aa3922b233d5ade25a846d0b015ad631794fd2d67) (ReplayFast.packedGroup 6 0x5dc245cd7510ea51d2e38197be89bb04c43b68703263613744dd89bf17022e249a781830b9a166c8c383a90e8e28f45a288b9151d137609886f90e421c0c26e818326b649041d4859b0cf65d442cc85a926b91376098831f062a1c843818b79158a17341bb874b16f6188c99688a3113a21843bb88910bc213743a3474b96f21734098831f158a1bb49ca84d50d3a555c94e874b076a28c49efc30d2c294d6e0c1976b24814c6e9ca8721262a46341d386750506060c0bd8b8113322de454283cb0d321d5445f886d2c062dec399973689d3155438184e8a5a70bfcbf4529386ee4ce2679d6f119e5465ebee8b7aa2a709ccbc0513f89924fa2679cb8526362e2a656c3bf063616442cb85a902ea465c3ab483983ee415a1cbc4d50ad22b045668acb072e1554311951522a520de25a84b316cd1b6626a85690b9a33cc2aa8b688cb35c7c30c439789aa15a45608acb0aaa102c89f4395893a2c621bcc5bb28510d5e23486ad26b6124a098c70302620d5c1bc83970cb22be42cf876b16021d1c454884b0db22bfc1ca8aec8cb304c41de83568af722bc454889310964f921cbc379077a5b9457c43798e060e5c1bc83bd15ea1c7cbaa4379872e1c0c1bc8af5160a4d1c25ec8a922f6488c576437989aa0e5c2b483bf16e21db41df83bb151e0c1c38193470d52155425983bf137a26e41dd831b0e421c0c45888af0f9e20ec42b88932d4e22842e6865f195a0d7c1bd837906ee187c5c4852715a64b9c33f84430e2a28f498e85f70766037c0f98296872f1c0c25e97612a6e5f243b586870d46166c1cb8b0114ba2bfc3138747243e22c415d9734872f0eec5458a890e8e22c4457886d10ae0e5a25ec3bd078a2c121abc1310cb20d5c5908ae50e425f942bd43578e7e2b94390870309aa4a4c2b48b1f096615543b58b27097a175ca50872f0b5204ec9ef8839106e226cb5388a106ee0d5c3178aad11222c8c61487152abd4a4ebb095372f921dac53286a30b362c9c59286270e8e54cc96248b787962b9232ccb2b15ca0f2c0984397adf60d74302435b90fe4a4c96241318cb22b94390870309aa0e5c2b48b1f09661554679835b0ed62c9c25e8131155a0ddca89954082632c7c2aa84d50ad22b9438194a10d461cbc2d48523115e04ec3a38f670b3650c4921813103410d6e26a83970ad2196458f8ae516560d6c58c4525880643021adc55509661c842db9223117a20ec42b88b706b614921cbc659072e1c0c91b876b2a6e5f2459386870d462c642cd8b250e8e189c24e9530a47f0ed4ad1523796562b94390870316321a5cbe0489784ca225a26bc4d711251b5634594928cb30e5c91f970d0e421b5438184d50b4619642b48747115e22a48bd88b716e25ed43aa48b78e065f8232cd23f0eda1b54b8692370d3a5f9c39087410e06135496986810e8e22c44548861104645ec8d388b70eaa547c32c86972ea20ec455a82732dc64bcc59e48b7ae1a1c8491f876d0e061b54bf392370d3a4b4c26a874711521ccc3a092812eee2a3c2e688b7171258e45695777968a2a3cb8bc26d2f894b4e51e8747115245ec3aa8697144548de2d18703246e2e3c3909777167d48de38197e70b46173c9699281246e2d14547826d058f087c16352d3947a48dc51b523fae1a1b543b587410e061354bf385a32e2e48fca5086a30e5e16a42df84a525a61d1c45888af10c2148cbb296f107622da456096e32c714b4e26a85692faa2db291fd7e70b465c5c3908703247e33dc9698b6b0e8e5fae25993baa5a71c0cbd086270d121d1c969921f116222bc174886110da215cb7892c52ade5c2453f8ac12fd309cca8157a196da1d1c2598729115d48fe26497612a6e16fcbe486730d0e16640ba818d0e8e22c445788a910be215c8d3887f151248fc54557178e0628e43a388b1115e21b4b8b8a37294216a42df97a0ae2f189cb8b92c5145a5d844f657a189aa15a4bea8a2cae1b1c0ca968b050e365fa2a96c7030ed62c042d18747116222bc43688572e1a2bfc38e952c8dab0c6c36a87032f422c14bf4c5a30e8e22a48bd87550d2e2bb2bd0c31b0daa1c0cbaac76b1602168c3a388b1115e21b442b952d15fe5c36a5086a30e5e16fcbd08af4aa5b1c0c31386891142180c39c8af5083e154c2df952c99ef13542b485cf19e615545b54397872e5c343b6972f19ee5cbc390870316422e04bf38a312f462b141bb83b12eaa332cb8257a38d020c3426a929d0e8e22c44548861104645ec3aa86590d322a14139950325e62de2b97c31b2e9d5c361cb876b2fca33dcb86457b896a1c0c2cf8747115e22a4449940910961974592972f0af533de39097a3096a1c0c26a8747115e33dc449575b99965d6ab86cb7d09aa2cec2d384a52e191366381862f09b133de2d38cf6afcf09a41d9943f24da0e62a7dc62f29f653f2bf2c70306362c84b9dc59f2e761d1a1cbcaf915ca0e5cb72cb050e36543e28a8aec872f12d42cf87030ed62c043a388af1152212c36c8aff072e502236cc4b5294216a4a87439795da1b64425846f0d1a5b941cb887a86b70d6cb5357e384d25c3abf0c4b30aaa33cc449531b8e064c6a8cbd197073d5f7eb008550afbb087c30251a98cc219748d4919aafb7224c4578746afb3464cbebd51311515f5618d855509661c8438183bd27be33cc36d5109877a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c144578a351126175438a8c290ec2557a32ec131077221a41bc852307a61c0c50c8a65164e0bb434785a3268e487c458861f0c4e1f5432e88810faf1a8c39796dc86f31c8409883b90fae0c6cbf38a2d06f228e23ebc721163e2c9c1bcc3790b7648e492a457b82620ee42bd88690e0613242be83d30b7e4d1c45888a910c221b48d387d7278a23644f68a3910fe5f74b7881750cba28d48a7940d1401453e9168715237d1f5e38193471162217c50c8a65164e0bb4b95457d82620ee439087030a464d1c3eb857c99e74d1c3eb88b890d31dac679830d0d0221a4098870307ae09cc15481f3229e0c6c91b934715a622bc1bb83b124f31f8419c52378e421c0cafb9347115245ecbd68ab4a29f04c41dc923699e71c84098870307724d1c454917b19e615f6bd6857c9d7b28648c98aac90d31d04098870310d23af43b5830d0d0213541eb93470d4209ccb7188b105522e2443097149d7b21a409883b919e71dac291cb2b0a4628f2434c7410e4204c438184d50ea20f5c18386a10b4621a413996e30d020aa43a381f3116222a4430917b111a4fec59e486987724fc42de857c8cbb2c942918a368afb2c642918a228af7258446d852386365f9a0c2d69f0c3904c60c2813115f21c0c2cf973f15d904c609881852a5904c60c28b050e3604c4a878af8826306140989745154a251c4a18183230e0ea49208a0f14ba551c1da97b889d32b3456797dd149d0e5e3539278830b148c1cb8131030a4de4376876b0dca4dbc8c3939509aa13a4a5093fd0ed21994343931f0cba15ec90592cf094a0fb41b894d125ea5a1c5be8a8b16820f1c2d992ca8af7197438182e907ce15ec97a921f06ee5d1a2bdcb7d159e2a2c5a083772da113a6098818526de0e5c9bc86ed0ed6148c2bd9395064e461c0ba817f0afa19742d486f90dca13542e184e90d065a1c43496cb0ec64842434d6810bea022c231933e89d31c0c3a388af1152215c42593ff09d120ce22c84ac826f01d409b465d8e06167ca2a8ac5150a4a4c5be457d8d4652742e184d52e6e14bc03f807d12320e341bb85a71d7915ee0988185230e05fc291839726f21dac1938277272a1a9c17f82df05c6518c2bd91b5054d15ee35382ff05c65b842e19781261a5a7c34197a48a4704c49338184858f0f1c2e782c6830b04c42be865d248219d41cb83a70dda1da42d48315030a135494e87210e061d1c29184b50af5148e291857d82620e5c0c284d5253a169c8a783a5075216a40ba87030e8e22bc454884b2e222b1451883770afa0ed436b97048cbb05d49f4914f072e1c0c29184b50b3e4d7c434883319e61d1c45788a910965c44b4585a90cba5284a0897dd159933ce5678a392fb20ed41e38cca906712d43818a4f13da464cbec88a90cba212cb454523830a453c5628a31150a0ddc8c983b5078e5d6a274cac516fa55c45bc4185a7d2453c0989395072e1c843818183075249041d3866d0cea19ec37283150df254dc2cb859b094a0614b3c95f9293a4d1c27488af078e20ecbb39765076a5c920c2c3970262060c1d386ed0752061492086750ed203442d486f90cf6165c2cd953727d2453c38187472f4e22c4457886110ae148c67997088a47215c3908523106655c45b4514f82621c0c26a831f23de5d149e9866d02ea4f94bb4935b253a453c9968746a29f04c41cb974509aa4a742d393c913362a149728569229d4d6e098974527a64fa4098817527921c0c9ad8b7d28e22a129f5d1a30712084a9f4c76b072d453e5b383c7229d4f9609891ef0cea4f241cb870309aa1b7438a876b0ed216a49f493e5253a4faca38c68f14625ad45bc53e5a7ca2a129f4cb7d27cb167c9f5535d81060c4a98dd6732fbe545a2bec3b527ae337cbeb4397a6ba0e5c98d859f096a1c84098870309aa4e542be8ad306ee0c5c9dd8b89268e22bc42b94092d4e2e3c5b8876d278f1ccc3a553bb8b9a4eec9b9457d8b3e12d42ba93d302ea1d1c454884b2ea615f29aec39702621c0c1d4817526b74d1c996d1fd21f94c6e1cb8cf78e425d3241bc68b0d2e2d023a5c6430d3a19fcaa9874b2559196633f86430cb11d2ea6296d28db315cc2a644dd8c3e1cccb7c43978262135426e8569072e1d2c5c08b670aaa1b6456283772d4e226c8bd922316751d2e3b6867f02621354ba28183230e49041d383a90cea19ec37283150dda1be42cc935b0b5251c42cd874b15a628f45b88b8f2f2e464a3a5c6e52d560c5409891870e421c0c3a5837709d20f2445c8cf7263513a653f8a890966173c274474b949e0f24bc3439789aa15a40988703072e2e045bc8b67106e17342aa86d9158a0ddca89889b2d4d1b665b393c927a62a1492183c9278d0e5e09887032e8a060c8c39241074e0ea433a867b0dda1be42cc935b0b52166c1cb8b8915a628f49968b70872f1c84381874b072e0ddc36c8703150e29fc4f6932d8b9a12ccbec4397872e0f24527474b8e421c0c41983770e961b661e488b90db24c6ebb988bd076a5c123a5ca870e9629fa419cac115961d2e2aa883289bb04c43b687210e06135426e867f0e962e049a388a922f622e4542827d26c60c1c35082df0dca1bb4a38885291730f24bac474b8eda19fc09887210e061354264818324820e9c1d482630cea19ec37286ed28e216642d4874b11722d145c7934708d2) (ReplayFast.packedGroup 6 0x1b4437f85798b424fc43a3857d0af222a48bd91a7115513ae27584868da304c497983bf0e420c6c97a85cd0e0204dc5a98a292bfe1d04186868115764c1445f88bd11762184449877709621d1c2cd92e514fa09cc15481f30bc6188c5ac85d72bea1b441f19280a60b1d5434b8b36a5cb09b4972846719594bd60988b56a5e70ecc67b52e58d3209b443b52d78e020c6c1bb81f72a1a0ebc93c87f8a5271c14ab7528984d221da8c2c46d230949de3809528a497116c2895239a5ba4a2291bc08f071a02e410782a6a4074c643ad51978806144a09bc13716b545f613982a8a27f05d42d285968843108445250eb84e61a8418082dea18b152c399860a99ef1c8467b50b3a712049267bc6ff09d92256313889499e70784a4b81fc89db0efc3a484ed2b4530a613982e0971f0214041838c96d30a64150867c915759841cf48a18d3a18623c4c5cf0f124b12113c699044d1b46335867b2b9a19cc17f94a525ae080cb13452385da4f02098c13702620ee438188a107a60f443b58a5d15ca2c042918af902ee1b42291c1370e0604c41dc88a107a629741e88ae50ed62c04acc8aa507c21354291856915ea15544558a0f0b464a4ca8d934691570ecc17690c48a4704dc09883b907a22b941e98a5d0ed62c04acc8aa504da1d8439f894712861c0c2649347116222a443091a72de22bf42ea87150a464f6437d48a1826e2c1438d8703160a4d1c454917b2f5a2bb2434c377283d20de33f86598e2a58da32bd673293915ee25a865689db22a432d91a7240513a62eb913e89bb223451143798e4220dc3aa4137826e0de409883d10e0613742cf917c89bb33dc09bc13106f20f441dc870309aa04dc26e929d17021b545be44dd82620de41e783d10e420ee438184dd151e2e4c9a3868f116222bc43087f510da1f9c41d88572de25f745c48b8f09d22b4c1bb83172ade1cf4b53836906d6187c2a98b71043604e426487331ea6152c5a2841f0b5254aa274c5d5137626fc0c18743063e4f6c38a9547227e16a4a148b7089bb0de409883cf07a21c841dc870309d213742cd86d489bb060cbc288aa826f0de409883cf07a21c8438183dd07c6137409b8b8119e62a1209bc72102620ee438184d50306537c09b8b89151e4d1c45888af0fce215c2768ad306ee0c5c1b496a7043e2dc49e38b8e89db2a3c0c184d5063e4f6c38a82630cea0d34a628659171e173c34a970f168904de26a81370b361c8409883b90e062da4aa493f0826f060cb8983ab026e068c01080732c6602ea26ec13107c60f841ee8379079e0f4439087030bba21a42bd872102620ee438188a1151e168c9a384ed277622c44578377096621843f3927716e2477c1b484dd171d22860c1872102620ee438184d509da0cac09b859b1142467c5b488fd11f65dbc915413783065c4c0d083ab004604da276c1830e4204c41dc870309da0c7c48c978690d3177409883e307c20f741bc83cf07a21c843818315062e13b42bdc57b170113b62ee870309aa060c9ac924b233e19b433a977f10d2166c4508ad3147a4dcc20588b1115e218427693fb21660a3487548a183061c8409883b90e0622845b4d3751171228647e88fb2ede551a434c1832e26068c1d58073017520c608a81468a4f0ec45274525a8f60e6226cc3b328f64f121bcc37911420c6c098872107721c0cb74437990d2228418d81310a4e0f4c1bc83b90e0613545be97e714625e4494e874709b22da44578b67270e20c42aa852489b32df4398813107a62a1439f87210e0613543b2929d09b21d1c5bc88b12c7221b48cb48a186f22c84381973a90d31dac29346578b3e15f2326c2572415149e293876c8afb5f6c32b94f70e8d15ee26a85a7253a1d1c454917b11722a14a128a868a4f04c41dc83792e5e15f439087032e9e149cb748b808a4f1c84293975326cd149e09883b90e065e8cbd445238e821d9c3b0971889d32e4c6798a8a86f321a43a0872102621c0c26a83790a460f4c2bd831b0c9a30a45b492932f3a1554259831b0e4204c41dc8703246e04ec9a388b1115e21b43f3883b10ae13a4931852724722282949d2e7041e5b6c9c3845d0066133c1fa949d265246ec8a7d7292c492da6390914f02620ee43818b69268e12cc2aa813b115e1f9c41d885724c6149c45097092473086c20f861f0e5e186a8a7c5a309b130a626a8b6d0966168cbd0979b27762e2cb7f8b848c9b1c0c26a84c90e6216fcbd88c29229e19343819237149e4d1c13688a9094a2ad4bbe80d1018a48e291bc70306ee0ec4a759617115e197cb82464d89924b9cb6d938708ba007c013803308e24c6c326514f8e06453c1369237268e22a425280d1167a031424e923997c65f1291bc68f04da16fc264831b0e42173426c859b111e164c23381750cc61ffc43f44d98e061d1c9dd88b1115e218442b84d8a29f1c0c543934725565bc2614c74109aa2a2c2d193472f3622c445488611046469c43f81752eda19ac233867b0ce64bccb588b848cbb18bca80457b8262148c1e9837910d21d0439083b90e0613545328b27268e22c4457886110da1f9c42b96f12fba2c8c59286a30e5e58e45568377062e55bc9e583688a4721a43b6437982620ee443487410e421c0c26a857b0ad20de429183d30cba0c6cbf389ed145a28e4259855502765e3c50085a3268e)) (q (ReplayFast.packedGroup 6 0x4faa32cc4730cb112163cc877300be0482138c485026209c21c8c04f23e50a2620486350bc109c6138871705121dac5ad428985121c5c58e8a7b090a1aa438a82710b9a49dc59b84a50d1a12742348b15251258c44448887145222c440a918304e64af4a7e839109060f4c1cb94631b3949de38b84850e2a4dcc458885f162a2cda53dc7170e2a121453d927710aa29f293bc717166d29ee1448a7aa3bf12dc0bb85828f5f1ebc2c14b35a4da4af242ac5cd2e2e221458a46938e3e108c3498b3485130a24aa082708513215413896eb0e2e0f449b78a7d0e2e2d6c38b8a29090a1c5438b86fd253a0a2242ac76b04e11ebe42a87af03a92c56346960a90471a74aa947538d025212243cb1523bd09c6138871716be04c424242898c5e1a3c176921e84e31214098875283c71c6c93b4097904621842e6840b08d25c3c8ef870d090e078c1448637012e07e43de8270a183102c9a3934d218149deaec9276966b188ca904b15a5564d1a575d17b24751d4e3a98717166a1d4c2d484850e2e16f457581372a662c52b1bcb1d026e2bbab05c62f2dd92cd62da85bd166950ee14b80df05294f6e14196cf03454d2e0c1976b27b51d4e24281310ea549ce0ac81d924ba0e023a9c753090a04dc38b8aee8ea71d4c53dc717163929b617a82f32c151d4e53687530dca4d6438b929c8ea71c5c51493c9090a1c542e687170dc629ec2cd8a7d0e361a641328753117e21dc233934a94f7168438b93c90e2a173453d940b04ca22fc6568b3494db121438d87150e2e1bf49b993f111520f348bd97ad279229b227cc71b289650ec93b4489861a13e4445849b015e1222242c48524e62e52b13c3b309d949ce9398661960622345a142898cc20a22939c8bb0eee1c5c3acd34716b9196e3ac87570cb649ca242c76b0909589645f940aac2f102c8b052898b9a0ecc94488b12579585613496038766585a242c4850e2e2d72910c5af25f5121638a86fd17222d0c2d1840b0e8e48842424715ac061c545c356038e2a04c438b8b56abff1a64be855f788ae55c612c8654a3fb53141049676a1fb43f48fe9346aadf54b491d555785660f5aaa4c3d12e89551e1e891ef0cea1da2aa0d7450ece54ce37286e30306467c33d8598aa5b22ec3bb93468c0b1814a998746aa5753141a55529829e582aa8fc0eb0195514638d945128950a261448486aa370f4cbb05517861a5eaaa8ad31d048e092439d55138a16065c288550f81565b5aa13d427022d540ea31931f034554060148142a9ef044ca71c0a3030d53463b585c6a92f16f4924549384964a7aa3dc4612cd916b62d69300a3e708e48f9547188b6011c02980ed250951be19383aca167055c08190b2884b1104212545591621d1aa14c8af0e91509609a871706a549e693c88aea83f16bc980540d81c2588a9ffc1350e2e4e4a950d2a12b914fee42f87faa7d3166c28953e582021e129f0c2730602540a679c23919e54f6637b978889bb19fc26e470d8e1a4fea9a3c709268d477e38691dea797118c99453c783d25342903c04f29c545f617f917c8843054c3c240c384da481c95c40c188d212743468497092603040618420a78319b417353838e5e5cc29b3c1eb04694d7e313862315ad0e7e1de839ea6b7190c2fc533f810e4e0a996c20529494c6e1dd8a56a63319ac2fe51e98e7e1cc437d855123d24c460b28544a5730c6c95c530584da0e6297ad2ab0e8d4bce09a93e0a5cb0fd420b52378e2655a220ac4590829453e3a8876c99ef0a44a914cad8d2e5c3a5edc13525ce083c9c3834b08ba0e241c592dd246d22e62e3915489bb1a74b9e43798b4a592209bc75124e20efc390831b0dfe137409b857916f904de67b84dd026e0ec456781350e2e4bcc51c86ff077e1c8426185a529e2144c2a98379080622fc45e886110ae1cf439c83710c3e0d2c97381f30bca2e1226ec6ff077e1c8418d857919ee0ec437f8137077e1d44390838f09ba0c3434096e117b62b144cd88b904e65fa415482ad0412080c05c80b7247a32b42cd975327e132b609a8717274e144c22d808f082e076c0189792917304d438b899b061a5b8454288b9044e32b445d817503ba076c3bb87470b36069405b914f0412080c047923d24964e9a8a7c3e9069532b645c8227117605d43bb931103412f6e09b84dd061a1a043a084c30b4a2f6c350827305520ab405c9463195a0b8438b813529e25fa48da851308b6541c2eb95f4995b09cc350868128c60b848da83550c861c4c2fa84f90826129a5edc13719ee0ec42d284c30dfe0efc3a88721071e0f5c5ed8717026a53c428985530806116cba88755117e22f443088570e7a1ce41b8861f229e0fb497381f3041207740ed85e5250d2f6e1c7875107ae130c1df8a4f0d3209b445c8cad117e2ad423980c501a22f6cb8744dd99ee0ec497986ff026e1c8451888db11b2280426185a50e2e04d4a7885130aa6116c26e88bf117a218442b87390e7a187c1b8834b069e07cc190965b25ca07740ed94a9011e145c297820d049a5cb43118a34a5cb130c38b85a5026a144c20188d911b60684abb84110bca28d2940c0c502763742455d5fb07191b4637d8821065115f620b8512826f15f41df8721026204dc67b92f3076228a455d830d260a4b9cbf488bf0c3e190c53e886d28dd15f61df87210636) (q (ReplayFast.packedGroup 6 0x2a32145c273247109ae56880c1165254343ff88b502470304a758b28818326dc4d9826b1476030409183a929be2a3458183ab172a0f441d3831f07de2b4430383b505150eae1358a3b02460ea45468b0307562e3444b8b4288cf097c1c643ab82462c0c39383a9151a1a641358a3b04ca537c4db89b30d222e1c2e68661117e22f443088770fce119c1d58ad104e20c7c2af919f16de19d425f86412aa6186437585ba8c8309c4a62822d04a20d322ddc123160604ec18f919f050609c41358b8729be03044db89b30c3e148c1a6837106d61b3c2f0840308021c5401a452384b2084a25fc12316060eac568831f136626dc138855f16de04ec2dd8661117a20ec3938751083e14a425b8b7f0b925ae21d5c1230cc222fc3ea8861117a09ac51d8691170e17345818727136e26cc18b870f2826224c30f84bf0a461ccc5b784b709662dfc5ae85a50755148e09183a9151a03041358a3b255a148a25fc691170e1c3c1358a3b02460ea45468661117e21840fb85e5282611245818317117a1f9c3ea85ff0e4e537c06089b51362086c11684bf11020dbc1b48237017e19040a795968d23048c581872707522a341358a3b018226dc4d98661117e22f43ea883b0d222b44138831f0abe2dbcb3185bb0276148c091831f233e0a0c33a866d136626dc138855f16de537c1d486430bee17d4a6292ad0c321bac20f83f50a5200d4259811d025e2d72348c66111761ddc13591931475148e5c885231685181ea6f83a724821b9437683270cda19d414196792aa60fd401a44bf82462c0c39383a9151a1a641358a3b04ca030410d91f889730c9414083ac8247048c0c18b7e86eb38bc80881b11ea10a2e5c68235257d048e1ba8b9507a215d4060826b0b4205ec0bf81230c0e062c0c980bb28ae407c0418e41036205047b4412386ea2e541e885a1272a26cc4db817b02fe05d4060826b1476048c88d83b515a20c7c25c90fd16b9048e1358a3b01620dd45ca83d10aea16849ca89b3136e05fc2368175018206340c885a709aa48f409183b5051609c45684123a0223b240a981d90f661e5c094812327ae12fca9d428b84d628ec06083b505160a44568831f2dd646fc5468b030fa62e32303c3d1272a03041358a3b136e26cc6cf8d930b4e0ed491e8ad104e20c7cb7591bf151a08d45818b8d043e35c21bac5b506e912e609a8271006a48f4a2e83ff8822144a1f7cb87272a03041358a3b15a2085c1da81f720c10dd6060921924922d0a060c0c115a24f241ff40c187de2d0c3b5869107722c0c1e38a8d0d4e0304173926101464902060cb9116060f1c546870b04d628ec1da821b0daa1bb49fe85a9018216fc5bf83a904cf05d499040c184d628ec3769193115e20ec3f388b110be21b43fa93fd0b520c5c3468b6f0e5a04ec303836d171a0dcc1ba80c1083e4e0c30f96ec818309ac51d89b5136214a436b84b909760304133887c8dab0ee48c6869184fa0ffe54683c716050fbe5ca826f87962c0a135c3ff15a22c0c18b870b24062e1c3418277136e26cc1358b9507961c9c13783cf151a0fbc5c6821f0d222dfc9ac8183269e5ae4429859b0b521b54a078b91117a22ec1868b430fce1ddc15680c506d21d3c0cd9463066236ca348c7270d210fbe13783cf151a2c0c1358b950e4e0fbc9ac8b7f0d2316d494443ef84de0f3c581826b172a0f2c1ff8ad10e16480c5c389b713661bb419283ef16fe4d3c2cd85a50daa1d2c5c843ef96062e545a1888d117e1fd454680c50b7a4fcc20f88230ed909be581826b24062e1c34189b713664de48c39395064e05fc01a826f2aaa190c3b6426f972a461c0c18b7f0b6a26dc4d9939502fe4de419380350dca1c9c1e583ff15a20c5c3859203170e1a0c5c688530d2246b43ad84b5117e2d7443684110bea187c9628a8d21d61db2135c3ff15a22c0c18b870b24062e1c3418277136e26cc4da89b107a24de48c39395064e05fc0c1876b006a2dfc5c883ef24562e3442985cf0e561a2491c8a8d078e087c847927b032606340c882ad1ae23fa475082e901ba0cc40a9967126fa0764137826b097e5ef293dd18703062dfc2d0909aa4731a9c93d522b87a24e5434182770d464844bc083fb2939480e91c8b7f030648e45bf8b0324062e541e5872707fe2b443878277136e26cc8cf922b075616a42cd93f0a4732c0c9018b950e4e16d491c83cf151a4a2690c940ea473480c5ca85b504ee49040ba939aa40709dc1e8924102ea060c5bf939b0b0316cc5a143ff863e0ffc9ac8b7e87ff0ffc5c8936f077258cc0ba827108da480c3338683170e168438393731152212c2c084b1096e4ddc5b7873116061b545ca52038aea58cc0ba89b71366480c87e8b5d2c6605fc0bd831f04e209dc9ff813506a6080c1048035247a144c9d3840f02e248e40475203a6de58cc13b85a727fe064c1ec82ac8d3f027401a43ffa6de0ffc1e88b9487ff1a7c4db868113665c0c5bf936f077258cc0ba831f0e8605fc0bd933b244a16d45a18b7f08da09c434b84752d960ffc37d87190eb6480c45d8b5d245e04d49f4857e8d3f1a0418f869f0d3a1a845c68a8d16864d642e396652ea603141869369160608d410f8e14a4ef1c9c5814d9d8e825bd258ac31b160529eead194730e911dce1de8b028e2f09c4022804306a11c5613894f50256) (ReplayFast.packedGroup 6 0x2bce5b1821f15e548a62eb825f0baa1944914808b08c60e3437a93d110494a263e88296a4f7504cbe5950ca4ef118c931c25d090d49762ea85db118148e65dc84811a0148b6629828d18b148ae91592a4a40b19e43339204a4570ed41d98ab0a45317542eb825f245124ce33786770dee199c55889332676282a914c45d0ca1486e2ea85d9083548664838909236d480e5d48c53051e313a476c8ed11d646da8fcc2ad042546b66068bcb036230d28bfc0b7055d453e2318486a28b093c918513f810e021424350fd996231f41478bc0a1d7090c1238c6ca0cb100c288457f88de15fa80fc24701c60bf27f4c5d70bb214dc21b4db398d6177c64649b58a0626d26cfc3b525612d965b1862316c936768db919e9ae756946274d71832a06249714c1f99020cbc6754b958dee1c5c33c85d50cce176c370834d29ea148c91280b705592dbe2ea85d716dd2e4637b86e1069d2e3601e8243253d2e1e2d08b80936f176c2ec89b696ff1a3c3448a9c96df2b6c3108ae096bb4bd42f04b4381c649ca594cd0b19fe11fc5dd4b1582b64a7a581c31907620ce2575cbf509ca3292546c08100f21ba437a86f70dde1b840cb818d25d128ee2eb85d92d2126c62eb89b0936f55dc93249b588b610624d8c9b10c5e18845ce49b18baa175cb4a8b9a9183095410948b398d2579c62948a798fa177c68248978dea17542ec86e108b6143c20d488d98ba2ee462180dd02a64a82440c2ad10fb53d405b922490c731dc68a85df19fd214e08995ee907b0cc41999064904b209406047cd84ca1f3241ac461090d20b61389769243520960988b5e9047117c2b947fd826203023e9c4b7289d1e4e37f86272a621d1a3bed1711caa12348b647798e6213243a5477380ea01e42b885730e6213043a5475b8e3a229a3acc6a30e5e5c2a3aac0452c990d1622a834529051d3e6b98d8b04a208b23a5c05500b2154238ac31706ee136a388c6ed2d0513a602c84c90e821bec27485d9244a020421a41d3879a074a386c36304491b6608593dc83eb01640fa46d582821b62367c0eb0d232e3c1f64661aeda19cca9b465982c65082007c06f0f06203c3c9800f084d16661d982690786162634c86408b0316843a3449988de1262267c3bd277112ce0659337279d0eae0d58e42844f48d491487228247114c21b40c181822ca41138ad10ee6048a113c3ab160626cc4db848916fe05f40c0922502ea09c411380c116521dac5c884b3099216fc39891e91b3a4e2c1908a8d2d3e09b443f868f171a2d0c3fd85cf2e1d12ce113876b07562c0c5b7813b24862e440608b29077a089c5a184a50b7212747be87671ec90eae4d989b709122dfc113826f16de0eac26184cf16ba168c25943ab844e0eac3b3875f136626dc2448b7f04de2dbc138874101822ca42c080310bb211c437d85971606051c18a85a5077a1cb409d8c1f16ba1c24bf593468b0312245bf822707561d7c4d989b704de2dbc27585970b361694259cb0316ba12cc38480c116520c6c1de872d2fce4eec51d96db170d13ae13887410cee11ccb2743ab936626dc2448b7f044e09bc5b780c116520eac37587610e5e16645c68b0308e20ef45a184390b7245121d5c9b3136e12245bf922d04e218645a1848916fe26cc4db822704de2dbc2618b5d0b4616042ca93471152469c26784b1245a030459483ab08d213ac5c396db14764f1458144eb8b461c241388835104a12fc20581f309d6065c1a9458189122dfc2618b5d099e26dc2c4858116862e1c20d85b92c2d18663a0971b0b3109be1388741099216fc398971d2ed9048e113832b024609bc1e98a8c8b03133c26884c30cd6196225ac4b50e2115fe2d9857e8af317348bf92bc8abf1df41ce44898b4211b41d5877901822ca40bb85810afd121e2eb85d50ca109be0609599165109ae92e81d8844f2e540608b2904d60ec41d98ad114762c0c11392d30abe2a3457588a8844f09ac5c3848716ba030459483b115a204d45c38707172a18645c88b030e4e0c6c1d98a3b04de09c42bc8b7f0e82130ca7885a50a26116c8ee963b2bea44fc1138a8c890f18645c8826b01822ca41d98a3b061a0eac41285a30816121c25f861f03e6482c24444bfa68e4aac386426b972a09bc5ca826b0c322e445ca80c11652190425f88a922f649dc3aa44bf81822ca41348a3b04da2a34a7584be8c8320b432086cf28c119063aa86c9105918665ca85bb8d52453a2afc9b713662f6c3ac43ab81822ca446083ab17222c0c2af8b95077e55122afc5bb16fe0304594855f076628ec1d88ad1116626dc4d993470b422d749b98bdb170d16ee2dd80c11652157c1d88ad1116626dc4d9934716ba169413894f1026a130c1a9834b0a260c841c5845b2cb616fc2b845bb81822ca42af83b115a209c41d98a3b1166218c0f9820f170e1c1c9b985e50b36100c9a385a116ba53e45bf455f8b762a342af8a3b1166030459492bd29d62e1c9698ad08b771ff40608b2925722c0a2afc7fd0abe030459482690ee60e622afc0c1162a2ca225fcad127c24af45c343ef8b421d3a1d5c76b172a2304330426b8d2e2d0a091c12301821dcc594412381822ca456883b10e1609ac18c81232b3220f44578a8d0fce1a9c58183ab16fe54dc9318b6e875703040bb8b2884d72b440608b29043609ac51d828b2b32)))) (q (q (ReplayFast.packedGroup 6 0x47bc34a85db046a328c64293e1152e2a744ed8aa11265276e2eb89530bb608d46518c8525562e524e6cca30dee1b841a64953824a0ee4651866f0cf21bdc2eb86e112a60b7c8da834c93630a3ca914953824a0ee465182ff12a523b650f85d5165e328c2ed821711da2ac24a9c66f0cf21bdc37093d9069a497416f493399920d7464c4695926626c4574869516220c34508925d0766254a34ac9331362175c58789cd14c21a542ea8b0b05d2328c37b86e10c421abc4448887102a1ddcb2e92bd03e60d345b149cd9266328c37b86e105fe284492e89b1069a2d8c4a9c5d51616328c37b86e1069a276a499c5d7161e17545858b130c4624cc4a98cb5024a0ee4337867905be326415d8a60926746d449941258baa04942eb8b13139a575c4a9c953126717545858ca30cf21bdc33386e11265276e9588aa892a7254c6518b952b3927362eb8125161e1754585862312a2254c6518cfd19920f841f18ceb196a31a412380e31b3a2ba41d8927292670aa41a68a111b3e2aa2498c5d70bb6093c118492d93b63152484c12900a2110c9c44881981e06f45e647db8086176c2ec80a3021a00d2316c0952a451896134852486e7175c2ed8253046104963168881121233346518cb9126604941b991911b390dce6518373197224cc4978d9c86e71bdc65c85d70dc20d341a791b513bd049665186f70dc2273460d81250db20d3a092c3e1193e049406c80df17b2518c5da4125994632e41b989cd18360f8464f82470baa2b6c3838ab1024a1f6cbba82f6824b328c65c83e1193e091c36c8bfb02aa24c449685d50fde1e643128783070e33ac21d8131090e049404480ff028118964968adb0c4a1e0a4e6c373194632e437b85d50bae176c370804d06c6053c6448231046a0b648d991b5046e094c5ec8c9f069a33ac06c892d15b62dbc312931c86e7328c65c89330bae176c1b989cd191208c411a82d9236646d40448bd9193e31ccaf69335183606f461f957d176a0a3c0499522939b328c65c832b0baa176c1b18c1b139a0504044815f042a56fa4e6c32b194632e42ea85d70bb6176408595bf2b3a0854675808d0c0210d466a493380aa015c4e64909921218b433786790cce175c4f3947713ca0bfc49982a893cb19e437b8a570762279453549e78cf21bdc915936313cb48648cf4909910218b465186f70dc20d3448489e18bb617543708ca30dee0d344f28213011a148c92e89e70bae1b8465186f7069a46d41a787170cde19e42ec8d9d29ea29ac91282e105be028c36c843513c2282c0d483e32771282e6098c330c02308a4f3cca30dc21bdc1a689e503e60d3c2ea83b3147e04d425f8a2a93cb1b8465186f7069a07cc33c866713a221f415649e1987230341b18c3a90fb1bdc38b86e110f927462ea85d705d20bfc1868a97153e4eec5bf89d09213175c8da866f0cf217542ed807700a6242410982ff05c1276eac88c5093a35accb2e48818bae18b454e8ca30dee1b844408cb913a2276c1a793d913bf1b644e649db8bae29142ea8b990bb6085c9588ae093a3175c33786790cce0bfc15482ad126746d4b9148818bae1bdc9b18b2513ba278465186790cce1b841d983b1148a2b8417f888091db07dc637462d8c5a175c2ed82b3046a274410f8c8b07c22cac6448c830cf21bdc8cf893313b62eb414888ec93b732246518c850dee17542ed86e113b6063c1a7821714160a3463549338dee19e48cf8ca3190a199c14395cd055a276c37b8679233e328c3708933031e4e4a4edc18f2b79274631685d713c227746ce8b24939b306c1b18c88936319e437b93968c5b18b41c785d70bb60acc11a821f136118b6316831b0bae176c15982350baa2e64acc8ae113a2273459a9304939b175c4e68af302622e724e8c5d713c2328c64c8c8b07c22e524e6cca30bae0ec491449b187ae322a316c5d70bb60acc11a8ca30baa26c45b08c851916092c1f083e31906314464480e302b2276c31689e51736279c3128c948c5b188c31689cd13a232524edc9b10baa175c4ed89df17322e7431a8c95876648325b0c2b31946175c10f8c9502622d84acc922995c204d45c84ca3a57e0f749f493cf24520eec6518c8aa45348a433783e70cf24afc1ee82df0baa175c54e8a971543188c55053cfa4521bdc33c83dd231a17542eb8b2f164a188c5984ca3a7d21bdc33c83dd231a19bc1f392bf05be175c9ee93e1199a0f742eb866f07ce19e495f82df0dee46349ee93e927c2328c15e8bdd043e4f3c33383b3148a573c15653e9a45217542eb8b0b161e188c58953e187764f3a9eed2290cde0f9c33c92bf07ba0b7c2ea85d7153a2a5c3118c94a79f2c9410f8a6aa4531bdc33c83dd231a19bc1f392bf05be48a464c8ceb196a33f415d8a6b14c20e4c1b38c4d278b4cc461953bb8baa175c54e8a9f0c422a5a64acb9d1626087c5504563992a158c4208797024a57cc605533ba676342a9dcd31b18bd4df69be844f089a345a9bed4431a414dbe22184411a414d362ea85d92b254cee68d860119254c6e628860118d11eb638387ad26e54bd6224844f1a054b1663a95fd19194afe2eb85db2ab94ab62eb85d908692d965dc8bbf09ca2e8a5b0c5d50bae2d945b052ab92a6278410f8908a54b35cc6344aeb95d632ba6cec6790dee3672950d31b15612d8e55483b115d1) (q (ReplayFast.packedGroup 6 0x1eec5dc828f03f1279e02a83db197e055408f89e118ea0cccab08121188603fc429807d0281279607380e5194a0fac62e45cb851234043df85cb119b039c06d8a97194a2f7c64688c9849e1fbe16692308b970a2468082fb07b632fc0aa803b24be014467f85cb08aa115c6818d090f0f1cdc06045cb80760a2468082fb07b632fc0aa925f00a24ab467f42fb8876112c21f89e51a050a261ed85cb0512310c08183db197e1fbc0aa803b0bb21674090879b0fba1e1c62e88c9194a038c0d781a90356341c6108bdf28924bfc07780cd19fe0acc014805105f605048ff925f0d5255ec9b748c987b6047c4f082891886040c65f81550b3a04843ce87f30f361efc3f785d7070e277c4988d09258a1b143178adc8f0f0fac65288c918ea0a24621810307b632fc0aa859d02421e743f9879b0f7e1fbc3c388cd051a3342466c5d50bae280c5029439119a32341b98d088f0f23243c348cd87b632fc0aa93b291930a24621810307b632fc0aa859d02421e743f9811f0baa27841aa8ca5191a472c1ae83e319d91c0e04a80df016516761ed888d197d0a261ed8cbf111a0a2462e83db023e1bd437b85db0bb21b844f38bb90e0631d41a88cd128ee0a4c46688c9031a55dc682851313fe16744fd470393ce0f6c08f86790baa199c2ed89e10e060ab410b49e78512062c62e42898512035c535488d866233423f7c5d50bae08dc12582471a12329436184610c9d0a261ed8cbf02aa0a240ec47878cf2199c154470387b6172e08f8b9085130f6c65f85cb0f6a0a2463a878706561c0a3c3c3db197e047c4f08ca5048e055401d85d50bae176c2ec959d042a342404694a7147d1c0e1ed8cbf023e172c1448c7513c2329412387b50fde1ecc3cb8155007604840948387070200140808107020a1c843818783184222442ad89e7113a1ce2144c7b50fde1ecc3dd879702aa00ec12183330f5204841c38381000a004408381050e421c0c3c181fd0f0e216c14443db911a29841ed8c5d07ba33b40db8a6a87b729146528a61111a0f6c948818b19a22ee414880df0166024c535c8ad17bd291653083db0f2e17542ed8a451772010404e943718ea334419a818b18ba054c09080ff0202489402a8c20948b0f6c9488a4514d62f7c04980b3050e497454f8c7494d7291453583db154231d41f28c5d02a6521c54fc29319a1291606e8a4494d70cacac08a6a953b0b4499b4a61953a31741ed9291188629845dc8a9f07ca329254fc0df153e571a54ecc4302a62bca530cc4314c22a746528ae115e7334408183db0f2e048419583352b0231d2570c16d111a03d402083db0f76055c0a58d031842117c8e6928b191a095c63a8cd1051a54fa54ec88d0082040c1ed879704b62a7409081570296340c610845f25152a762ed85d5286e29ae63a833519a1298662e8c4328c606ac5ef488d87b61eec01d92bf191a013c54b8a6b194a08ec5708c5d02a62a7415982bd17be573c5798ae1257e32345358ca50476013c530803b17722a7c4464af394d6329495f8c8d0076013c1ed87bb152e08ec5708c5d02a62a7415e8bdf05664c7a54ecd01153a298498e4ae194d632941ed87bb257e323454b9291023e1bd43708ae11772062c0cc8d050a26499494e4ae1815e2a7cae38c43247206346824a9f8baa176c143828f28b631d2535c3db0f764afc6468a97252229ac5ef8ae11772024c059828724ba2a7c63a4ae18bb61754a1b8c75257e32341ed87bb0f2e334419a953f050e5b3c04e8c43020604840a98a4494d70f6c3dd92bf191a2a5c5508a6a95b70cd40904aa180a6096c1ed92910baa176c0229581042650dc19582871772521cae3814b1886214c6104a6b87b61eec95f8c8d18ea29ac5dc8a9f99a20a4ca9f4a6ba8ae29ac6684a979a0217542ed80e701b603846528bdf177250dca2b8cd118ea29ae143953e94c310ec53543dba57e0f6a522c3e518b928fe21a8cfe87b732341ed8c2102962984027803b147e021c069877f14d603bc07c8a4494d717542eb8a96947f0f6c610866f0cf20f9c5358bdf147e33b416f81bf266e310a535c1c9147e33b21edca6b19da0f6c1ec8ca487b729ac6768a9f01c60f6a54fcc8d047629ac6768c8d009e00ec2ea85d7153e1dfc21d89e72c5e342254fc15307b70f6c62e4a97ac5e56e2535cc8d14d632343ec83e7194a08ec54b8d0101ce0bec54ec5d50bae1aa4355864b1a112a5e64683e7194a08ec027803b0bae46e468489e7153a1dfc0718a96953b054c54bc3e918b929ae15d83e71949298611d823f194a277c6844a3f947e0f6c522cbdf0362317251fc3db18ba06a49868c429457013c11f877e93cf10ec97a844313cb3fa467f49e18dee1b841a7945e93bf17542eb95d693b710ec93195b893a308f41b18220939b307c664495381ae038c5e949338cf2199c8bf48ed808635c2440c62301811a5644081a903562f22092c1250d2a273449983b90cf2199c1de83c714d6254c47682ff055123b60928933139a1a541de8ab111da0ddc59849cd824a0ee433c86f72319254e33786790bae46d4a2f82de9267254c2eb85db046a049434a893306ba0d7c6098055139a2a744f08c88939b1a541e38124926727340f98679024a0ee48f785d70bb6254c11a8ca30d2a32149f0893313a24972499c9530baa175c33c81250772) (ReplayFast.packedGroup 6 0x2fbc61a95c70f1a067c3c194b12bc51fbe5f785d50bb21fbc0ab8a7118c51fbe02985d90bb6011c04d803501fe2fbc6308c690f46313c12287ef01ce314c4648c5103c22a84090879b0f7e07e4143945695430f9c68f4a9f98b6313c4648c5103c203fc04d80e917de303c1b394cf18b21e5456d47ef8fde014c2ec85db008e026c01a80ff17de31a4630844d0f46313c12285d5083613543c247ef8baa176402893a318bd1e8e54f8a210f46315463489b50fdd2a7e63487a318aa52c43f7c78718c51e8e634934d18c211342ea85db0bb2095cac095b304260cac5f7803b14ea318c0ab8a210f4650dc20d841718a6135422895df01ce092462f805121651e8e01d8287089a19e43338ba9055a0384a438a2b0fde314221bc25f23cd041606680cf01220acc3b585c72ea62f0c63f89b11965004e08f8013020a047c21b841908b2175c30585d90baa5a3c535808d017a047c361866f0cce0fa43d185d50bae176c5c882152bda2916add8881159910de08f80bd148a1b0c37a85d50bb21b8453a850f031a066420b808d07d610dc06a80db177910de2ed85d50cce19e415682130bae182c1188437091a311c6498cab19b22ef404c8a9784760a4415e9522886f012c5dd8d0d1802323c63b843719aa00e42258157066a0a4c8f94a758baa1764538c45b082d29ae68d848d1a2929169a6811e944b0ecc964472986c65372082c5d70c16317c24681048027047c2eb80130e52182c62f4729823e17542ec9593023e298405e86c30e52066451047ad944a0ecc58d4729817a279c600843701b6012c02385d50bb22eec0498417144201e4046845b1a1a055c0c692e3188a367407f841b09aa51e4522879b050e1e3c05944378bae182c6854013823e004c21b81048d87065c4b8443794c24d3420f866f017a19e42eb83e319de10dc498933b19260b9c1608a72886f33bc68d80bd0cde19e42ea86670bae1b1c65582e3057e29c4539862114e9109e26a841a87bf052c9f2410783860f7c5db40ad8baa175c05641058baa1764ac98c60815b1b0c97b4013823e486c056811f083e29842ea85d70bb6176420b808d002604145a34013823e10dc0568c650a122fbc26a94b114c231a463180db0096004a082c2312771004e0ab803b087e1c1c9b987ad115e0914b11806f0026041c082880f084e1ca4b374a618baa1764a8840ad815a047a502cd1d0a3e30b2056c677017a036c02580470cf21bdc2ea86670bb617643708a0512e252c40c68197015a467c20d841700f2023422e803501fe2914a3b8a610559291626a86f70baa175c2ed821328ba29ac5228c7b2c4608c49574a45948a337467582452c4529ae5d18bfb17e20a4c51f8a138762284a530c3e5069d28160cc8a60886f107c05e811f0b3628144b8843694c306545104a45866a28fe55583b313f1288637a85d50bb21b8420d841708b6143a4b8c5d50bb2106c20b8079112e23b609688ec886f30d421b8481175110de02385db0bb225c4abb85a1086d25c62ea85d700f201dc02b89710ca24ee221bcc590d3e303c4b491b7162e0ecc1d881c914422acc21b8c5a940b02f42cd86f50bb2175420d86e1082e116c2878079140a04b44768c58940b166c37a867702ea165c33c86f7233e168458b813507622aca4f3c5d70c1527963838b5c8a3734444f2851b0a3a308a4f2cd0d0a4230aa466c16128411a7e02a81130d3d0a2622a8fe8823f047c5ff86d9119a0a244ff86f50dc230844f289e71a0a142c94e49ff8dd21bd42e5c05500b21532144c5cb00ae323403b80790512565467f85d7135218042438d088b972334144853318422794682811f17fe27fc09685650b9631740ca88ed274a48e22e5c8cd051214cc2e549ff919a0a242998c2113ce279494e8d048b3b167406048cd823e2ffca658c2113ca27fc9328189119927fe2e182888b97172c61049e5823e27945ff49e7823e2ffc02189b713cb065c466c5cb18b9223602993d490fb1b14a5947db82d6591a2e5c11f17fe06a40d88c4305f62f7a2cec5d50bae569a2b0c10b24490f6e35f864a851319dc1448d071a0a0f6c62185770dea164408f8bff0baa176c94e81350ac2085c63a8b79158a07dc5184561823e2ffc09a94771a0e0a2468283db188615dc33b86f50b2219e437b8cd1233e266c59083b107260ecc5628ced146210de1ee887c87b7047c5ff82fb17be341c0c481b918b90bee02987da8247175c2ec81228513047c5ff8289032e3172144cd07051206bc62142f98aba04c42b04289823e06445ff411f85120f6c65f811f048e090c65289e118e90a261448d0107b632fc0aa82f9184204042ce81210f360bec3df88cc85f704040268d0107b632fc0aa803b0bae17643ca879b0f42497c21d95b9087e33fc21b8517027a0d8c1b98c8c85f30a2468083db197e055401d805505f6172c3cd89e5111a2f7c025877f0f760be463a83332ac2048462180ff002207e434f8a9f17711a7e2ed85d900821a7a17cc2891a02279417d83db111a2f7c08f86f70dc20d3c1ed811f13c232940258cbf02aa00ec2ea85db06aa567410b8c8d1a120a1c17c488d8b961e6c02a83db197e05544f38c75008a214c6218103111a04824f3c5cb0f36279c65282891a02279417d805507b632fc0aa803b066655840908c43000a0044429877f0082))) (q (ReplayFast.packedGroup 6 0x142400580690025183e33c85d50cce176c8fc8c6c80d301a403282370baa176c95f8bf3175a4abcac0821306560a1c4f341058a1200040348065046e002c00985d50bb6302c082958104260cac143860f178a279ea439650933f03b454e460f801600042b1c1050baa176ca1b92bf2b591426000800b2b66041695f92ae8003047c08285d50bb2302400089e71a1a004c08f934d1a2e039469095d5180a00eca538a70883715342e14001820a047c9a6937d13ce2aac2ea85d9082e01e420d850909aa002c307801302b6011c2eb8d9d27da2fec559800112b6267c4d383b10c464afc2b14ab3948a2c52555c11f269a004c07280e3154256dc65595cf05fe515a538c7b503b2004a522d2bf1409279e4f3811e8c1f047c2eb860b023e17542ec841b0026056c08f8105269a183c5e28d1b01ca4df468a805100721dfc3cb800b09aa14244e98c0b0a2e1e0ca708163144303fc0a1460f9a2a0144009811f020a4d3468d80e502b64df42ea85d91812302c20d803b09aa2912005c11f020a4d349be80130baa1764538860f001628846908d1b178a03946048c0b0836105c01d84d508a234540288a4593a61dfc3c187970d3e58b46264a21823e0414307800b002629c49a6937d0baa176451084d50a1229146628cc317622fdc072803b082e1144660805113a61dfc28f8797182e58b434f8c3a948b041408f8a210a121354307800b002629c49a6937d148a1e1c68b8c05177e03940c9878502063122522c11f0baa176420b845100a21e1c6864a3f82061e12510d21b023d183e33c85d50cce175c2ed82370c1e092c122823f18de32148ed82128c1f08dc2eb85db199208f41188c988017004c06e8a71023e04149a6937d0016183c26a850927da302a307c01301ba00e408f85d52976183c68a400b823e4d34005801301ba00e4538937d13ce183c660400b823e04142ea85d900161e1c6048c048017004c538811f269a4df44f387871a1a092c00980dd0072047c2ea85db00a2529c3bf878d0f2e486c26a94e102521ea4005832b18f64e640594a13849209041238c812b6633224e6c25f22f1158602a8560820b047c2ea85d92a220412499c2391905041608f934d0209225e07180dd175d1eb60ad814d185510660d48ba6820b004c08f937d155629140828aa1156610645f38bcf139a288220cc013023e2aac5228933008e1bd42ea85d90832056c0a68d1718f630ac02a89b723ba114420d8d0d274e123466e8d9d0f5a28fc0fb8a1288332acc009811f155629140828aa108324df45718897048a09241f38c6c912f047c5558a45112e012c94f8012912f00f444b8af3031e30da559c013020a10645f58ae3189a06c49e24a2182b600f45594933808e17542ec841b082e288403c812d12664892502c051009e323a213ca051a1d041608f85d50bb2106c029801303ae047c02386f50dc2143c09682fb020a489220cc11f155629142138418955702348ee4a458dea17542ed85d9148a085220cc013154229c49be811f08322fac5ea8bcf049600f494f89cd80a2279c5f044199556004c5388ae308322b744e68c37065e30fa4e6d37d002629c45508aab15c62b7420c804b031e2734579949295bb330c6638c3b031e12045d84a7182b629ae0ac8cc48833012c555801315424df408f80470cf2175433385d915c62b740c782af0832105c03c8451136e46dc5798a71147e29ac559c245253d28fe51f8ab30b423382538cc7918ee29c46394af3807a00e45d54ae38356004a570c23724624aba56ec1b10db23032555ca21023d2a860728be494e3123451f4897807600f45f84427823e47742138896936b2d643118b568f4703040988aba884f047c2ea85d9084e106a3c1cd212be23452213c2fb0026075c02985d90bb6047c023812d006a041604d81a28027047c21387a300261e0c1f489b51442065453886670cde17542ed8419042e0fac1f18105139a477422c86c70b3929c637a85d50bb251dc522d3a70835106637a86f70baa176c37093a7069a10640468212820b28840ca89b50dea19e42ea86670bb60fac15681050426085c04693a7083104161f586e90dc228840ca8167008e014c4db80eb0cde1bdc1a68a4508b2023c11b8a710ed204143b64a71a9a212b2522c66f0cce1b1c3618d251a3612045e24a03848e53724dac0eb136a279606689718136028c0d247ef8c462dd23c1c427023e4d342cd87a30cde175433385db0332065c8ee808d07d60fa45c886c7042a57b43618cb5178a33246758c8105221e0c60546c38bae2912009c7a3084e004c08f86c312e252c49a68be7178e2fac33786f70cce1b841f583e917b20d3c3638bd506622b8a3d1ca61023d109e08f8013084e2f323c1c6790dee175433386e103e60ccc1a882ab13ca280a213c5d50bb254449a68c61084e014c02387a318ca1e0c912848101362ea23d1c5d50bb230223c1c5d50bb204b420d442798d231842268bef0fde2ea40708783084e05540ab8c5528e2318a213c7a3189e232462881e1009e31a4122803d008e17542ec877f0f2e29c461a842728f129c64648c5101da014c0518853181e481c1b38a9d18b51e0e63087ef175203845f78c69089a1e8c6278245007a014c023866f0cf2199c45986c724060aac472878310a6303c2ea85d9084e0f7a3c1c8e51752) (q (ReplayFast.packedGroup 6 0x2400380050006017419a848528f907e60fc86ab1e850ac6065802d0056029405391e52e0e10d2150c04b1bb6013c7998c31185e353c06641f9809e3ccc0258ddb185e30c4a5e82b10d52013c799804b1bb60b3412780ed062607e41f38f4c83f30a8c6aa804b1bb60a1c001805d00c251fc0278f33297a001c6188c2f05620a1c1508f5d1e420cbc0fc42b1859a54243098898830351acab04179857a0bda091c0db02f1041e1998ed080c718bc345871b24aa22fc158945110c2549a008c2cb0002100c37a86f70baa176c370801100c6303c0cc8195031630b45f68513023a306c27380b1179203640838c15186650dc60891bd0bbe5702083c06301b6036461280ad1829019eae18bd301b632aa031c01105960004083819503363194031847d18c1018e1658011020e0654031818f0302176c2ea94370002100c0ca80ad254a1bdc0c78679233e31642eb88c9016229d49dc812b164a0ec456a40638022041c0c782cb032a30d408486f70cf2467c37a86770336165c632806300ce00042ea85d718a603640738bcd18c202c453a812d0256317c1f8812309c20becad983552b3a24b498d8b0721821e9a17dc66718ca19e41548c4f245a53a2091cc590cf2199c09182a9189e48b44fd83b11429048e2ea85d72b660d54ace892d27722bc2083c0110596000420186f50dc20bec0c5819317de319428984e7020e314c06c94631799041e1658c5917de004400084030dee17542ed86e1286e041c627835302462f3217dc01105961bd437b811d0162060437a86f7023a004433b81990b2e0bec1ec81bd18950f6600084030dc21bd4289929c85f71bd433b81990b2e000420186e10a2602c494e8be883031a5461a4123866a036c55e8c61015a4a92083c5db00221754a1b82cb00c6019406986f50dee02c408e818b266e0b4454f40b18082176c2ec888c80230b2c00084030dea19e433386e1020e037c17d83d90302048c0088ca718a63054657851f2a260f940cb8aeb055a02c451343e58002120c658401187b20bec0c08123020e035416580d30002100c2ea85d7015a1064008893107ca303c5e68c6318d231449dc8c5f06ce147c62d8b7305a235cc99b95b30339004620c810701aa0b2c00888c907ca2f32008c41907b202b417d818102460b2c031806700ca000427483e518c631449dc8c5f07e2147c21487a7103a0044b0344e988320b2c1f28c0e88330f6405682fb0302048c165893108320fac62a85d718c631a49dc87371619106649883eb1259060637486f5030215321ecc3d9020d0bee08382fb07b303841658c6101be0fac65542fbac7a0bea1a0c0010806177c6d9958d06c6304217dc45f020e037c16580d318a61b14256418188a6567a083c10717762e941658ba90002100c33b86f50dc206040cb81891782165c5d3929d0a1656540e08bc28303041c5dd85d70bb210e437a800108061b840838bbb05f62f0caca8511174a0b2c5d486e90dee1b841a08ba7031a2f0494e817d030213a21a0c0d3037e06f45db8ba114ea2ef406780e705a22eba17dc10717762e9403386e90dea175c2ec85a905f6152c22a843485f72e8c080800108061ba437a86f70dde175c2ec86e12d1a4bac5e2845516ca2efc288851d0681041e17d8ba5020e2e841ec8bbd01ce2ebc4648bad174604041658ba900ca0f944f08bb12bda1ca21ecc2cb1752041c5d082fb00ce2e945d18101083e000420186e90dea1b849d2963d08c22d945df85110a9a2f1428f8341969e0d02083c2fb174600041f88ba505962ea403380db01b22ef45d780ad178a041c5e083d90bbe2eac1f289e087b30004273840d100e1e7c08b410785962ea406c8baf031a041a17dcba505f60b2c5d480d30ac22ef407383eb175d0bee17d8bbd01ce2ebc16583eb17510bee1658ba905f62e8406c8baf0312041e0838ba685f70b2c5d4841f01a61ba437a86f70dc20bec5d383d91786154430c81970002100c37a86e1178258f42bb8bbf0a1613845a543d980a6010c37486f5032e129c4db845f08350b2e06e80d7059656dc5d083d9174a22b420c456194ea2eec28f8879177d0f6606e82cb112e56dc0568bc501ae2e844648bad14ea2eec300856100a6214c1ec4561800217542eb80451382177c5d543d981ba0b2c5d382cb01ba225c06b8ba12b6e0f640d68bb687b30b4497f42cb912e039406982cb1542014c04d88c919b2324c1ec8561188e254c0d68cee8ac3176c2ea943718f255f4601953f050e02ea1ecc0e50596176c44b85d5286e31e455088c91926078402980410136489407f806300ca034c3dc87bf0f36158461294cf153a0d8c67783d91985158666c80410ac22b6c6014a9d80ca034c1b394ce8597176c44b80d70bae518c54e82cb17ba2aac34f81ad17952aae5ee81b317912a7606b94632ca629d45f08001112e02b45f585db0baa50dc5e785df17a218041f38be717d617542eb8bd50e6e2e5a112c1e100ce01943e387c110160894afe83770c7d29d62eb85d9217d254e16880ca815b11840564897912e518c4a94a71846e0924122860e87b717542eb83da823f038c0ec4001823e29d400049e7836a30ca2b1c00b022d142621f925e820b110c92f40138252002e3cb96508003047c53080010016158c00940698baa176cad69437255d004e0008105047e) (ReplayFast.packedGroup 6 0x12fa276c09711e2253c38d952d2bfd136e04b84db2ade240a26dc0970e4e55bc482813711e6025c482870900fa0104022804700fe220c46383df071a23bc8c983b506ee22bc26d93c289af09c48d144bf808a011c9ad43df84e24ad2158c2710086010402280c1026e468c469888b12c9099e3939626827301341ef409784ce225c27686ff056204e404b893b026e255c9e4891523260ed40fb8377062e49e204bc1390562099c04b84bf126e09a4a1f88b10b9a32b449c44bf812e04e415893c9121a07dc25f409782721734158826709da1c6c09b84d7012e24441d481830a29025e9e484ed04ce04dc4aa826709da1c6c15881390b9a135c09b889705661a5c9609347012e22c228ac9170a2a244a26bd193076a0ddc18b974082730ac413384ed0dfe1c6c44b807d008e01fc38a88af10ae1c8c1c681391302252448e8377076a136c39e41398e461c5445491a70562099c2768139026e5f3c48641398e461c54454917b115e215c3f384d704ce13b437f8897008a011c2aa85fb0bf21b7437186e50cca19fc09c851d118a243228ec715115e215c13384ed0dfe1c6c321873d06ee1472321c2b1076a01fc03e8723071a1c54457826709da1bfc38d804709b614769b1893689b71f841bb831709b60cec2728cbc82731c6c49d8985122a262430b8377062e512c10d873d0b520db42a981390a3a152c4ba45558e461c54457885704ce13b437f871b112e187c39c86430aaa24ec94989148c871c54457885709da1bfc133871b0c3e1ce42a9873b115245ec458885f09ae01f400e892306ee24dc4a5893f04fa0f3c3218733129a1a2ca25950b0b52531c90049238e2a13b41338723115245ec26b890d1246190c462c929079655d2391c715115e215c458885f0562099c27686ff0e36225c0228047065609c49e4897b297e17ec33f861f0e761ce439189650d161ab424e89548e47057401b8137127623144a6855b0d1629b43574715856213b437f88970e8e1d241d989a109da1bfc15887472326225c4b489150752167c0c1891689af0ac413384ed0dfe1c6c44b8043008a173c4b988bf117a22ec43688570eee464c3a387490766266438a87230e761ce41b8834b121a24541ac84d692e70ac413384ed0dfe225c91a89730e8e1d241d9899d13434f24960499d84ce0ac48c983cb1219266648e93c912c525ce13384ed05621c6c44b88af12e61c544bdc131130125ce13384ed0e365eb44b947158b9e0114023861f0c4e17e42fd867f04e225344c48929076a1c524b9c8af10ae22c4436826709da48d437f871b0e761c8c1ae89388563225c4b982b111a925ce4b982b104ce13b438d83a903065d3446b497389da099c15888d3026e233a276c4ed0562239a276c89713161c24133897b129e1c9c276896712e649a44ce4973929e225c4c582670e4e14544b9497b876a0ecc49593c912cd25a68c98749076624424a1c2e323ee0b72496c89d11bf1ddc2c0433986ee0c5c19c489791be266444b80c10986099c4b6892d0c5e26ac4a192b3026e23644ae896911761ddc9b991930b364d2c48c496984ce1c6cbd6492d84ce1c6cbd687010086011c45e88bb10ae1ddc39c93730aa6166c28648df84ce12ac4b6489784ce1d444d087b90ed9223631389c090a701f402180470102214a435cec7066a43ca429c50d29fe144a3dcc045008e1c4c3d3c67f0bf9099e17d826713751b6e2e692968ac312dc36d925889b30a4482844898086011c435426784ce158402180470a1a01f4020801b0032007c04082b127161dac2b884c10b7e144c37087130d0a11d492781870349099e0218041003600642d284d904ce06740c396eb12320ac41da88d884cf13642d287a707aa5bac98a86ed27fa16a44cc89190752122438282668f4f010c020801b00325e32394c1ad035638f226cc59b056206341d489b30dfe257446c84d912851c5e0e281bd1e2d1af670081c11b891ae67ed83352009184e021804704e21c5c2bbc6f90a251586021804709d31b74375851288331be428843e59f1a4f3478643d982b23b0217dc97b026226ca16dc73128a50ac617f96e085430f141d895a283f316d42de896880bb0174a5e81f90cfe0a8415883e51ef90ac60278f33083201740fc867f23c63c841588d55297a114c35e86b925ca3d0c7c28f71051e177c46f41f98096376ca5e81f91efa03bc8e241f985b63e140fc83d885b70bec1588d5500ba179c16d43d985f610641588d5500ba239423f8f710be23c841498f5c85f710641588d55009e3ccca5e91e307b23c847c281f9138e177c17d92e51ee110661588d55297a0bec02e86830d02012c6ed94bd25ca3dc41f28f7d01de12a21f2c2b108fe3552158c2b10096573c6ed43d984a6115c308864e85f7114c2288f7d05b711fc7b842b19eba013c799804b1bb60b347a182b10096376c143829128ae3552158c04b1bb6013c79982cd1e860acc00180612a46518c6aa42a19ee207ae22892e480bb012c6ed804f1e6652f46188c2f00ba021c07680ef1efa07ac16a82d905b63dac33e960f25b63e1436394a103f22c041e589e283d7012c6ed805d01de3df40748d5501da3d0c042804f1e6652f41168233298a07ac30986111e420aac7c286c7051e07e447240a7814e034202ec04b1bb6013c79994bd18620a84158405b80b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c02a8613836e06cc6ed45f980b2015c02983eb07c64b2c16e83cd11f916ee02c8053206e3804246902e8b130164029877c8af3044ca97933686a309c41a845558a664eb22a1c163028205142a194e68a4b0a44381451d803251ea022c443008913b61f8843d081912fe01c80e10f011256222803f01ca05643bf44938e860c7caa14489810e0214329447b8e3e1a3421186270c0620ac2494479a28639042469148880f3b546dc81cb1cc90d5e22f887c869b11142269156866f00ec01c8d3885f71a3442f87f5093a0d5a15cc8570fce1c841bb929306d20a5630f87d682230afc15e909a812f387c70982bb1c81020617f940505ba47d4905407f875e09a418c81f70e1e22c445788a910c21f3c3f091a7231e0a54a1d8b03067a0e74224824702aa28fa03ec31706ee136a03dc2710699011e0a681591b99011601e942c808709c4191835280830444ae4401f87ba4de200ec01900aa4aa200cc01904e2007418a9768803b007c38380970086011400e88f104da147400e804300820ecc15c88ce803b010c02383b30039011e02082b911b10076021801f257a22a48d38047115e215c020837100fe025c00e822d0e0e4ae439084bf0e75011e04b89052572253a022c59b003209c442982fa80870cdc4ae4041a7de006200fc337003e259c19b8097003e23cc023801912c64e1c4698045297e19fc4b282ed0d1e09c42fd861f126e1bfc390921f2a3a166c96083710c25007e00c801f012e01f403d804300820074022804700fe020423d8407270e273cb70822d12920d2c44582e907760dc4b0489c52dce1a3c27689c0880f11ec00c8045008e101ca5f88dd0766252495c87ff116a46044e54407803209c40218045008e101c46e85fb119e187c47386ff0e4204c446a834b06e2122439d892d11ad101e1d9847b012e007403f822d092a221c203847925721ffc45a84a987be1d2223cc9490cfe2532203c01904e2007c03e807b00fe0204354868f05da1abc203861f139e272cb738478892b46543bb92b90e921bfc4a7447b8032025c02388ff270e231c23d83b3012e23c493a83b3012e460448243df8dfe030219bc3df00310ad66da8e9b05823ab200dce2321a60b04842401992da006404b88fa80330ad400d8019093a26aa00cc07b0036025c03f84950626020425480190196246402083370a4a0a3c2aa8d32866f099403d801b012e01fc24a83130d360204254891900860114758904f19520cdc19a970f11621d2215ac49500360ad44714555812e010c020801d008a350c6b68d7f06660af43a74495803612544d54525803601ec04084a90032025c06580450a49125603d8081003612a400c80970196011424e84950a4b031470244959232010c0208045092a0a9c76583e7065e3afa24ac919066a0ccc87682b9808201141f382a6856b127403d8081003612a448c8043008a011c38582b50e921d1c15c848320e20cd476c42b9808601040228d43066a35b215ac49d0d3611a403d8081003612a42928019012e032c00e807f116222a43fa885f0d621ab430f82b9092a2f8c20f97c527060ad41178e108573127404b801d00fe0ae415e97c5045a3242292c01f137514560db81c91e0d13b6395967489bf024c95144bf803e025c483861f0c465b9c480401b80820114445809700fa006c00e807f09da24ac47383b50a2a08b41c6894f062e12fc4e581f70282410a25fc097120a010c02280470f7219fc25f85f91316276430f872b043e1e2484884df1d3d13b600f84ed0ed624ba276c76b0082011444584ec8a3b0f0429244ed803e23ac00f83b5012e241c03e807b003a011403f8081045a25441c6837720aa421c0fb821f139e12fc4ee447988f2223226dc70f280111ee04b826d04d2231a083c10710d511e6317862313a911de1988e98880f011402396670bf50ac624090d4852f0cd41998d86820f0cbc08340718786162200fc5bb003e26aa01bc3b50b9a07dc01b918f052e4f5c45887cf00e221da14bc47709064a243314037876a216c432881510f61f44457829708f64f5a00fc4db012e190400f868b006e17743dc84ed131623dc46a83b50e361a64ad183c9127500de26d801f0d16190404b8037056223dc20388f9095623d2203c043008216940c181a48563190446c801f09b60ac42769193115245ecaff871b13950ac613286990b9a0ac41da8407230622ec91d890c880f11a448942b184ca1a6495e8579116211a443082b108f2463c48942b1a57a22a48bd923b11621f3c132829703ee243201bc037080e234c1588962880f4a3496342b18b9a1a641328969258622c448888610f9e21dc1da81f7231e01c623c8296806f025c01b88c311de231c47f88f30c860ed48c981f704d2099c18c88b1115e21843e787e110ae463ca09829528762c0c19e840704960554a8a8384803f190404b801f07be01c428e88c680e3190400f83df0d3201c446e896304ca0ecc2aa407189b6190400f83df00e20ac438385cd04e24b0c49b84890e4e0f248c2895880e3025c47b88d5130228944ab401f80e2006c00c801f0f7220da345c7070e1613b2321c0970e362412320c041008a222a2c4c26d0b110ac6020804511160ac446745558786190228ec8ff11e623c438382668a2b1bfc385892a89db24543dc891c89b7136c27644bf8cfe) (ReplayFast.packedGroup 6 0x46641cc416d82da03e428e436184e6099e2ea86830cf901fe8c9870b00fe261c4de8267128901fe1d788af0fc20c6426d870b03ee0cf40aa82691152469c1cc88b10f9e2184a09824b231e1124a1d85cd00fe04c425a83610709261e8c988b110c2504c3b580c1026218bc4d6807e930b05fc141924107c6068a4c0c459296525ee0f382108a171b9437c850a92eb055c0ad815d1cfd25ce05180a905c525b601d95b492d317bca40889e859f0794167845d0bde478cb1d8b688b1b539c2c64915a98a094c48a496796020ddc060471783561c5a4b2c08926b9258e6f18f8703623bca194c02b065125860f6823092bb283c09d8a2c92b3409c2418d6092af37f47f682bd1ff925560aa81591cb5254e79e8f731ede399c0718051087a28fa4a8d14d20d6177c89e494f83da18724a4c31912912536076808e9297252c6a180df1d61252e07080e71a790a160f78285065300a41944949862e2b9249fc05704a6023a491c1e9042d1f5e3eb892292771a3c346868914e51366aa784d9051a0a4c6c144d989b235ba49cc49d14dd09ae1358386926f127451143c9878a0f22497c293125b177c51a492b810e02341894929872a2c9a491d063051e365a1e4cb05077a2caa1e1c3cb079a291a1dfc03f007a00e46b543bb877e2cac58283bb151d0efe1df8a6507922b921dfc3c3077e297248eca4713d60ebc52c491b8cde47a248cc10302023bda427d29b109d230e01880330651224e78081b11bdd213e94c8b8090770a04a2e47b18642084a3d7c1e1047207eca3581168d930344067802b010a08b2303c247253d13ae23884ea8c071bec28585298806000227bc71f241e215ca0486030a321ce2258c3770e421cf2236c3a90c0d0c7675083e31cf5087612c825f06a102fe05f891b123213042d28b8116560874569870b07624a6c98b421d923202fc5958b05063616945c0891b0d9213d426084b101821bfc94d92fb262e213c1d98893147a17349c38b88817f246c364891909de13d426084f70df212c42d284d5137a26e44df8b81160a231423685c50de2230c8c69363244216bc09d8175031a064c0bf83b9151e213c7358f810f5e3c5c6aa8f7110ca1f9c41d815b088e024c05f93ed03be14a40ec821d07e21ec41b7831d0edd246e260891916e11b2648c84c116e21b2448c84c10b4a2e0494d93009233246406046db86321b6a48cc5a5098224645b3859b12361bfc9ba491ba446169459d49198b3612c49b04917a496143a242d3ff07ba47ba003d2a1077e0f2452440058012001c0028003090a51f248ac07b064208b2489c1012bb923e60c188f88eeb00ec0a980e30ee915ae0b585030ad52446b1580ba921b0bb4b57482f8e1620ba483c0f3062520be01e803b076220ba482c6cf2619240e45794ea9203169446a48ffaa7e0cd43df879b024123f611d83630662537200cc0191b3923ee00c89b68c0f0064303426f803209ba275c01909d507d600c81f491f30064b3d48f780322f6a47ac0192e6d061600c818491e70064b5c453d803214f2478c0192ded23be00c969e91d70064b5648e78032596a471c019130d237600c965491b7006494548d98032522a46bc0192509235600c934e91a70064abb48cf803230722c2c0190b09231e00c94f2918b00649b648c380324daa450c0192611225e00c92de911b0064974488b80324b8a441c01925b921f600c928e90f700648ba486b80324a0a432c0192479216e00c922490a700648e648378032474a416c019238100d600c8034811f006404742b1905a0ac486e847f21ad0ac624182b0905b36046bf847d1af920ae148920c8faf0a441468d6c8fa31bd48cb80008f9300646ce870e8f731cfcbbc46f18dea1bac37886e32abd1e2635386a3045d1b3e07686ce890b00ec242450980a21422020c0dd00811de618f882c8e9f066454647118df21c421c8c03d07211a4e38086928e5704c4b1b404580a20112091c04b0245181637f86048c831c04320412182960482393c1032bb91c8e076895280b70a4c02d42db8b7e0b6a145c3d305150e5e1e983968e2b09c49c9470f84e24dda384c27129e90d4e1388352869f09c41a7405d809a0172381c5bf0ef115ee384857a8da709c4b3146cd82622d4a345c70129f5198e38294108c831c6cb0645f9847e1f221cbc273072d16ee00c846304ba4a3a090c1010241142607285088b131ddca7545638e665c2a0fcc1f9137d13e60db81c91e2105e611d932302f107e60fc896f0ac617243fe897f09f22694060871b2f5a22ec3bb85890aa61c6cbd688bd10ae22fc264869700b2015c37f85bb0e7a187c7a989a90b9e17e448d934b25ce2584bf188da8bf30ddc4a345898992030402c80550a9a1bb44a3813712c253c49ac891b2326236a2c1c15b02b21cf227cc5bd004e01e42ee84170b06154c060870109f226bc2c485bb8e365494bd6458980b2015c30f8623114226a22c1c4c900b201549ab86dd0a99158e2de85890ac617e42dd45638b7a016402980550cc6393c6ed80e5035205346f7858309aa120469a818f0ac63b7a2c1c7fd12fd07e62e389bf03f2266c4b7846f0bf216ec3209249117a22ec42b922f0b06198e02c80550362190e7ba848d1ef9160e4cd805900ae014c02a8e151bb606a42c186cd0da612dc4c885490aa603049da89468c83)) (q (ReplayFast.packedGroup 6 0x2406982f10fe2289c1108a9f12951fc64e8876d298a5b9c54440098656055426a81290f3a1fcc1c386390e6e18bc3cd88110f2e00ec09a834b0e121aa456d925f1456002420687f1144e088479884fb1e551fc64e894c51e0a47fc7f744df801a0cac124831d09aa28949fa86f900261aac174813504e21aa448b84df01a6036425681350fe2289c110894b92960d7c1b183e32131252e797835d07c63d923f8c1a11bfa274499b44df801a004c18e93f50df204d41388513065609240aa84d502521e743f983870c721e6c3c7879700761aac3548adb24be28ac028800309be2a74ac78a270442352c79387dd852202ca26fd3f509be289c1108f2e89bf1fb4815431da7ea1be4009800d0d560ba409a86a9063a1f7426f80d30fe2252a555c1dd153f12bc4198a9e89bf4fd437c87dd026a137c0ce81dd144e0f8c5558abd0fe3586c3f84abd9ce606fc7694aab83ba04d47338add0fe312bc22c93d08fbb04d4138819915423a2226fc2e9049204d4195818d03263a241f68e811a720cdc55582911cb601340a783811d1613ecb0d8e8501de112426f8db08703113cae5431d85d20034355801327ea1be409a82710d524e9c2898aeb157a069c0ee8ae30d5204d400686ab04924fd437c93a7002609c42898aeb157a069c0ee8a2704422b740a7832b07c60c741c087f10fba2bc46a18ea31da60aec17b82911d952bc609a81a703ba09c49fa86f9122e1aa42564aeb826a4fd437c82710a2606840d28a272b1e399c73981bf07c63b4a571d61b12950c761af836306392b76b0d8e66957b062cac78e888027056407181d7001a0924355813504e20cac26a86a927ea1be40098adb157a067455081a91ce52b6e09481390f3a18e4a4a4abd8e124ffc09a9403157a16940c98249030e024405181b5036236fc6db8d290ece0a44aab9522957b1aa435593f50df2075c54e81d7026a069c0d894631b791c460d98db880274fd437c81d7001a1aac174813504e21aa4009819d15421c4477d81af035a3df47b287670ed91c4635481d70c2f1c249fa86ed026a0d2c3b683ed13a21d9c3b294c50c2e1c42009c15901c60cac26a8013026a003435586a928062aac2528e6695674a4400180b295574fd437c86f70de604d41a5870927fe47fca788187005a1db4546876501552a7609a8271034e563c289417985b206f4701400d801a04d419584d502f2403c7638a6d81c628fe0a9801282f31c249fa800d27fe04d419584d5048e28fc0bc8a9d14da28941b18ff303523e7a536ca6d1d1d2a761238135065613543548aab0b4a064c54e8a25022e0d8c3cd8ff3212e35dc3c780e3052202cc04881869557053c12386f9026a09c419584d5034e144c3f6958f153a00ec512811706c61e6c7f990a70a1242aa54ec2471d4e3a3c1b18b4282f328fc00686a902f22a7224ac79709292a86a57958f153f117c2884a9d826a06749fa870905d20fb44e8876d2dce1d9cae787111bba3c0c0d58f188e231be48ff814727a2182c3884179801a0ba43548179026a069c2d293f50df21bdc37686f306961c249ff827107da1db43b28767030e543c01680a3151a3c647c281b91bb92a36b00814127a2022ca4841798656091c00686a9147e05e40aa84d502521e6c01d93f50df204d41388193274e144c3f696011e323ddc284958f1efd29ce3b388e72f251fb602c87ec82f34fd437c870927fe04d47538e6d1d1e3b4402780e302b205048ff808b01064e9ca788ee9032612bc0c38d471dce028c01c8291089605e46e04a6d835239da52cc1b31dad28fe0068135069628fca6247ed826a069c3f681a0947f0ba435489d0944715040a349d187da0f4c3b647ed8df204d41388193013a144c1fa88d8801b08840064615826a09c40cc89172d464e9a110c057026a07740ed93f5069646d437686f923ea093430a808f03ea11449e8400d94460ba44e7813509aa1fb4763908d21e600341f190f8801b045c3ca87c306ce0aec11081bf001a3edc0c58d910522037c28e47ed94460ba44e7832b09aa1fb4512835f06c60f8c84f47ed826a288c17489cf06563a9c76887ed07c63b5a3f6c14f06c6472c3f687c30576274400681bf1cee062c67b8d46944704d45118e6d144f05843848140824f1e343cc8126944b0554a6d8128944713540ed870902823cd47a78f5f07c653641ae8f6c942b3a3c09c8f1893f705942b849eb8d821db24f1c3d707d917ce26a9672883b17cc283841c93bb0a7cb6749d9809e012c6f949d580a2013c7f549cf939e2754124823b211927564e7907d047e42ea4e7c23d0496091c84249cb847e092c7f349c79fe608f480749c59ab208f46ae49c186620cd482b49bb9aa23d8423f8f64936f0cc41db49b38cfa163ca8749ad82b22e32007c04b091a10fc00749ab849e08b24d0d6fd07261e7440283b6933b35141988d8e933305040b1816107d9262e85c91050d5644424c4c3270e21261e399854c90ef57ec1f6946504ba17da1bdc37b06d6054439e48519dee3e340d88de68e2f1c5c0e181ad037e371238bc3e5035606a46e846d78d7a1c5c0d481af1bb51af636b87170d791b5e6ef8ef103963e4a365c1cb1fe11476a1380b2896b05543c2446f84ca11bc34d84b510ee2144458924525dd12d636b86cb2a710e6632584570c165a021c2c3b304d2) (q (ReplayFast.packedGroup 6 0x225a48ac135274e143437c948906a524263298759011d193e09a93f50e120d2c37986f70df20c8412c88110332193c231876d0caa194c1f683d30d46083c2f4949d122258ac47782e48c9f04d41a593f50df220440cc82590dee1bcc9ff864e830b003417481350d524fd4384834b0de61bb437b86f90642096440881991212118c32a86530eda083c2f483ed07a61a8c48a962b1222061417249098d52003409a834b27ea1be440881990de6096437b93ff05d2193e9e885ef08ba25a4b1d864f053a0a9433e86a30d4a278a408c13504e21fb6a4485128a531a1448844df84e24f4429486fa863b10fc8b5417980b21144047400d961a003209ecd5305223d5a006c135027a067409e8179001a506c09a832b09aa137c18e87ed0d5609247448f8f1e22052c0d0901509f6475c5a347ed863a137c09e8179001a506c09a832b09aa2c5c7478f951e32052c0d0901b09f6475c1ee813920460bcc4d0431d89be04f4006817902e2506c09a832b09aa1aa43b6838907ba0c743558aeb02a624243d080e928ae07d41439127228226847e647a18e2e37ac0d88efa863b0c7402980e928ae023c9a295cf051614ee4b091b506a5137e0bc84df09de003435482e907ba1db4138899906464eb42aa85390f7219bc3b44535872624a226fc13d23410cfe39f81430ec2539a09ec1792836003409a84d50d5204f4b00833f034e13ec3b691d715c50cfe006941b02f204f4b0081350656135426f86ab0492069c27d83dd165e00142248f6f036644f2178c1b31da5077e7bf81b3229904f60bc800d02e2506c09a84d50326027419f85350d563a2429d8f110296040408b87950f42077c2b88517027a2d0c78884f906ce37f43f68fec83bf13543558e89022e1e6c40887950f86092413880790876115422d8917027240ac81384c5098e219417884ed1606077c31082231fd914eeb0081788a6b04d40c9817109aa40e4747903f2c023c640a58101022e1e543d0853b0ae2145c09e853503920d9c7018ff30fdb03a4429453b88b611f4814453587ba408a19fc271026a064c3e88179001a05c4a0d832b09aa038c26f86ab0492296456d89090a6a04e421d8571036606d40d887ed067e0f748a08cf10a76452a3f6c13506a61fb4a318e488a6b09c409a87d1184e3dcc3f684550ae214d4a0b4adb826a399c09a81b307ba3b4a52cd3310019137e006832b09aa4cc4536800d026a0f7452c417982f204d40ce86a9001a1db456d8179283604d426a84df23d62b8e57186ab04923c446b08e8901be04e2571c2710656135458b8e8f1616285458880530146474419f91b503ca21948df44df8d521db419584d515c61aac12484df000a113c7bc81b307ba451a002c15302521e6c01d80e30272497c7ab8d530522001226fce67036606d426f8ed295c729b40718ee71cda3ba46a38ae3009a112c01c929f2986145c28f847f1dc257e476d4adb801a05e42a2c135266206720bccadb2836003409a832b09aa1aa40bc86ab0492151458d8f1123d63a2480a8f8f02962d1e09c82f513422d0e1ee901c96370cac26a8a6d15d739cc0d48e668a8b1db439f82710a8905e656d941b001a04d413884d50d521db439f81790a8b058ca9a84c10e624f4420180010a8905e658b832b163629b480d91eb1f2a3c645758a15048247441798fe3134253140bc902296373a3c73b81a91cd92b6e09a8193013a4e9c26284c716062b6c35593a7098204d4a0d800d0cb21434afc832b09aa2d0a484c03b0492038c0a9890895b7506c58b93a7098204d428695f9001a0cac26a865916362b6a5a1c3dd166229b4788902b23d640cc0808b358a3e523a598ce89165f3b4c0d98e6696370f745368a589607015c5814b1781c6039c81c4a599d1e29647364b158096374a589c28f12592c466b280df1fc63c646b28241051e1e4409c4b0f888604e21fed5f908660ff42894b0d87d20032585cf192036380c6b280d90522024c28e4b07837206c47c24b0391b200d40f2835295e706e40d88e6a95e306c46aa4aeb82ae052c7894ae3829a056c7344add836206dc73247c9830e4e5443287c895b7474481d90310882285254ec7dd1c8a06cc6ee47dd836206dc7b6460da41202dc432431d8e2e21440db8df0824f03e4b0d813501f220cc2864013802605c422f94ff1539004e09a81a7034202749d3850d0df2131422c860d27f2105a006c13504e20cac26a86a9001a1aac009831d0fba06340cc93f50df22aac75f8fb31b1643b408181270a491f7618e8013001a1aac354941b09aa04d475f832b2012054c094879b0f1e4bc42d293ff05d21c248768adb0326061c6c580910fb92b6e8048fb30c2e06a47a5431d801a1aac009831d15b62b740b7813504e24fd41a586f9122e2b8c06980d901be38a46c5805312e2587410480ba95c72b7409a800d0d56004c18e8ebf049213541f18a27044243d47a59089022e04e41b382bb0f2a18a43e1944495bb04d400686ab00260c7475f803b04920cac26a900925e2054c094879b020a44043f693f4820b0144082431d863a03e4354961b15b72b6c9d3431d8d520c7256dc6f927e92a7e6a48d5f0fe3112409c44df8ece3b9218ed3f50df22a72009c013001a092435582e9026a09c419584d50d524fd41a586f9063a05540948a250f3a1fcc1c3862709be) (ReplayFast.packedGroup 6 0x1aa4013845f2616009c09a80130d52069c05c961a804f04d40098b0305ea4b9c013813504e20fa45ae93f5034a1be4289891724de1852013c013026a0bd497381a701722c0c093820313ca09c43548a7312e2245c2b1817127fe009a539c00500260bd497381351606069c05c89e514b2049c14e8203065613543548485004e0e2c3b681f5270603044b989ee804f04d413893f50e120fb437c8513122e105c0138a730ed92c0e1048389069525c6029897110c9279609a829f024d183605b8135274e143426284c71606105c03c860c824f09c41a9834b0df205c4082c513122e49bc047401380260414075813513c9041600986a9024e004c59783eb020a4e9c37c8b6187d24fd2082c135034a58040828b5d83ba076c09a827107d20f8c9ff93f50e121be448b808f2c8207e40c397c929512376002813509aa2cc41f48221139d041617a8005026a09c419584d5046e0e2446e8b3106961be4106851316ba035401c8b430f3607ac5b090b502aa04125b0c481094204e47a04ae39c3a388c5718dca81ab03540708e1c96bb3ac42408eb4969f045c09481571e7d2d2e0de8f3c968f095412d834a9687045c09481551e6d2cc669e8d2d1b0a35fc6a680db15c52cbe00980f103b62cbc1f4813504e24fd437c89172c8202ea597c13504e2023446e83890df20d2c289820d28d92c6e58d80dd01ca35fa58dcd5b01c23ff2588cb11165e2c6a56dcadb1bf92cbe07080db1a552c6e6b080d51bf92c4606e80e501ae34ca009cb1100252c5e85a835f2199278e36b89e29623021409a8896802704d400981a6820b438408290d896173ff48018f0715c7113409c4add839640da56dc4f9203929860d881b51c41048601d8df71bfa37147018155009a0484125844d271127c66ea81b51c9d258e0ac814d1cc1255e17288968ac7014c074808e827b1b5c4b14013a8ae158c09a81a1013a255c17a813d026a001419584d50d520f741f3801314b227c40604a59a88e4f8c70e49f193de18ec31c877b147e04e478349efa00628fc75c49738c4e5e7a4abc135122b58040d048679bea3c1c0e48866827b04d4138834b27ea1be419085130426104409e88968e232b743888dac91bb0e249fa40459b8e37740228dd28fdb37d478381cb20011e4e28a81b11e751dee73e8add1b69191638b89628ac74e9c37c81350a1a069c0d08353013a19142b18087112d191609a8a588ac713144328207082d124e7d08fa91f3239c47d38ef31aae013c11e810128190bd635482f5122a158ca0a8171270e23dc278807309250bd632286a90716245423194ff122a4f2ca0a838b04be04d4138851329120bd40ee849285eb04d41a988eb05e919163548562833f1d64351819f0069158e09a827127ea0d2c37c87ec8927097c09a8271274e144c48b941527961044a3a9179121207e217ac13504e2144c0d384110dda0bd40398ada85eb11748bc96412e16482c05d419fac5602ac0cf421d84e208748df865285e70c8419188d9080223bc2e14185922258ac09ec07311b102fe1b194d8801b1a94b854005801a191412f818505d204d435480bf000a118c0b8876d07d22424252819d263e03f2002c6a905d200340c28645017e04d4138876d07d2067406485110df21bac1a994c5000a192cafb877a800b1aa4174800d030a191405f8915026a09c43b683e9033a032428886f906a6531426286f5289a151439f83dd0b360cac26a93f90bd2081c24991b9265201e421d8865014602ac343813d05e60bbc49b82e9166200144ab42f393e227bc49c8792827b0bb417982f512722cc409c813c89271cfc35180ab11b9032639f825f026a298422e9489231658241a987590d46179c20880ab11b102fe09a80c9098202fc0d3891508c652a205fc4c3098e131409a80bf2dd61a9c1ee83e9033a538c4b98b0305b9032612f813504e22b8c23193cb02e21a942b8856309261db41ee83e9011e46fcbb0819d01920c8c0c34ae384be04d49e8845d2912462c3b6960906a61d64351838b07ba104446c80c922f12af62f3868493c736bc73781b11cb1204613f92ed05c119169ff8185001a04d413886a927ea0d2c37986ed0dee1be412c88110b4a191423186550ca61db42f486a32a1e06740b781dd12111916354800d026a0d2c9fa86f91022169412c870927fe06149e8889f004e00b432281dd2f19191622e8645011d1e8655e8e668c8b076cbc64185801a061412f82e904e21aa44f1876d0e7e0e2c1ee864508c650549e584fb09de15c424389090e5e52848df852f01d258fc190949d2ae617f2322c1850d5200341c5876d04be04d41388ae306a6522428886f51616242432280790f4204d41a9873f001a02ec015945d0bd224443538b0d92720bb449b4b0b810e01cc05a960912a7081c43246458d520614174800d13c604d43b6838b15c60d4ca44944d04e21444260814307ba064c0cc825f2c6a1d5448480790c8a1e8605b820310c9191621d813506a6003417484d528ae02ec015945d0c8a46d459887a112a6038c575c0d91bf91e8611d87a11fd9254e09c8f111df6054c4a94ae384be1be49e8845d23165824484875908222b6e05a88d893c724542319415279605c44f194ff10212966039889693c704d4138835300861bb437c83210a260fa420881a1013a00d4039970b2416)))) (q (q (ReplayFast.packedGroup 6 0x61c18a94890be200b404889cf2dce1a14546893b16620a1c30a80b30f1a1e645a182c51d610e4e0bc93830a750e063c98e1c843b004c27a8005001e1aa40c9876d080600041c0838b07ba18ec138821d13310e0632786170c75003e1f3800e8647103c01a42f5881e2362167c1390626012c6e2400f87d6003a162c6a9125224e48e487fb0faa2bcc162400f8d52004c050813517222d1c9fa834b06421be49e88323130216949ff8709033a538c58886f306560f8417a800f04120b3c97982ff03d653141c0889f005a061a1c0c6ed0c360cdc6a18ee31b7a3afc773803900960bca19bc5e912723b5c6e082c11d4d0b3e09a80a1002616949ff8b4727ea1c2437c93d10d522e441a5832106460674a7182f506561bcc4c083e1001e1db41a58321168e084c2f883e10d521c245c882cf12ca050438842cf8dda1bcc1388380801f2c4419b8e8927ee36c47458e7f009625d41798e8f08ba0b3c2f792f71cf607ac2ff823d0582003c74342f5826a1aa40508b91168e4fd41a583210df24f4419189810656135458882f5050e4bcc17f81eb298a28fc588902d13aa0e4c09483130f3627143c780b3012637cc11e8df6872725d40aa900a862700ecacd42f58d52004c050813517222d1c9fa834b06421be49e8832313022c449ff85a5065613541098969082217c43b68a3f162200ec0ce86ed0de60d2c3848b47172209c419586a923d60e04a62831312ca276403988d9015605043b18b6320820bd44e5938887031a9ca8743238de603cc14f9437062617c448886a70ed90bce1258380843b051419187b8841325d41ec40a18d5212940508013000a0bcc10483930c8a0fa4002801301420bcc10483930c8a04d47fe819d2c023cf40d9821c8c8b04d42d293ff0e1218340c68a271f4e3cf40df83e3219908761ee90cc841308241f4820907160e4c179801309f613bc2d281350d520674051864508c650549e5821d2d1119161798393026a0674051820907160e2402980a10026169400286a907ba1db439f864505ca1cc4307c7c904e2010c41081f30c1d19160fa93830a765a7499b46159cfa3f94801823f161508261c982f300a6004c2d2813527fe1c241a5860d03b60774104846304b2023a104c0a1026a004c2d282f307264ffc384860d0442273c513818d03ba076c0eb805309f6001435483e309461db4104808f087627940508013000a135409c8f4500123cda104c6a9026a0d2c104820d0d0a4fd43798b91014227ac353881101991836a71819c8727518c179c0a1026a004c00282f30c2a0e241c983e91c3a03f47fe819d165e18321c9c3931c39185670e87090c2a06345138b4b1f4d18567fe91ff0c1b06c479e43938332064c5398ffc85e7028400984fb09de169409a86a90c2a0e241c5839308c650549e584872d121ccc338970b011e077407e80b5043b1ccc1c484870ce25c2c13883dd0eda528439f821d05e658fc98c4393872618541c480a1026a004c27d8005065613541f483dd033a03f4597877b163628fc30643938c2a004c0c981990716028427d84ef000a1aa41ee876d27a6246c0438565268a19140a18029017624a49c385e9072519161ee864492371aa43b682710ae21cc432283450a66228648d87688c2b04d4354834b0c2a076c0ee88a104b2237623189090ed9228630a86a9000a004c05088a1144e23740708221031a075c1f182dd13d702844e7813527fe004c00286a9125224e41c983c11d5a002485843939f5a432c1c990d28c2b13541958135000a1aa400980a111422c6c27d8615147e28aa450d3ff0332064c1f6864f0c2e274431d83d681431aa4aed83e7014119c613886650ce258fc2fe400d801a22822f4c97301810486015802f030d02869fa83210dda1bcc09a834b0e122e449ff8b470026169413886a907d60f84050819d29c60fac09a86a9065609c40098b4717220d2c9fa86f30dda0c841f080a1033a4ffc27d85a502420c2c10985e9018e2d7433296290ed21db22f4c087237617a44f54b5d860a08b41f583e116c20fac58884d500762d8c0948797147e475c4ec89c70efd04861f586a904e204d40098b4717220d2c9fa86f30dda0c841f080a1033a4ffc2d28b2f0242118c8dd89eb0caa17a635185e92a1d2cbe02a816528421594047412187d61aa41958271026a004c5a38b9106964fd437986ed06420f84050819d0e124ffc27d85a509aa2d7459785650eda2d841f58b1107c204845b1c15502a6052c7844b5d87d61aa41958271026a004c5a38b9106964fd437986ed06420f8405084fb0b4a13542b3876d16ba2d86388812696bb05241f58b1107c204865ae8a3f02412d765ae89bb836206dc4dd4b5d809604a43cb803b23ae1dfc5ae822d138f272c4e34b5d8b864e2a597d641030d028627d829f286e2774a2b80f3062600b4050809f165e118c8dd89eb0bd25e2a597c0c70cca0b9c8da923308aa07d42b384328c7719143b3813c8c67111420645639d62438486a90b50ac63cf2315c63b0c6618ac5cb494d80a62532539c1ab1f4d28ae75889e59a7a11fc75749718076113409c8a2b1e49214602b808e8c2b3ff4306cffb08fe356a2b1c24b0fe10bd608b812912aa3c22093ce891a7211fc74240278e2e21440db81b31b85004e09a82f500264b9c01393a70c1a1be45b081a6804f) (q (ReplayFast.packedGroup 6 0x1bec06588c3071e07840f7891b0f3a5b1440289b70bd23d7a0f7c3371ccd07860f081170f3a5b14b638805136d078620383371dca3a8c7738edd1b7a3a4c29081e1058212442fc40bf8342100c00083e10eca21d4368932d2c750286007800528ae07bc174825f0ada1a4400280850806000428084f105ca1ee49a8850309aa1d9c36883dd03da02fc0508af31b5902860508a6c9237028409440bfad8a06d40d896c71c2a02fc6df44a18e625284250463b82a6258a2a8cdd50d563772250c60b0aa107bea2b86a9001e100c000850108b613c439f84a110ce021403980f3016a0b9424486550e621ee435184110bce18ec410803503de0c944d9821d843a29840dc8f4290cf100c000845b0e7e51b42f383991221128628084f109f6140c002825f01e60b9434887310806000439f81a110421ee43b383a10aa207acb2187890bed097e27d8503112d003e00782e90806000428084f109f6140c35484a12912219c05c94a50342482c43a83ed02e2097c46e48758e7e1d9c1e887610f121644a874867800a1cfc20180010d52128455e84f10a020e644888b8f001e563ca2b82e907da27443b387f1961a1e667888add1bf90e663ae86a30ec652e41cc85508943003c174845b000a1284124824123a247b47f181712ab602e442944a18d52563c00782e908060004280845b09e213ec281800509aa128405c80b70342535436883ed02e2214c14596e70196182c03283f787ee40ac7888e89161e40e2368c73f07a21d8436844a18d52563c00784fb0a06515c44b84030002140427884fb0a06001426a808505ca128439887b90a5e07ac3c493510bed1e2639f86650cd61da42c883d103422084bc944a185ca1cc403285510ece2b6c1fbc6ab0f310e0eb2186fa80cb039c575400f800a1aa41c1845b0a061354ac7800f00ca52247ec824329923fd2032c065046e18548f684a100ae05c405c808e801f08dc201800108b613ec281873f01e60f9c0cf800f29aa068447589c700ea027417f829b05461e24b50867d07ee00d2250c06520061854aad91ce8723097448442cf827239fa110c2211cb602844aa82ce8443053c09c8e7904420e4473d43838706140c26a86a92b1e1fc473e8f071ffa128409c47f18d52563c280845b09f6140c26a80f3033e225ca6a828705fe0c2414f82a30bee07ac9a1822f10a217a43cc438387061aa4069961b0fe2067e20180010a02116c27884fb0a061cfc8dd825d0e5e1d6435191bf0342225c32a917910420a6c15184110ace099c0cf91d9129d21467888e89202a3f7c47f8fec87071aa4069961b07061fc62518ffc87070f9c22d80d329aa140427884fb0a061354354889705fe0c2414f82a30bee07ac08293430ace08bc25183828fab092412082470ef6417a3e4cd5b1ff6120c7ff46b98ef61ae23ccca15087e40c23c9c0ab00691e3e49182170f1b176c37d477b846e55ac4e746b98486092c8294671888a4a7a327c28d1469191678f90770fe241c230dce7d0d563a3a30bc49b142a1aac585460fa1f6362c24191028c1b0ca40c341ff84860ccc3d4879b0f7e07fca1c85df214117be8eb81391e210e0eafc958f20563c44744900920723f7c7f68443022e04e4199836307061e722a2c051009e3cb229dc04f009637221ecc3d909eb0e4c80782451fb50f66251849b23ae28540938a9f02720f6226fcd89090243fa249d05b048a443a1ecc47f1e1d0bce1798f148727090c1258fe28647517c12a97832cf90bd602b824f011d0bce23e8f0e8143028478d83351e8d08ae35c833106663f72110c8751cfe0cbc73c40c98486092c79181b11c11028619883331e39004e71381b31b99003e11b8851138d001600280c9002616941c994630a8a0bd2004c5172bf10016354876d094a003c0508013000a04d419584d50d5208ac0eb8199031a0fa49fa834b0df24f44a448221139e124c0048eb1216a040c4a594dc801304d400780a1000a0cac25180091d6634f472f8ea91d7200e4026815105e5002600789cf0142001419584d5169e1e5c004844b02ae04e44b88f448013003c0508013000a42dc00490e4845704d4064800f0142004c2d2800506561354354822b03262c6c17a838907ba0c8c37686eb0e5e0d4c9e8853b291218540608a3f13de189c72f8ead1d360d9c57f432385ea0e2405181350e7e014c30742f5826a4ffc384860c845704d439f8053033a03a404d945716060e041c5808f0646573c145853b045621949e882f509bd0c8e09a86ed0dd60d4c9e8811d04060c8a1c0c9d12b9d0b161628fa503923bca064c0c907020e4e1f48a268703004c064818d0332003c0508005026a09c426a86a907c60fa49fa834b0df24f4455594890442273c06a8493058a2b8c6da42c5838606f479d40d580ca035459840c98d52129406442b58f2608766e58a6103661d9c70d40c9826a0284064944d04e2144426086f927ea0e2c0a18005001e296419584d507ba219c51f871081931aa43b6821d026a067400780fd0d520ad416283ed29460e2c0648392858b0f741e9952a856b087409a819d001e001452c832b09aa1aa416283ed0a8a032430a838105ba24e451f82b4858b1cfc10e8135033a05d42018001002613d4002800f14b21694138832b09aa1aa41dc83dd0ec21d9c1e9876507a24fd4384834b2a1e) (ReplayFast.packedGroup 6 0x1c4c2ea81a7044252d20f8c7610e261754007873f000a07bc8e185fd08c619ac33683d1045e15c40b581a7033a088427781f10da108be38985d50e7e13043dc83290442571409681a3111e061a110c7130baa069c0ce85a5104218320f7c00f03c3140c27d81a6801f00141108171001e04a612b838c821f380c1c88f18804b115497e400f8d520094110817111fe0f9c007822f0172043c41b88530aca4d14a3191c3294a1d9c26a81e1031e04a415a85e90fba15440d98e4483c359ac2e1410f84420f9c11780b70d5200943b3817111fe1d8c3af800f000a135414582f32b9e470cb73853b07ca15c4a9b852f004e063c0c982ef26f20e340c3823701fe043c0f083f703de054c15a87850aa218a43ee43e582e207fe046838c825307fc09485e91c060e460e49022869b175438991c30a565a22117c221004a0014117818f03262e3c44b422fa8ae08ba179c17127965a24297861c8443518c110429b887e0d32110c3e50ace022404580250ece1d7c0078577031e064c1f6861b0ec61cfc00286a90fa20a1c14f829b05460bfc1ab867d23b2088411993430e260e42110c18f0d5218748dd82f323ae0882314c6310c7218a45cb47d1831e064c326c8eb07d9124e2498243049641ea1f2d4630d5200943b388ff0aee0fb4079800f031e064c177861b0ec61cfc32687d1050e0a7c14d82a306124de433e81f511ba163c9c191af100a10ec11082f3a3860f9431d84d50e22002c3484221a386064c0c784d508ea214417984a304412016b2297928fa3063c0c988ea8c9b00943b3857707da063c0c982ff11d51916ae780268c371b843e845f98a26130c2e14577a8c615da2c8c59121ea3d941b190988b2316447a5835d1e5d16461af8367211115de012822f8ece009e013822e872303cc05f802b016e51944958965072217ea05fd6cf13ba4e12012c00f000a00940c7819309d202fc0b883e707ba1da45c7838d0c9a225a0ffc0651d123ff481c82490bdd02fe0078025031e064c17784e92716027435480bf29420fb43b480f30cea19cc065918d0ada144c2c88713030e00bca1b961b05de46bc8c688eb050e07fa177c6e50aed07fe26a86a90ada144c372871303e2192c17788512d8a1c441f285f9049607fc32242ef8d52192c1ca89390bd20f048118b071c8902fe35488ff0d520f841c080bf0f3227c40d881b91ef902fe0128193001e063c1e8856d0a261c4c35483e1070213a49c5800509aa4f8c35489392d8a186c31d821d0d560bbc40284630caa094c29d80bf0a8a2bcc6dd4805960e02fc6e045f98c9608d42fc461bad8a1aa4b6196cd06625df22b6c4c709865e4a012c02507ba230a09ec4ef09fa04f224ac4f30a0a04f6a5081710e7e0e3404685710e621252012c00f0d5200940b5891b13a20e0447f86bd0ada5b1436b813d0c36056412386ab100a118c58680b9127e14ec2a2491b87c2230ea31891a905b37ac6ea81c11c9d1256b0f8969086911d6354864b072618ac8074285829a05647a54123848641da012c0050e7e068427e84ef12aa0fb43b083d112d21d943548381050a02dc05c8aa10b4a003c26a86bd08ea009423188c30ace587c49f882d0eaa14ec11b856d0c765b1436b89e3092a186a012c73f28ce048c152829d004a19f437b8963823a216a091c4d512c6159c2b2874b011e08dc2b6863b0dae04f44f181230f361a424b1c963268a10cc9c149638bd21b5c402495587c20a1417f95cf1237009c35e4285800a1cfc0d084fd09de1aa40078aa112360fb43b083d112d21d944e894570b4a135435e83f70c7625542b2961f086a175c8df8285065202ec23a80850cfa4d4434285fb2d2614ecb6286d7027a278c2b6861b048e125624a869092ab25544b149698bb24aea4b1d4570e7e0b9405d802d00560ca48df86fb087208d42ea95b92b622d24ad682172bda0c4a461c73f29725a248df80891186195423a9385053a099a4aac2e5297202ec19491be92370f84b6794a1005a00aca32891b0aca1cc44a7c4352c3d246e07994b923861a1448d894b925625942b8491b8e7e1a9c9c586e9122123fe22f94ae90eb2c1c71c4805960e37c23aec1bf1f1515b62b681a9035e3df2094cf070d563c6205fc1d90f661e5c08b80bf02511c5eaad923706a91a4608b891a8a77013429d461b9bd206c477c41238246186a338c1b91b85048e35581231be1186e7e586ab1f91185e30b85ee89f3375427c8f648c2b0394226929e8bf32c1c70b8dc11bba382447f8e388adb3f3c0da8efa8a8b00fc0728670859f01342a24221831e088416745218d5636f21fbc0e314b10f9607280d70bd23942178d4a104bf1a9c992422f87ca1c5c6ef81c91de1067e30d8e88821f043c032c06514b1043e1fb8614817f0cc408793ec814306a40d981b51f89003e00784030002140422d84f109f6140c39f800509aa1aa4ac780a1017202dc0d080bf033e15c439887b92f92128441096cb0ec614bc0c39463064a48448ea839711ea17b408282a3046a08dc0f082b50aa21f740db86ab1ec907860a681e10076045c0d981b10f3638ec2848e3c83c30cdc178419f800a140c27d84f108b6140405086a9017e02dc05c82872b1e003c20180010e7e1354044814902e20fb40cf82ff053e0a6c15194d50bee105c0f5963b268619f4117875d0ec6))) (q (ReplayFast.packedGroup 6 0x140f7800d0d5252840f88717001e1cfc2a982e904aa0c8caed967d04321c64398802b272a0b942b881f508760bfc10e82c90b22011a0efc5e9154a2b941d89130808f24ec06586b1162222243f082cf008e18ac0ef42cf926a20bc48542c9800a0a1210ec0cb043a1e6214dc22102d61414069800503de003435494a103e21c5c2fa95690cca19b43b487310ae20234b3e802b07da1aa4930894a850b03042958627093a2cfa110c0d3294207bc006800f050a069c1f684fd0d5200140f882552cfa069c015802f272a16940c341f188c6496a0cfc713294213a4289876909821994a5c85f481a70034007800501a61414279812d0ec21cfc09e878f07a251dc1c1413d8ec21cfc2ea86fb07a2590a076c03b007e00e46a040d38ec207bc006800f0e7e0014354804509fa13bc1e883d312d20884a6280d308c655c2069c73f2dce0324046808907190326b3e948d0f19011600781a6801b1aa42528005001a003c02284ff033a048c02284fb027a00340b880250d520014064941501da034a022c0d3001e00140068171027a00943548045019250540d180ed02472e3c98640eda7061d9c2f48a9c81a70014006817107ce04f4012875f001e1cfc26a86a901a613fc27e84ef09f60324a0a82f32706067c37d825112c1034e002800d02e20f9c09e80250ec61d7c3b3800f0e7e1aa402281a703460a9c28284f3025a0324a0a82f30d0a4e0c37d80ab01a615940f883a3171e46c416f861681a705c400281ff0ae10326a6491c2808b140c0d3400d827a1d9c3548639027a1d9c00780450a0613fc0b581a301a603b400683ed004a1aa424a938302461d9c98780c8824718a414d9167087a4572064c3bf008e18ac06481230c1d032624980c908fa137a023c2c91376011a164c2c90fbe4a7a164c04d253d0036076800f027a011428184ff02d61d9c8e1800d08c60fb412e894d024e3dec6a984831edd049e0d981b11c7903b6007813d008a140c27f816b004a1aa43b2800d092a4e0c10e400d801e011427f81a302ea04f40b580250a0604b427985050ec61d7c3b3873f000a1aa48e193850bfa0d3430f84630cd60fb420082e923761d64006861d01da07b44c2803481db5dec1ca839d075e24da022c13d0ec61d7c3b3800f0e7e1aa40d3819d09fa13ec1f6804508c646ec931849510424e142fe866d01da14bc30882e52d6e252a076c1a709f613f42fe866b09de46fc3ac873f033a001430e840103da00d40bf8220808b00140ce81a709fa13bc27d83ed01a6049c26a91c3008a14bcb2b81a6808b18ec1f6873f0d524e0c02280ed02324b6417f82cd0d0a0b3c16489db2bda4abc36183131815011631d89bb0e221f6c34880450f35049e35484750a5e0094172930d024e1254b0893850bfa4f044a5412789aa0f640939009072617ba23ac73f09aa1aa423a84632376498c24a87590c3a46fc41085fd03da19ac0938401045600d4bbd8091202a35847ef8f110526147223ac4d523860f649c1812708ea17ba069c0d3261a2c423efc05116291f6e0d981b10bd239123e8cb631cb6053c73f47c98f9206b40d48f3a8f933e940d98ef2873b5dec1ca893906321a3c13686af27f60e7224ac4630caa17b40448024843b17a4814847f1ac907c62df8186827b003c00284d50d5207c40f0821d29424f2c8e183e7092a13fc09e83a5171e4eacb0d84b30f92067e7eb819e892b1aa4a5093cb238600140d38495074a2e3c9d584b30c2e1f262f4822f960e08bc72b47818c5e290a30bc6a9094a185c3b2c9592069185e2f489392046400c15d8ff2843b0f740f8419f843a475c30b819e845f06ec11746d188060004b1d93488d7308dc11989ce87231f5435c42f38d52175c32588b2843b2c6c07380df1ac107c60f8800f0d520874a50864b050a0bcc27f84fb07da0d5c368839107da1aa4a50864b1376077c9878e4708fe34da368c4d507b2407481b81cd1e210bce354821d05e618e6aed83ec8c6300ec01e80391a750bce10e82f307d9183601696d885e707c410e8285001e0bca295c6a9072a5df438287390b122272179c2f3034e140c35494a10c9600144dd852b0bd2077a295c6a92942192c2f4852b023215de72b81b51bb914ae182930d2efa21d4b62832f1c110f960d98f8285e7069c28186a92942192c23a82f3072352842f442f3a3ae0efc811903920363f8c78c900f09460cbc026835f2a510a16007828509fe0672142c00f034508763b0876503e2003c39f80050d520f841e883d3054e0bcc27f81a3050a118c32a80852c6a4cdc1c896c5043a2c342bb87d7146a0f941978e0503623c7a1f2c9f913d20f945044391854e1fc43f6428589e6141414285d72dce46fc0f686d0850b140c39f83d10ec213cc282896902d613fc142845f129e1f6a17bc001054e2ebc64f8cb5125e31b2142c3bf07c20a9c1e983d10ec20e34043808d08aa4cdc11982cf139e0e4421d8b110fe22c34b6287d7050a28d43c087df0fe60bdc2958577065e41c483a84831ad915deb638f568a5727e41c383e590aa27da1c8c21d0f910e364a7857085e7069c0ce85a509fa1a14a8785d72bda192c3618d2713ce31a20f8c00f0d5207c40f082b5a9421c4c8e185fd297219949c8422f836a3db20f8c00f000a07c43b087130baa1cfc1e8822109e604b4ab686fa8443) (q (ReplayFast.packedGroup 6 0x100c2508fa30cca1a0c2d494c511ea164449d82a50cba2bf2152cafb27362c2214ec00d059e03542b283eb07c6006c13386a903ba12b4be4861b0982001417881a5016e0a9414e8381071b1cfc25096cb0ec619f2178c01b04ce1aa42b281dd095a186c00282f1070348dc38b96e709bd099e354856503ba12b4398816f0e7e001426a920b294a0a9c02287690316518c297839727061e841918057011e08dc19b823504ea099c568834d0ac6453219bca251e9638a40de8fb2864709842c8890f011d006e002801b034a461ca318397067d04f638994d280370774398800503164c341538fa3067e4b3c9bc817f02f60c94332868311ea46d4bbd89390bd204f419b801b066238e415f911e85e31cc439f8501293e2084b21422dad7a08b2142cf571c62072488b41dfa09642bc1998eaa80ff01fc0ef80c106ee3edc87c81bf1e9d067e68d8c79125e2ef206ac0d5001a0b941f183eb29524d14046819e820f01fc0ef81071e46417c1af906e83bf1aac23583b1076a0c8c50e419f819e0334353802b014a562a06ac00d02de0f8c1f594a9268a116c22a808d00f2535c1c09689059e001406a81970a0a13cc0968195031223b409c968904be1cfc119833f0b22077c8e193510df61d7c416819f225e147486f419f839e0e3209cc985272a490433d81f081ab52a49a2845b08760234a6b873f0aa6001426a819f0b4a13f42778199031a1d3c2e182f1046604e48e193510df60e9c38c82850b2203541d7851d923a0bb44fa84a38762283209cc9cf043204e20cfd4a9268a116c21d808d29ae1aa40cf825f000a086426a8233139e04e609c81e1939e164402281e0833f1c4c2fc819e82735dec25182190bd204e21c0c00d02de5a241c08503246e06240ca84f30a0a0b3c39f800505ca52a4a6b83eb07c602349a282a7230e1c5c15a80c9051600ac3af80cb067e17a4416914d03863f421c0c00d070252a4046934501d614722b1d10706be3dfa28ec0cf019a0a2c0158230870300340b796890a3a13ec91b86a909fa13bc555818d03320b3c39f800509aa52a41f583e3072e02349a282a7230e5314064875f067e17a406a8591075e0e04a6c8ee68a571aac89c451d801a05bcb4482cf2952535c1f1839708b64d1491b808d04660bbc9bc800509e30cfc26fc59103bd124e7d38b4b1c3911de29794a088eb2c5c79e446ba9363ce21eccf4721d20d9c843407f95fa2b944a08a0f00fe2be21dfc2a508d5035606a8562875f3d5c89781cb1c610e0e0d282a728ee13cc0968382873b418c89885df22410e4e6cb9121090644b209cc1071d3204e479142cf8aaa0b3a1a6c6a926be18bc56a43238c4e0ec459242cf801a0d141f1943103ba14e49c580cf0ed219bca50805502de159404786a9095a13041f582cf0c961c4c8f442c9859227b2167d4310a721da433a94a1068a05bc00283230dca1bf4389918d059e0504017823483c3034c0f08ee7220e536489842cf867e0984b0081f3059e0d340ef838106ee0e341e383bd14910e367e0914b038a38f21c0c98b1c5207147d9434d869a0e0456c8a5510ba2b7a1c0c381076229a21c0c3b1164a2174596434d95ce2a9cbc78a5e867f1aa4bbd89292f1e24e2191c7690cde13048f442cf9f7644bc0e28e3085930bb4500421d876a0ec450e40d39d62430c85a83311449019e3548b0d2ef624a449c83b12f29003600680d300ce00341a281650db20514b0083dd0342130429c84fd114107c601a8865080104f62f4893921f242ec15f8e2c80cf003403380d38a6658a4a6585c30b4a0682033c00d0db20034002821d059214e49c58565068a1cfc26a86a901a607c41f08915027a5804a6289cf033a47fc27e94af070203fca7395b9001e22cc0338421169107c6069800d000a087416485390aca059402a86a929420c8c3b481f10cca4c4c10b802f0281034e0068005043a0b2429c85650982059402a873f080613ec28080d300020c8ca4f87890f1e07a443b935085930594b448571011a116c15a802f02850ad6b3e8713042904f63b081650e7e118cace82590caa1c4c19f94e7098204f214dd6430f71087600686d90536118c10e8761001a1cfc3548345122a47fc2f684fd0baa539a14dc00d0db200341a280050d52245427e84ef275a47a4af684a50d865dec68d421d843a1aa4a50829b056a192a14dc00d02ca0a6c0968140845708ac73c8e7f065e3a0214dc00d02ca0a6c3988144853708748e182cf0b3600143b4868705365dec1f682e90d62221c3bb874726e61bfc56c429b843a470ca508221853617a4110404585920114765833320c50b3e006816500aa0b3c2b2864d0647220c1f642cfac420682164c04506620cbc749429b8bd2041c23b905e8443041c834421d801a100c000850109e205940a2853723d107be0dd81b91c79011ea98804683c307841768a350c5e28220f0ca510c5e2952069c4030002140439f87612621011e3858748808b416475f833521d9003e028804f0096383a006c005001a003c0b88128801f0034007873f000a1aa402387670ebe0784022850509e605ac1f6945f04aa0c8c37d88dd06164d42022c6a9000a1cfc007800d008e1d9c3af81e1008a169427e84ef07da517c12a83230df6118c32993510eb2220c2b385c2808f034c1f6822101a60a6c0b584f30a0a) (ReplayFast.packedGroup 6 0x4d48d086f9098e13140d38353013a080a36bce0103923c5a35ecb89164604dc57e45b18b622c82358c6b105760afc6f046b19bce0af47cd46958002120c23e8bbc8d1711fc68c46878242183408987928abf2b4c2af8a3c8ce35ecc58c43858eae22ec8ca87771d7a16241c28a008ccb118c22f86c68abf1bfc18c82690abd197632e81b30362390232ecf69036e376232acf7d0366452a329c0e301ba360a326c45f274918ee0008449087a3452169c2d3234918e62b285672c8117c6b6485f11f0606c472a45f7838a37ea162c2c50bed18a609b8a5c87e30fc421e84288c1f183c35e8893036a19c230ec4fb2e95185e47d929c85af0b5cb66420982a60822307c1750dad08e611c9468813f131404f426f8e0609ba161c68f0585083e10791fc8a7b00bc29e42a18e160a82031c70500c517f639988f48bf309c447845f79c36372c0df8de28a2b5d7c28a8dcb036637d22f8c1b5037237622f3c5e714f917be060872b104909163bd82448bcf167c542457d8a8a45c46d5847f22c115de0ac814d1e99158eb778481090643ea2a2c5451b4611f46d345458902120c8ad451d8cca19b416f420b8416039407190de841740040739036827b082c09e44f181ca035c72744df81c6035c71044d39d6e3bbc3558ee48943432489d86ab225d0e861d083d6892b3b3c761832f1d29124e2d08b208727124c1c981af036a3bfa249cf911e2a070481e447788ee4592194c329208112463f68a612d823d0a23bc4911c99081609e820500cd11d64bd85f10cf90ac617682b088d7000494f8545087a342a21ac5a115090ffeb2584d287f30fe426943f78d2a46b2032c3f700c90ebe11e90968223044477d8deb03923f02088c3af022237521d7c1c3037a3d921ccc5a113350a9603c80750ae104460df8e3c812f044404b82a5219d0e4e7ea81a91f050e460d981b71b9d0e3608088fc845b537c11643839e2a07246ff43819ff206fc7c34337801a15a2194cb070aed0c8e04e80ba85e3161c2d342cf9c72123489442c98c3a52740f691be855f0d3c3d8834a854b0b04840429d8dee1bd44b1429b91b20d3a13dc71f0e421c7457b4203840600d2133c04d0fbd098622d96a8848b0e443ea9049048a42ea110c08d296d08768128c55096a2fba0f0c25d12990446088809683bf093c4b0419f8cce19e41574139898659642be4107893a2cf206ac6670cf20ab2069c66b276101fe33297ba80cf219413340458c761f4200dcc6108fe2ea2006c00d07d200340b780050d520b3c06a84c10aca006c27f84fd09f606640c68aab07d60f8c0ee806701a624fc48482592aa20a9c332866d24820b7c0ef80cf008a041c24940678e62130439f800509aa0a74033807f074e0ea4a6f83272482485433686750cf60a0c98987690f1e078429782a503e101fe14e87310aca130439f800500fe556c3c785d526261ee4332866d06520b7c065826109261644178828480ff13541c091c304425dea033c29d000a55a48c382a70e2e0a2c278401b801a0f8c006801b0312140c28280d50aca0b3c0b780050d52019c06983eb03ba586c49f89092aa21994336924105be0cfc2c88aa515ca5e3c52e406781aa003400d8189032a04b428185050e621304167873f000a1aa414e806707d60774b0d807f074e0ea492084b3242a19b433a93130ed21e3c2978139054a164424987d711a101fe39884c10e7e01fc3c785d5053501fe14e97c90e621cfc35491c30d0a01fc1c9821d0d4e4e2c297827b019a4b64052867d033e000213dc2dd05c6015c33d827b04fe07c210ec0cf09261f5c4f68a3512a20afc164821d0c5e394203fc07f2ef5019e39f918707d60e0a00dc0d50e62159426082cf001a05bc39f86a90c360fac1f181dd2f9212b400d893f11ba096411b806701a61c4c3dc851310ce179c0d2839901560e341d1950e81a71254b6f409f8e260ffa033c1dd000a135414582a7019e062c8c3833f0b22011419b87a080371aa400680d50aca05bc16781dd07c612b41f5861b09821cfc002801b053a019c06981a528c6124c04f955b0b220b7414283af05e3001428e409f8d5207742568005008a0c8c05d802b013e08d435382e281a71aa4256816f000a13540c5930d0702556c4e7859105ba034c14282f10a390e06022832300ae023c11b80d30fae2802069c47501a5041e3eb82c880cf006c00680d503ba0f8c1f5861b0e7e041c03381a507020ebe920866d0cea24421c0c00d01aa0fac00d8005020e556c1f181dd00ce0694a31826080cf0014aad84c1261a019c178c17f02f64e54108821700ee099e38983ff0069019e16e806684c30b7419f410781aa00340b782cf0aca0f8c14e801b03ba0fac2a9810704ce0e9c1d492410dca0bbc90a866d0bee100c13080c1011e251c390868b250d099e06a800d02de0b3c2b283e300360a7408381a528c607741f5861b0e7e099c35395731221041e0ee83e307d600149868107272a35e411a8261011e0a964a380c12ef624e41bb8705267226a2083d30d020d0a7623b9382820f5f24306861b0e621cfc00284352c3e1d8c13395732a1e1c4c083977a84cf00140efd77b072a2c3449c81df07822704756401b8d52003406a8565059e07741f184ad2f920fac39884c10036099c14e9379230e05fc0bd832505de05d40c5930d259e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d441b1908e90bb217453143af84960eba47ac3d906be0d7479343679cc23a741b38eba91e313042a644d9a276419c89284d9125922ce15d88b291a3423c85e82bd1c5d1b7e3eb85110dbe58aa461c0d901ce38c23eac6dd0dc6152a247c13116b5122e060813112f225f4449447788ee122c2478e4a8c232344461916f08924562244c7d50c22122246ec8ef0469234622588d0841308244ba88dc91db44648748737223d2376805815502b23a2a468c445089a457a462d4c523ea484a461c447089e4572460c04d0096373a45bc0c115a62a9409b8aac91670afc70548a1818204c453e489f8c4e18bc548489da126446c1608e349127112c4e948878986143a43bd5591c3121d6ad480c082af055c73148678d461cbc17d44b18e0a12c242cc62710b11ce637f873890bb29e453b813714b50ae618b82b8906720cc58c4859afba216448644f7adf60d6427b4851a3de2314387470b8e164c8241bc49d15d9180e3748602906729bc95c8aec8fa71be43e9482b857e0b0484148258776447231acf8b03823c2a06ec63501ba4082402c2791f1a073477847f781262a5a3efc03b27121c9a3edc24701b212d23ebc6e10dea419400047d588ae584449f47d3918a0eb22c2c5850b2d1ece7dd9117037e3d5a3d0c03b007234fa301c6e10dee1bd4301479387ea227a14bcd3f052e359a3c5c6c510651d1661a871983862f3234ec69d0e323d9c0de8e3e8e3306fc0e18dd68d071a0c2f581bf1bb50d861b082732b0d1b36123882a8c93037c12386708c8f1924323808e83cf079c460469d9bda3f0c0e48efc8d07070c2f5467185221e2c29244d78206135a32cc66b0ce61b1a31ac0dd0fa917ae7218fc5037a3daa2f3c45d127d179606f80d91a61167e0a881571cc915b672981ab1fa51516027804b1c29135e1988a0287cb24f409d897687570f940d683aa87cb3f140db8dee81bb03741f244c5860e04621f2c0a11e0206ec77b43938cda19d436342798382071c78641f393ba0a7c015946481bb06b40d48f6a81672bcc6df409d8166027437b86e10dea1bbc3748603109e171494e8d22816723ec04ec279013a2354427409d84f2172404e83a90342068ca6595cf0c1d027613c85c9013a45cc81e815b03e6063ca658dab1f0603740ec87b3252202cc1e781b322a902ce81e8dab01ba532c7c19137016625743d082910232439a059cdab050e02cc049931f1ca907ce81e81f3079e45549de83e483e7069cae792430be1027613c88d5013a07cc09a929c83e709e404e94cb11aa17240f98392877f358c5788d3487272e1c3f8820b076a40647ae81b3223a0f3caf484348417168451842059c863dac0d8902083e702740c782790b9209dca8b81f31b361204241912f040a44920f9c279013a063c10594cb02fe235494e813303e5082e3a183cf05fe4d8c1f682a701a601fc1b093c683e710d40688b870fe209e413b95170b9212943a2940b117e21840f98545080617941a386830826220c15641f383e60cbc15383e72d8908164c082a701a601fc9088804813b09e446a85c9013a08140d39243253a0b5c92693632b9d027613c817f11aa17249e4871509ae19643fe809d0416179c4128b4d15de0f3409d83dd1ed5082e9d389530989027604e929c840b09e446a8205041653a41da8ac50b3e2aea105c279040a069c2e4924d26c6573c0bf817b11aa0c8c3f896cf0106050c24880c10eda1aa45c780452d8a0df419883b50fae3a32102c1a704f205fc0bd88d50b9202e4921929d0a1a49349b193372d9617ac02e929d050e1d0c060876d0d524f7c18683bf0922082c34e8f55040a0ca41a3801f0c6a188c31b8045134e483213cc55f04f206842e483930ce23ef480c94cb03523d721c9c5c904f215b40d091a1253a0e4a338c279034217243388393a9960e4a338c5c904f215b424983b10fe115b6b2485ee870b3d747de81a9203109e61c2884f0ce209e41c285c90ada4a743ef91368adb09c409a856c8ce309e41c285c9109e1fb489b8b87226e124c0ba83c50fed09e61c28279013a4a7406088250ffa1b343e98b4c84f30e1442785c904f24a7489b91730fb619c438c97931dd6044c2728f8322c2147cb39916c84f30e1413c876c8e330434a7187a084f30484306830d0d0209e437187130f26482c03f8215031e02349d04385870a1db2338cb1f07622b0232ec92907625df21c2c5ef02ea172432e94f10abe0e14060455fab062dc42dc8b44870b1fb42af87ed070a19c232ed3070ce619acb2c830d01a6239c0c7932d0e3214321c1c65d07065ce2417c13715f120b635d83ec87930f2445b8b2a900b564c4198033010a08522afc55f16550e161e283848fe3168456247ed8fda0ed495347ed955a0ecc50047df8ffa2c741d98a28870b1c6c1c247db963a0ec455d47d7823e038c8d546cd8d9a2d523eacf93037e3c5a3e8c28d0f63381c79081b11fc11e86a6585f084f309e42b6c56d0a1d1e4e340860d0e32143413cc18f021a0ab413c81868f1f28441de8a1e8f1b286c1da8aae8f13189c59243c38886458a003c3c3000e2aa23bdc92b29651dde0c7850c8ecb116422984008ec301eca8286f909d6165a07ec0b901f91d3e37f94188e571c6ca76873a8e335444ac986c6898b4e9c09a84c50a1a4ea444b4203898617242c9409da74e) (ReplayFast.packedGroup 6 0x175c37094c12c5e25743eb825308ae1ff44be846b1665001e00395e1000e0fac003801b023a066c0c8823d28be4974384830b05fe033c445423d800e006400d811d0336067e0cf86f700f6089e3f68954823b277c000840313b627845c895ed07c204740ce892f05e20b2c4cc84d50fae5654b1488c9126208f448983130d861314388411d93c22e44af680010806276c0c982272b2a23241a486c3240a04740b2853302860dce01496ce823b1bd437b811c869333ac6348cc91902302c62682cb1332090c3ef42278dee27841a795ed0fae1e8a00dc3e7000f001c0cb801a825717542eb8a3511021e04520401b800e19bc33b86670322006c48d95c509fe19942d3976d0ed9006e003819b130219e433382ad032200642cd85d50bb6089c00d8a7512160d244ac87450d520dcc10b8213025602349d2888a86e719e433382ad000200fc20185d505ee254c4c589a7146a483402888628693166c003819b00320644113801b14ea242c4c086790cce0ab4000803f0baa56cc52280d505ee284c4c589a7094a1aa417e920d0fb2056c9488c490a4a2efa00dc66f0cce1b1c3a286670cde1b1c33c82ad0baa56cc06a82f712aa284c4d3876d0ece0d2400d815b1892345c29a8cf48693175c02788e511c2181447442278baa175c32586bf0cf2199c0cd82ad0bb6175429185d70c96187c2cd86f70692256403d89530036013c1f6876b07720494113891f164a238493d89c28693175c2ea86670cf2066c156962f08ae2914129801b0db21eb2129c5db0baa148c1b989328037258c4c0801a81ab19e433382a90002100c2ea8992800f1c64aca800108061ba433786f50cf21bdc37785d50cce175c2ed86e101aa05bc00c818d03320ab42438665122a0d2400895a1111a5174075864d042e023c36389a5298208dc12983e30ed657b44aa82df000e2ff46208cbb02aa1f7a243c6790cce066415686f70baa175c325817105cb0d4c17b87ed131505c637b85d50bb6249410b40d58e320354333866f090e1b1c3329585121a067206ac719090e1d140b8897901aa02dc0c98555053905c638c84a5090e19e42ea8667055205c40ce82f712aa269c2ea8a350b0e05d43b685a905e200349cd8a3282e3064c33c866705521c643a2817110aa14cc1729457017600a44d948558326515c1fb44878e3256542ea85d708c6192c243962f122a08dc9db8259002224ecad084d52bda0f6c4d2831312422fba38cc719033219e433382ad0fae1bdc2ea85db07d20d3c10b89b48e331c643a28855121b161ca6848558cce19bc4d087190e8a1b1c0ce80f510aa515c05d802907ee584c0a048558e321d140ce86670cde268436386f7069e17542ed9205042a0234ac24745921a1db238cc7d705e226844ae819d07ba215453a890b148a129438c89792b020a1c195956728c656b43a28c5917de249c61a47198cf2199c154945724fe2b843a28c350e32316a3a2c95d000200fc20182cb0efe1d143cb8bfd188256acb164855934206741ee87d70cde1bdc33386c70eda21541a98979016e169c14e95372a692156333866f13421b1c00c819d07ba19e4ac082a90fae19bc33c85d528ae0b8c42a49b5abda1e8a4d0c5d70baa192c00c876b0fae17ba3a2c745035a06dc5e54951987e06bc672493392a224cc63649279342316a492c979069d2486000803f05964a7a489c00112d2346a312c3b30c490aae33c85d50cce0aac87e8a34921f32c464b82bd17d10d460008c730bbe33aa1a0c05900ae015437b85d50bae27841a895ed121e24844938341141633246758913181508f611e824b047e321211eccc9047a326248fc5d50bae247ca1989248c9f19e433382a90002100c2ea8ce11962349463e88a70c9d1086000803f05962664210920d17e926ce0a183f6934f0a341488baa934b000421e84451a1526660a9815917ed25a623f8bc4919325a44648a04932b08f411d8c9a9327313c952922d146925c602a8970925f067c00085d5125d262e00085d5176a31cc5898cea930b01e403984a693030b2c62980df175125e600084030cce176c12b80c692eb0b2c63080e718a5102e00085d512ee102c4c9497180a60fda08ec11d01620fda485c90b0001006e000803f253e006a4aac00119b211fc5da495392aa43ac1208c6e8f5b1eb44a9495992b229ac631496980a2012c5f04963800211142238d1692bb5754af2492f989e31645d4892f18d125660ae815b18a925568758c9a92a7318c0a88c0e92a3090411d8c6a895f01e403984ae929f030409889b48c0318044ca494b8182269431189a8922b19bc3338914927b01e403b8486927724ec62a814f181d24ee0a68159182d24d63509324910f130c9bd8886925b299c580491d849608f41219046923713fc2b449158a66245233ecadb0d56043a053c0a70cf91f26225920c87031f241c08f06922b19944fd48a181f247123aec91512361d7478547dd9c8a1f7481141ff811607fa42ac0c10262228459b8b1d16b621545ab491b836606b477a4915a0223d440d48fb8891f123c060452b8a56431a486c76707d9242e21e84471a1924267178f51037a3ee218ec44d08960c7247fc56702e523f6123824120a923d611096988a5714ac89648b386c2556a43bc8b310ed152e260961f03ea152a39ec71b2a321cf21ecc8f507b2)) (q (ReplayFast.packedGroup 6 0x186c6638189032a338462586491781006e1f58007178233846588a71009100062eb86ef000e180c2ea8023000e0064000801b031206546258bc10d16001c67085d70baa192c35480ad106a32c411b804981be19c200dc0070002006c5e083db0d15006e0038c070bae175432580190316312c67095d719620fa41f1876b198e33e409283cb09ad00662eb801900ae016449e801b277226a200dc0190036175c2ea894a804349941cc401b803224f402a8053186606c45f5401980d2012400d8021000e186c09a88fb0c3e0064a3b805a80d3176c2ec80070092006c010861b025a00d409a88fb0c3e02dc00c805b8bb6175410b87ed06a20d1a00dc0490036000402d845f00d256142418bc480d30f6c02dc01b00b60124003861b0002176c2ec80691a3604b409a803512d202dc0648cea80d3001c30d816b0baa175c93b864b227e118c49f812d026a1a542ed85d9006a001c47d866f0cf202c405b801905c21dac09287ed092601c421a405b8092006c99f93b7229e016c43c8d1a80b711f40004049800e006c024861b02d6016c2ea85db0bb201a41ab8073025a04d401a864f016e085a039c007178201a4000801b0092186c0b5805b1a4a112463282cb007e32c403995b3198e056403b8085049a586c64b86a9009e1b346704077800e186c2ea86670bb6176410a8213025e231a039c0070002100c45382aa80d3001c00d80490c3605ac02d8c65026a00040038d2508920b2c201866f0baa199c2ce86c728be0f9c4538c7d198e268c4d6405b800e31941658001007e17542eb92770c9644fc231914f19621aa4b17893f046e09646638c9702b2013c02d920d263a43f415995cf121d016e0038001087a11146878a751a310126003801b0baa175c9db914f0047253c6924021800e185a00dc0070bae1bbc30185d5129e006c37780070c06185c692401b87b61bbc00386030c2e1bbc00386030bae17542ec8c651a3a3464165815b00365a3422b92570a2e498cb178c97132a122a00dc00700021bbc30180c10262319423f8bc10dd21bd400d8b4d0a9a1a7c62581ab28c62fa200dc0c102621bbc0038603000217545ab840518ca34740ad8d0f084a11fc5e08701084e1a7c932930116a5004649e805900aa001c37789ff0c06004420587830b46008c01085d511c626343118982802327fc49e805900ae015400385d71a4a325c68784270c01001e0038011127a01dc33c86f70baa199c2ed8197033206348cf83eb055a084c1724011800e01cc03c84a70cce19bc003893d00b6004403c95c500361b1c1f3811c803701d403c85730eda00344d74011800e004400d876b095d006e003805b13fe006c2c385c0803725c40034011800e24f403b866f0cf21bdc2ea86670bb6006c3638011033606448cf830d07ce084c0cf40118cce19bc003893d00361b1c02a87ad00b6016431d801100ae0124000803f0fae0bc40ce806924be1e6c1f383408037001c02d805300aa006c06a83e7023a06441fb40d580aa1eb449e80590022015c0248001007e1754ad6846b05e5016e02c80550dd21bd43a582a50a36264200dc9ff127a016402a85d50bae265c4e489d711021e0a003c6f70dc21bd400386e90036064430c81970336016c2d3813528ed016e37b86e10dea001c374801b0322186400c85a7026a1fb44a88c588037016c1f5801a80b719e437b85d50cce016c15680d502e20bdc1a980c91315035633c866700b60ab437b85d50bb6148c1a983db12aa032600c87ec80b7066400dc05b000e006c06486e90cde067406a89e1125e26649c7892f0002100c3b684c5060e1b148a28ae113b656c449040d587ce006a064c00108061ba437a85d724ee02b493187d708ae03040988b590a8e2ca45a68423166d016e003801b0326016c06480f3047a1f5ca2b96cf00520c3c31c969707ed03262ea85db286e277c37b835307ce57b43618d2718d206bc626405b80360c34003801b0dd219bc9c7876c8037000401f86790baa199c00d80c9055a26040b880d505ee262c4d38a3500b61124538812b0bbe1aa45d58bf105fa054c3ec8ab316a1016e4d380011902302c5e294350482016c0a9896d08121e42064c01b000e000420186e90dea1bdc37785d50bae1b84113834f048a094c0b880c906aa0a1c0468193016e18642d3885b053a13543eb80ff051218ec502821d0d52108462c8bef18aa4ee41988acc843b18ec3eb84d50002100c3b694af001a25d4210821c84a7006c37082270dee001c374866f0dea199c0c9861904a61b1c07a85a710f21f5a129d5ed0cf2199c15486f7069e000420195eb0d8632d46758c8106920a3446542278036001c374866f0dea1bdc33386e103261864129817104ae02dc05c85a7053a1f5c00e8665044d094e37b86e10dea001c37481930c32006c33786790cce0aa412986c701ea02eca2b80290b4e1f5c8ff83f684a7001c374866f044f1db41ee876880370f6c00c801b0dee176c2ea86790cce0ab42918353044d006e00386e90dea1bdc2ea85d70dc2064c30c801b04b219442d384630fad006e37b83530dc21bd400386e9032618641ed85d70baa192c2cd801b2bda254c3b583ed024a0ee448f8a3b134a094cba98c6684a72664490423d8dee1b8437a80070dd2064c30c85a6803719e433382a912ea000401f84030baa) (q (ReplayFast.packedGroup 6 0x14c02a899b0e0626442dc83410276251a03ac3e500ea016402a8079081216ac4c88731041e587c2b9440987ca10244c89303018110263b9820e87cb26fc1f284ab12dd0f9603a807907ca083c204857287cb1ff44b783e5081310244cd43e580b2014c02a898f12ee16dc1f28340881316940fc440580ea01e4006857283d752b49ce81eb0a19100e23b877c85931cbc164426f84de2c921fbc27111b204ba024c5bd0d2e0314024427584ea1d4c35094630d020c0461481e505510f6e1d989f487571a9c1e99152873f15243ea84c1218a4d021ccc1c703823d42093cadb024e13e217ec0870116023417e437f9f8e0dee7b681bd1c890dbe7fc8e1b03563e921b0c91909690d6e7d88f49037a389a15cc2b90a724eb21abc71503124f4a0b4c10b02864f9c0b4435385b2079499e41eb8a8e1c4c0f5412984e204a21a8c161256d0d3e153807f01a60d820b4c52d02d10d26230893e868f138c51f43418c86376a195c32702f64caa185c6a50c150bf60a0854a85ef08fc0d142f3826623fa172c1b10d950b0e09d80a6857305c48ff426d84da0302137c6270c422cb2136c1310035083e02a92d0808f05c40a3401b808e29f400d8b1d04da28a457783c704de461c1618b5b041e2d7c15c8b37263e2d349de928084df083c5af801b07a22c72136c26f04da2aea137c01b163a083c5af83d12e8a03043b58b5b0572083c5af804714fa006c58e8aef05ca21645ac426d80362c741368183232622c442f82c304de2d6a161c20f05f909be060801b163a083c5af83d1008e29f417696bf05725e645ac426d8656006c58e820f16be0f44143804714fa25fc577876b16b6030442c95d316b211b45ab420f80362c740238a7d079a25fc107859b0b4e060c47985a90191083e00d8b1d12fe235494e897f00362c7446a8b530b6a011c53e83cd01931d3c0604049892e1fd4b12404795de011c5af801b163a0f2c1e7926916a616d494e85a71171011e00d8b1d24d20e943b58b5b0572170a00dc38f0bde006c5a6826f0e620d0451480c115de0ef417b8b5b008e2aec37f804914fa09b4185887f16b21fec3ff86a3041e0b0c45a82e90e8e52942cd888f2539012639883d325a64e2cbb08b570b524e6c5a9401b868228a457780c10e420ef418d82f716b6011c55d851702760cdc00d80490cbe09b437f8a7d07a64b4c1458f6716ae086c317836f1eda1f9429f88910a323d8a00dc0c105ee2d6c59b801b0ff60d1c43686a305e5006e59b8aef008e2aec28b83411452012409d83bd06360bdc4bf801b233605d45a980c9069249ac2c9859507ba13442fc43498ece2cdc5ad84a5093a3d92064c5b901821bfc57782f716b6166c064874716b2219c458434795de030437f83411452011c55d813b0e420ef418d82f716b625fc3fd87f90ffe1f9c45a84cf06d61d1c10d83710b360a2c53e830b16b21cbc161820f05d25b543b0929c8683030457782690dfe580a185c0c115de0ef418d82f716b6189c1ad87eb04de04ec5a6426f808e2aec0ba817704de2d4a17bc2f705fb1dac5af42f78ea20e3c2f7429d81ce0dfc4494047a9d622a48bd804716be0f1417b40478ed62d6c59b80c10e0a127434683b1008e1d24bc78627116229f45ac86a707a61cbc14e94a085ef525c59b42f3912a2d6215cc0c102622bbc060813107a22cdc346897f0e621de43d186ff0e420c5c1bb82f3116222bc3fa87e710ae4a4cb7d861f16b25b9c9c186a329420ae410d841f2a6e16a41b68b5303921262179d1930e8e28a4933929c85cb04c45778b4d02762d4c25b872f07a24ef417283b515764f4cb7581ef02360ffa172c6ff02621d247a88c19115e0f1c3318a7d2dd62aea170c5c3074900069b8800085970b2c4408a990c5e2a6a165ca95113e2a4a128c6ff26650376b67819c80e30944b4e402381ba01c401142ab84ee4cac0c997aa854b16d4928429d8b520bea14cd20108a642fc96a9748814f1c8443440018002029a144c00110a109e6000868684af000423a4253800214a20c2c001030909360008810848b00042c6423f8002244211ec0010a85089e00087b8843b000429e40ab800202aa10bc0012be908560008d4e8427000444c41ef80021c3a0f3c0011041067e000963e82d300040b441718002539a097c0010df504ae11f89d2824b1044109411d836e3d2207dce271c1a0d8c6e840d58476090482240738eae502ca11807281931bfc3a388af10ae1a2431384f70c0902b638e80ac816746242bf40b181665b0a056c6892fa5028619484910cfa1aac0f7865480ef18d40d781b51de9008e06e8023100a028477b40738e4a2a0a038c1bb100901a60348071038e06ec0e78dde80e301a41d58f9303863802034c06900e217dc7c64071835e06e46f340698756408202dc1750d05015e2c29176809320c43694023835e09e2010c0fb0f15006e18d839e80330a640f340118e5a1582003c72106f500060038019003601e403a80110ae6186c000818900410046008801b8032006cb1e800711f6000400c929d0c36065434a401b8002001c47d86ef0c064a72000c019000e00040118d2500921aa402b8189032a006c62540578002001c024801902de19bc333861b0ae60fac33240498046001c2ce8d24804700640b780070baa175c325927708c61e943548cb12c5e) (ReplayFast.packedGroup 6 0x173ca188517011220641f88cd30a6e336c27294ab0a69022601e8351187a040c0048ccf007e174c2e888010a6a336c29b810b19a6139c0288cdf0ee202540cc8bb2807b315c01e8cdb2c02155461e81af19c500f636c8bf90012333c035844709ca110c400880710821e7c2ae962d0a2e0392018c4d50ae5002636c808919ae00f464e85cf0b9a00240b09431271a02bc40d87bf006233a4124844d0d5618f2018c029005e00c45fc8b9f029a32dc14d824703fa182463840af80124e34014802f006250c40b080af187a1b645fc8b9f0f36047c674814d196e0a6c304956118e1053626684670086067c3998f54823f211400494310a2e1b645fc803b007a32740448cd701ce01ac124844d029a0be466d4009807a32740358c5700121edc08f40098112335c2e8880900124eb42aa85170a6e338c1f98cd28013202436c8bf918ae00ec0448cd7007a327403585d10b9e336c225800919a606042148cb70a2e54d2004c08919ae336c22580af0db2002466d8bf9187a040c2f9948e815f1b645fc803b007a32740448cd701ce01ac1a893312c02490c62b8cb719b6145c123844b0136211c42287c11016142492f81fd09da334c0278c7119d2321c0f294c68113022466d8b9f23fe0ae401885010829022622c803d193a01ac0b28c5701c602240a986d917f205a40b18cb7048e0604669967309aa02bc9f68c71089e1e4c674418181c60144220860682d31b6404792b701ea06720a9c03b00722fe45d9815f01ea023a044c237011202140b28c5708b200f464e85d30ba24adc0a081450db230f401480ff022a2fe40a9803b196e12644298ce9190e113c02780cd0eea2f5c04c876e82cb116401e8c9d00d6174c2e8816111b60d4407c8237187a50c49c686d9005203fc08a8bf90076054c65b849910a633a4643844f009e03345eb80d9013222920a9cbf9005208dc2e785cd02a633a412c834918e2321c1998cf305660af40658bd682a72fe40148517187a11645cf85d10b9e113c276887110e6205c3cb87bb0852162c0fe8cd319be31c420e821c81ef1b645fc40e5a48630f201ec021007902be12181fd28d61ea204dc06b05f100f607b803d0136145c62b8cd719b6112c0728cdb18ae01ac42182f8813703dc62b809b17ae051c08981ab1879026e0578bb301ee315c04d87231996051c08981ad187902bea6580f7015e051a0a4d5f919a502be0579458807b03dc62b83e7196e335c03585d30ba2059422d803d19d209740f0842717ae03cc0258bb30072024c0a48143299603fc5fc801709aa15ba0a4c53302d100f60b280e500d6174c2e8824b089a00f46388255011e25340798bd71766012c01c94cd01260534510876e807b092c01e814d2c42532c61e8bf9030207f207bc3e7196e03dc66d845b0916108c0a98ce9075e09546438c71275a00f42e785cd02920534112881c81ef03dc0b083e7196e335c03585d30b9e112c22882f5011e321c11b825d04aa013c6748c7109da00f44388849101601bc3e184bf01b6088c5d98bd7056656ba228c44b02c217442e7845d08a233a466984ed2d0a21c229ac447088507f62e985cd066607f2281c25d084d13b62e785cd0e6e092c227863e888717442e684e5081905a60dc8ce282a7093c211414d8a6e334c028806b0292110c97041498ba2173c28b853719a6110c214410b8ba2173420684ed0876334c29b94a880d714d462b814d1832054c5fc810b02b232dc0ad8cdb00d605245cf85d10b9e1734a6581692906145c26a850319a65864667453587d232dc0aa814f17f21b6460c452d832a2eca294c1891879149688e8f51039638ba291d0f70396389a28dc5eb0383146c0e281c11ba1146e6f381cb1ded0f361e683cb078e2a3a1e6ca5d079a2c12144c3d10511146680f8f5b023d143e9a0860b11e1005e00b95d0898f16bc8ef4493898e0c9c09742fb850605fc9204295852a2c7c39886a707a61dac9c5976101822c6459385a909261bfc17d945488f71324bd88052852b0304136847b052a2c8223dc6ff283d0db6a6593ad028e0514378850f0a1a00c4045939e85f7217c17d87892de50a5614a80050ed62c9a14acb19052a546c58f42958ed62c9c353849d0b7211a40608aad15ca1c7c23d8377129204ec592872f05f61fa4451836d052a4a4a27fc6d903390d361a680c089f30a9ca52818b0b2d0d5e1f483e306ad13de3f387aa89d71c1438d923e89c7194c80080df1ac50fde225844f22cd05c60b8814080a7014c1fb44d780a624020b6c05302d90a26029828889a3014c3e944c580a6191a02bc05300ad0276029809c84f3014c13c429b80a60a6a0f8c05303e1019e0298066895f014c47c449980a62732245c0530b7510de0298436890f014c275447780a623da23ac05311e511b602988e688d7014c46b446180a6235222bc05311a5114e02988ce884f014c8bc442580a6220a211c05310f91086029887a8817014c435440980a62192202c05323cd00d60298034811f014c04743e580a61de21a0d5312301083e0e48f0083f306d46fd4053930a014a03ac5a30035014e060805300ea1db43af85a90eb226bc4d4896f03f21274234847b132107e63fe89af0036101426085ca80eb01d402940798b4a1b5203ac76b03f2534402cc5a504d901562ac929e80a725bc1f2807500b2)))) (q (q (ReplayFast.packedGroup 6 0x2661e58098838f1a9c0e3429584aa5232112c189110d05162df814483f708940fd401380263c246fb81c9200d0a065198a1b049228ba139c45d0bd909862b18d8d21fd06160c2900484bb1c043828ad684b3215c3f092932d4a047a0f1d2170c8253bc43781e3065a0df414e4081879e0202100c29f120d03f615480fd0402023a12bd0f10ece43a2126c29514c9051639896590289092618d83bd0491029e2c487e5014d092625b91a9098e12dc884420f90ee23420a6c68f0d1a292a063c0c70299016e02d851b041e37ba121c6a7242504760db81ad1bc5004e00981b1023907160e28de51f6a06e47c441c5838a37dc0d78e2a838b06ac0e2900c84831b6400b836c847713c481b80db1c0108e61de82c2846f3f1c7e086ab1f49089e51e80c1141e04dc50c42258d623e641608de2844729943148a8e841b083404a808e806300c401a42158b4e0e0a063c82b1c2a0aec71040318062031a0f8c67b05060a040f841c784fe093410a82e2838307040e681cf038e370a10ec1cf039a37620fed155039639020fdc6b11f4901c6042807083eb09cc1568669069d07ae41e905b066a43ba0cfc19f04ee062c1f1924083cb060c23a419f84ee5eac3b6807f07a2067a0f0c34d10e906d6080816483535b0c5798dad036a02c20cfd75d26f1066e92093d312f50616b939016830344ac39b913082db09b40b494cb060e0fac1f0876b0b92157c0b5c3cd040905a62b38565081505969df83b682c3148c7a44153a99650840ce40df81be036440f40df9c32037c697414da13a434415e8e428293487448e90f8828b1d0423d41258d460b2204ac713012901be046806e823f1c1419c41178e021d6a085c44107ed04263a1849282070a9c26c40f980961f6a07bc257043103c6379818481df00a410e40e782fe00d2072c19d05e2069a070c1830b8d02be57283b3141d026604c83b50945026e50783b5154902661ed8aa2812b104c26297b680d70d44035409394ae0ed44f9409187960ef4558408986ce022475083631cc902261af835d1cb901be38984132cfa470a036c6e5083101ae1d38327271901360268f5d1f7a06fc88e404d87323ee40e68ef4808307340e78dce807f05040a284cd022a089a01ec2cd234900e6ae7819c80670a3c02040318066049200bc4c103d500260048031199e116401f956518ad00260048c19002e315c0da8ce3007200f466f858703664784665403d807a024c5d9403da8c6005c62b800901e2306201cc01718ae00240368c18802f00c4667803d19b6116c66b80091832013403585d30ba205bc0378c3d0212005c5d9803901c202543b8876f0f2a02445eb80eb011e08dc044877f17f210fca3c85f319a5024600481bd183102262e885d3001230640378c3d0212005c5d98039009a02543b887c519ae03840188ccf007a336c22d806b010a08dc3bf80e5089a33a200bc017032a2fe200bc06f187a022426a8016811300c4667803d19b6066466f845b00de09849b285972539005e0048c19009a01ac2e981090076174400b809917ae0244b2f406f811200f466d8031199e01bc27d8cdf0127120466b406f8062333c01e8cdb02de5d2a01ec009183201bc62b803d020204242948bf8807b01bc62b80af19ae112c0048c19009a174c2e8803d01ce30f40778bd7013620fc3b78093011103be0378c5701ce328461e40e7801230640df83e3199502be01d80390a5a2fe2044c18b176501be66b844b015e2fe40048c19020200ec037803d291e13540188ccf0012306440780892ce6334a057ccd7001230640d48c3d0322337c0c78481176500f60188ccf001200f460c40898ba2173c28f8428807b145c28f8148806300f40188cdb0a6a2fe4044803119b617342e8803d088e10342708cdf0a6a2fe40cb803f18ad00c60188cd7015e58f462b40af806200fc66b40318ba2173401e847f176600c45fc863309ce337c057819918ad02be2e885cd007a11fc5d9803117f218cc2738cdf001230640c9806d835230f2018c03d0ba217340b5803119d2112420684d510460222018c16b007a17442e6846300da00c4206408999ae11fc23e8bb30336337a036c16b0ba617340368445087a335c6698453193a00fc62b80af01f21f143aa87bb18e207ec147852c807f002460c81a9036230f44568bd6807b00fc0048c19102620343e3803d18ae022421d806d088e11142248cdb19ae33a40738bf901ca03bc078c1b117ad039e0048c19009a174c2e881010ede06c4048969b17ad03960048c190ba6173c0b58437127e32dc3868c86811300f462b8807007e01be0048c19009a01ac0d481b1036630f45eb8ccb133e3274071806f047609241208c8719d20d4c638403d901a00fc04480e519b6139401e8bf881cb039466b80e701e211fc5d940e781ca335c0b788130f8e02bc04484d5101a205c01f85cf01ce334c8e383f081cf201c40980091832013403585cf0b9a11540fa823700de036c0738bd7193a078417a846b04aa33a46438cb7044a31c2072c16f0112135441140af801230642e78447088a112421e8cdb19ae33a4669816f01f20d240b68755190e32dc11c8c708113201c3cf80091832022408b8bf88113203401f803d8012306402685d30ba206540c48bb3187a0254084876e801303dc01e8351187a040c0048ccf00d6) (q (ReplayFast.packedGroup 6 0x1b0435b8709026a4fd41a586f303d200c411f829b033903be7418e7b058236c2065c2d7018f5b1419881a880770cc401d81f90ab609aa01dc03b253d02161db87cb2ca1018612a820080bf093c08986ed03da26ac4b08a2326a5017679482bd1ba1014656083b51459013e3b294b2807b0a440da4039a63e008a019cf5d223a06cc80c40298db215e401c4003809e1b2402782d9056600f4a31800300c200a48688da119ee4472014c05d009e0b640198029271a031a014c05d009e0b6416a802f0052044c08a80cd075a021411894a1079100ce0288553009e00f4a31805d00be4cc40b1932f2a6a1b64364802f0052045416a82d92aba597c1d694a10e6648041e48cfb21a236847e2902101de00cc094906c80a3032c027803d28c60174001806100a21b2415980f9068a438c6d48103136241e2081c05d00a20184001804f28c600f406586c9056603e41a290e31b52556c143952281f3436c6d29523050e0a3caad90728197013c01e946300ba014413886c90566032c68982b922d1032e02e800300c20d148718da919ee44ca063c2cd07d90296305822902f1013e027805d01a2033c014952e809f014402790a528c635d406380cb2cbe00b405283eb05be539418590bf214611fc85440cb809e3fc4063909d0196013ca318d750566000c030930f2106548c1489094819706b47ce40c7809e0b4484194631aea01740638f9d261a020c95b40c7856601843168291009e425204ccab908de2b22048c8b7044e0304183809507760d8c97c86bd06ee20e2044cab714a6281c2378ac680df52a42b480890eda115422d845f08c6023404483e303ba01bc1f583e902de19641c98095012259ac92085c5109e02640cc946309d249fc09f8233018e0eec21a847910b90266a8b82af04321fb4081409183ba05bc04a83eb08c6117c1c9845b011a02241f1806f07d2075c0ba818b031a545c17782af0432463406582930132059c0488afd073a088417140918122088414b40cb941e032c88983cb0f1d032e91581d106f90226a54876b0ad20cdc39f83e300de0fac1f4808d08c6117c22d8455268a02240c5818d119a0bbc9fa8b0101961c4c07c84d71942097c11985910cba0f6207cc19b16d9032e17784e9119a221c0f380cb03e24632065cb01024208c415a83d9054e1fb2044c3370ad24d1422a845b08c610ec04684d50e7e0f8c03783eb07d2032c37186eb09de130c2688245034a055c353808881970fa41f1856908b60cdc060934508aa118c07c85a509fa042406591c32ad250c413d8b01236a0f6437f828107662c9a065c0cb01f10426131810904b9032e19b93450ad203042d2859b0aa609ec37f80cb04a60a74128425381821bfc06587ef04a103e61f483e300de15a422d8337268a1154231843b011a13541f581a505de0e9c07c86a72862022207cc56907c601bc22d80f902af13a42e1876881132c0435c95cf046624b413380fb058a02241ad80d906c103e61f1806f0ad2116c17783a70a261c4c13881a507d2118c21d84d5066e1cfc0ee83eb06f21d8ca318253072e055ca188717160224b404480fb058a0d6c48c80f881870024061437d942e0ec44fe435386a63cca0f2c5a903ca213a1bdc4d704d90cf625d943b06790dbe1ea931500da0644b5e41fd83fa3da2101c5a504050d9e330818d2f910d8e0608223044e2b942cc8b04815702ac0ce435faa0203321aec58911760ec432d926d23390cf60fb88150fc2504c8c784db067a092c22484b486a70af46ed431d84c6551cba285c2855b4cc4a37932e82170c74156810b22dd04761b7811d1f0e0dbc08e81c31be90d3e8088f0b0ebe073480c426381821bfc13682630e5e1cc437683d109ae4d8c8c693bd26ce0d3ca0f8b7b0a9e2a121a7d41f15f10d260c185a686730f449bc430385924c7c1d642638dda5ccc13142c7810a0c0cb80426387a21cbc39886ed231a098c57a8b6b14fe0b1c59c4333a1362afc84e413d83b6077404a84c5027a023a196c0b92a2d0c6e2e38022849b09b43548b19049a16fc2d282f9801a09041cf424d963e0934252892908e60acc06885b9018a393c2c787671bd6044439494311bf90a0e25c96bb24820e9c33a8283064e17f217acb7d05e316cc5a042618e624e2ca17406f83ba01ba12ec1f12481088624084832241059e891912d08fe3662037d4cb032a06240cb83e30ad6059c2b894d72d1215a428284f3026a01bc2e49649109e15f2037c56929ae08842a98337268a0fa43b5806f1586259c130406f87d601ba0cdc0c104ba032ea0f8b7c80df1dac0378b4101822e143498b8a80df1dac39f95690bf601bc2fa955b03364d44015851d025e032c496875f0a350b8e23e8d9485a7140c2f382dc83f30cc451f41cb839607e2164c27d26e108de2188986837f044416286ab046e0b0c6f881bf0aa10b0e0e481c31e0508de16281110d560dec11b407780ee0e120abc3eb09f1015e21084b900ae0eb4238847302a30c9c01a4099813248aa0a5c1511eb2052c766415182a2055a156c44d089e0f0a081c5c1109e040a011c06928c613fc011407fa8c60b4c03f42a9831e183a14fc271026a169444381a0853b2ddc3178b7283d707ac24a429b8d6e1aec055404988d20122149c29b052635ec1468d6885270a4c148904c8537418485e828f1b25) (ReplayFast.packedGroup 6 0x341f582630e8604bc28883a307ea1044139949d0da21d8c022403987d6461c06e402380ba0f441f582b30db209b4011876300720644046403987a201741f58039230e4f6c920403984da008c099812d0036003426b805d0db20f449ca82b302fe04640878035081201741f583d105d2006c34782630b8623c42878383083e0fec21686fd0e26013c212812704161fc42f480c1020e07dc01c4023825a006c006805d0db20f449ca83eb0566098c3b494a10046469433a817f0322463401a86e50a1649f42088273018225cc194408d8e864904013866d0425017600d80a1014e0f449ca80eb05da0acc0ee84b300ba5284257802d046a063404b405d87a2028415981dd096601ac9ca801b01d60bb4090805d045a4cf404684ad037d017600d80eb05da028409083d105660774259806b014e283c1f481fb078e03ec0de805c82430f4415981dd0966029c9ca8183031a043c11a80978416025a087c18301ce170a053c3d105660ce48c381892a96062c15388c5031a499c04b929d001a4932050c3d10142029c13187690cea0ab41f640a781421d0c1f6823d0dca4cc41d340a18242009c075826302fe060c0bd939507da02843b182b30036170c1f285fd03fe2e3c11a9329095a049c355810f0fba06cc0db82bb1b91028605394a100360fb40ff8b8f265212b405041218566098c25986cf07ca0c72075c3d101d504760d581af1c4103ae07581210a2a047499883ec824303ac1598121263e0e02090c303019e1b94041803e81d70acc09080eb09650486131801b024a0484006806b058a05fc0bd818d03124e54926850d081200d48c683f50cea106c3b4412583060d9c9de82c48243048403582c482430d440c6929d1c3e3d040e490ce80e3096c0384113839a072a084c73f038d03e6265823681ef0f54121409581160252053c2632a8d02260ac8518802316bc008401b8eda029c2d0848f003603dc060942b115e215c07c83d1014e15d407e810902ea12e48c381130752039c01683a724822c040448235157e1b9433693712526096444e82ca822703dc1e8810902ea029c2ba85c300590426053801b01821bfc07c932081ef2c9c05385a1014e05dc00d874d1152212c2bf8b4080371ff400d80f707622b3c05380f702ee15d40848477170a0bd49cd410981ee0ecc51c40f7814e168407c80f7164e029c2ba811305c20f4408980c1014e15d4bcc86ff272a029c9808a8102122dda089c3d1272a044c0738b8b02122a2a089c0c10dfe029c91383a881cf4e54a4e82830862039a084cb01078e17fc10f8235066503de07b8b9281f30bc405340e782f6039a07bcb01054a029a058c485063e20ea053c76d02122c9c07b8b6d160203041de8b7d04da03e409d8b410b4a130c37f9615014e28e4567847704e204d49d3829f170a245c2a981750d260ff40588125171504261bd8b7c81fb098c14440f796fa1db439885bf27160424136811307c216941bc817d028a223c23684a5263e0bf4335867b07c603dc12082da81ef159cb0080fd01ee0b5a08ac4fd0571044e2d297c8821316fc1e884ae82070f141ae40f98b722d0207bc78d07620ecc5034053a61a028c02986ce817b05d410140b1877a04ec1cb828b017a086c0ea84f7099d02b605681031c6e06dc88e40ada02237e40e790188123064c3bb40458652032c0f040398d5e222440a920f0bc602b45c1402d84c64c9a00ec26d07c200e40b48045003a00b4058943d074e0242058c3e101621adc1f5882d008a1dac18683110b8e1d042d282f68163007407c81fe805b007407c81ff07c21b041f5954d003a011401c876b02d20c341838311005a068cae780690a8211948f8966b0b8d00b62d2831a803b011401c8169098203e4186830f06220f841f5840b016200740af882d0d6e1b040ce96cf03e600b436f842b082d02c6205830f062202c4202804507c20c1c1f58645033902c601c83eb05e502461f080f903fe022c3b5830d06220242022c30706224cdc1f38045007205a407c80b103060f8436083eb0ed60c3418380c10fda061408180f70a820f341ba410383765f1a07bc115036e38da058c3e10d821adc1f5882d2a9a011401c876b02d203e418683070b8e5d4c11d80f7272a05ec0bf9465006a23bcabf842d0a8a102c09980b081ef1fb409082d6808b1dac362804507c20c4418680f9007205a436083e7021a04cc2058465081e02449ca80e6808b01142e38587061a0c441f58896808b00e40b484c101f20c34183830f07c20fac2a485470dba1b9c39995630466003c35b86c105361b649ce85a5273a01140c98b112d9603dcba980b1879a08248a8911d21ee40840a4803b1da901169a08191259900e61f0830f01f200e43b584d5061a0c1c18883eb2d324eb4aa686c102064e5426b81e5096651944d585c502da14ec11d80450162049c009832905ae11340894103861e5a641f0876b061a0c1c06087ed06c60eec45b837721d100e63b58039081604cc08183e107d6102c1f393bd02e5040e08185a501f2213c2e2830707c20c3408441218fda01a46738278822b1fb488e41098fda209201cc30d07d6022c01c814306e6054a01cc1030b4a0c1c1f083eb0212213c01c816a82270cc418984f5049608ba084c1030b4a1702081c3eb0ed6027207cc30d061e0c441f583e70d76))) (q (ReplayFast.packedGroup 6 0x573c02b83e100061244800811d09be3eac0c9960121ce0d1c871400380320f7401e806d079e573c02b807100421d0c03c812d048e016ca6f81a10c1e166c0018f930e4e1e743f983870e9e2b4a001c24701c6002c0018a0100760a342b68f97022a4edc108400b81c6002c393405b8032015c1ee803d079e573c0368079025a01c4010838f0306016c04b80e3010a0a343d894c5012606c41c68e1481270d4c7998a4d0126291c1ac83650af629b204bcf171c020e3408082e502ca556c3e8405b80b600f203cc1c5201a52640c9960101c644341a3910a80db00641e795cf00ae031c094806d0662016c0e2406d80ae00641e795cf018e3a34035c1ab1cea016e95b8083064500f600c83dd00ae0f841e7819d007a15e402d8129133a01ac75b8ec50fee0cbc75294c51d2d01ae1988335217241743fb94c52115016e00c8057079e280452781a70b3606740c18021013201c4064403d80ae00641f084e307ba0e3c0a4803d00b60efc24880cb0522021201ece8d200240346b18f17066200f202dc057033a01b400c405787c6006601080e50032008402b805b07da4cc405393c9263d016e00c890500ae006401083ed2662029a02bc01900e200841a883e9030606340c483571942171c0208161080e049c19887f0803300841d482fb01c2547c035805b0032015c2e3401987520bec070951f07d601ac16281dd248219b41d383270dca00649e984b9230e01c401081970332179403c83f501da59e4491829300b6172446e852f085a14ec06a869d094e167c08889370f9101e6070806b07520beca8f805b03b60fac920867b074e0c9c37c86ed003200842008113012e171c2e4845d00f1044e920867b07520bec070951f00d60e9c37c8019080201c40ed81dd0c3a0fa4b1a869d06b61e1c1bf40e1a48219d433683a7064e0ea48c3874301c20674ae780270282020c11f40e1a4821b641648026814f038400f407180420f34038814f003501c61dc83a904fa008403880a724e2017c16340a7a72a0ea413e8ca1128501c69ca83a9279209f41f6812307da01c44a14045808a30a200fc0a7003d03e607c9004813f16942618487064204d4b34809f08ad03e612b81b91c490396938801a819f1c6c3908ae88007012c0018dee816f09c401f40a78242044c6e881b91e19025e0df80a680b7070402d406d879e4c7a023c4d3037237042908db4803f05141024017802e053c18f963304ee025c0c7801f0e29005e010826d029e135c0aa85c70e8609dc07c8151019e025c05b801b033e04bc00b80e503261b94376801900da183c1fa8989008d005e00b809c82ab135cba9815482530f74094415589ae09dc0a780f902a2033c04b801b065647fc2e3819f028a183c16b812f040a064c1d0801f018e1fc42f8415180ba017c1e79152829f003c9384149825a15dc80641458c261b5a0a1c271057104fe5958b052c2a28f209ec6890c4e0d02092c37507220492097c6d9055104b60ac814f02aa3c5c36c8e8c825338ac1988dbe824f07f410e8e5503923e0a020c52500823d740e48e36824b54f47854121822606ec0e78dc482333d1c7d781bd1c49043e00d80fb07d901be26194f106f259ac1018531090d0076a7885a5026a01bc4ab400f8d52003a00dc01d003503f6215801a81f704f400d40f9865a006a07bc6a90cb903ce354827281df083400d40eb926a006a04ac0950035039e13a801a81cb0aac00d40dd8d520b2a066c6a9114102fe09f801a81771aa424440a78726006a050d27f0035025ea8b801a811b1e9c00d408b8d52586a040c4dd003501ee10b801a80c31ad400d405f8d42006a02ec6810035013e33f801a808b0c0400d40398ed6006a016c6a90c95008e354868480431dac007c01b001e008401183d114de09b40608a5d0dfe1a3407e84d7149e170c1bb80e71512189cb7d88a310be24e4356402387a212bc0168175086a29bc0608a850dfe02ca010c3d12d7600846508d7880430f4417d93c900425ccc1e882fb00320c9c37296bb04fa0e94353808101ee0b9c18280232c521b6401f8a2300be022c2f680bb11d60394208836e80475ccc353827d07a20b9c07b81df05f60064b5d8183074a006c2e180f90046003410a40238036003494e40218d9e033200cc32502a1004ea3181f4801f01741f383d10566098c00d800f04e207bc18f9549000a4e041f291ef00f61c241ff892b07f219b4b408018801f004c007802300ba0f4417d83490071004e007802300ba0f4417d9395056626ac1f383eb071e11840d381a12b9e01840bd8035253a23ac0f5889d050e0ce418482a3076e1b9440187bd002602fc32b967e802726ac00995d7288210bca4e4013adce0784776907b2a7e42b2007c02300ba0f4417d83eb0036003400781a70342493407983390645003e01183d100ba00e40bd805d07a2008c01c819307ce0acc08c83eb0036003410484d5272a26ac01a8013067201b401083f5082209cc588949d001e042c14a8631008a013c3158149123a06dc716404f8216082494f4045938e08ac18980ee80270f4402e9395006a008c01c819307ce0acc08c83eb0036003410484d51356259449594650ef605043188b110a760114389850728821844009891d24be1e6c348871101dd0116159805d12560f9c1e88023007204649ca84090036) (q (ReplayFast.packedGroup 6 0x16c2007c01907ba1c52004c00104da11dc00780c08007000406086ff0ffa000c5828ad300122cac1d88011050e0f24a14831706ee1c843f087e7023e0cec1b587af06d10046001800901820004007c6ff027d0026000800301821bfc136803b002e135c5478a3d002a2e04132800907de22c483f8b44800700041368003116e2a9426b82a51589000e00080c10e361bfc001838f07620c641e48a7a8007000c3fe80c10022003c060871b04da1c4c37f807100765d5c02791812b4622bc34c825914b9004600180c10ffa09b41da800f002e135c50782a51461003e4a48ae506ee001e000895b12be2b9438d85170dfe0f2458c803d0d2e16f445f88bd0e7a1cac3fa87e710ae113c24f800702560da2001c00101821bfc136800f000622dc4a480110fda0ec407d8b2b15ca2c7c1bb85ad1642169404e855311ea12c4087889b07721f8ca0e40118002000c45b800f009e09b438980c1002200845728259115e4602010c6ff026e2bd425e87488023000400188b701821bfc136800b80022dc4582872d16560f24124823917021f948ca80bd0735000e000800f0036030437f826d00e200ec00b84d703ca171402b80030012432480c80e3001626f44dc8b0515a62dc45478a3d17020c5c00882eb0aae0152005c0c10dfe4d540394003800209b402b84d70b8a079400b803b001e013c00d87130136014409d80030266532c00588ab1e2e35547a68f430522022200ac0012f85003e0009270801b017c0224001807200841dc801500020f741e98767004600a407c800d001e0304a0d84a9116222a442f91a710661274b79861f0301008e16b931f00ed008600680150002009c06087fd005a00ac01181b72232056c0ec87b5252a0084a0d91168043008422585c30a2e1572011c02d00460054000812504da001401385a92022070ca0d90150042170c2a09013091a2ad43858b3a8057036c06b80d9202a00ac7fb402d8046000471780151bf206b401385a928360f7c718932100425f32015c3e72af20612013c023002a00040564023804e008c074930c8047009c007873f263e4c3445686a7010e020c01594f70c1a538c07f811b021a008c39880528047030400680150002170c21980330ed2008c0dd834e8057005400080212ec2445c80a815303663d5a013c0150002518c27f875c80473d4488b9119222a3b24098844b16690036006826c802b009c3b38001004e076c01180150b860084a0d8e31222e0a140e194211f75005600a826d09aa009c015854103b602dc29985bf0182145c011800107d2003c8c0813d1152469c01688ed27062c945bd8acd078205dc9bf8a89072e28da016d1811162217c1f481dd0c3e58d41a086b31c6244ac87691270d1a230c025824702ba11044b589d28057005401380230ebe00040ee828501160334478826c802b009c2df80c100461d7c00083e907d6003c13684d5000a003400a88c100f223c4225802b05660e5c16e95730176556c084806d0312052c042402b84da0014007833e802b09b401380c100460fac0008541002a00ac1078938805700340028023004e1d7c00083e907d6076c007873f02e21c4c1aa802b11da4e0c01690cb1c720b3c15f8a6e805b0d34137978f113d00ae24d83eb0002187c079802b0a1a06541538937056224e2015c00507d6066449c977b020e0a9c3e68936802b009c2a0826d001a126c2df851700461d7c3b1800107d6076c007873f2ae605c413c938d0db20054355802b0a1a06641ca8837077a444a015c49b07d607740ed850705a614ac08591351f7e58147684023804e1d7c1f581db0e7e50bca31965f021200ac05b817103ea09b43898022805700ac1f580270ec650bcb2f827f05be0424a3181dd25b21d7c0ed873f04da001400688f103ea22cc05280bb2386008a015c1dd004e4c3400081db06be170c010941b0f65009e1f18027000252841f581db007e4e34a1886dd005e09849c5823504da083c006871301ba0a64016911f0942073c71c402780020104650804c8003000400fc00504d9004e01383e70b0e0d0c0d34001812e01640498013000250bca814001812e00042d4800f2836008400f87671c7a029c063401f8166031c2348099018a125c5f18829104e460c44282b724a5000604b8093001e506cb2c80010ce61a8c03f91fb260e10e403a8403018d000604b800100d609b2000c337012e024c007802b0cd611b4017941b00421cfc0a3824d075600041d8826d2c92011c00f87690dba0892023d64909aa596423683e107c6034c99680650f32002c0489511147e011a015c46d005616548fd93072e86490c03a83d307c603442f840c796320ec455a40b38d1e05341d88a64812f024c0098096814f031404cc52714c9025e04b83b1156a2b140bb83df07621fc40594097801e299406086ff1642237c414800f163203dc9d74093801e1fb2042c18b0312061c06f87a101fe005447e87851d22562203cd1191eb20724719406d9212046439b82c31c71004e35383d305fe004ca02406b8b4a00e42df82f880b720bc5c0403daf5e2caa01dc3cf0031008601c826d00420014bbd40218072003c1ca83b1095222bc3f3978f1272030413685a507a65f24bb18239106d002eae7812e8007015c00c83cf007a573c0018e8d035201ac6df400380320f7401e806d079e) (ReplayFast.packedGroup 5 0x700e203040018707000a160445788a90fc245ec00085b5284500060008007002e002c0608003160a2b4c51e801500f9001e0008005000e00245954005800a001c5908017000200145c08007164200ec5428699000628c41328037158a002e00185dd016209b2003c005071e001c01580c0800f0004002800302ee5d4c9cd40058002002c0028007071e09b4006801d116d00360008007071e002c11383b30006030438087fd000a0c640fb8903102a1f84a09811f09b612a439a8af5128a07dc1348319116222bc3e7833d0db5002e005801f0016001400d805d04da4da42d2801108d9002e0008005000e0e3c0018707001a0ec413680c10abe040c005400d8002001c1c788b6800b09b400080c10a2e001c1c780030bba0f240078b05168a001445b92d7076228f493880e500ba11a40098a8f280e45f4a3183550019004e34d80c2800b145c007800301821c042d284c90e82177413893a7026a050c2b385650a2604e4a838001000a006c09a806f04e21694003838f0e82000c2ee813f160601ec082931f07ae077405c801307d9003e0008003000e0e3c1e480c10e0216943a0871b026e25044a28aed00421a5c2de801b2b460a849f880af116e01749b4806f08da05d4007858f00f6088a003c0010006177413680c10986169426b80cf1656257c4ad80190a2e0f2401e88bd10ae00840038271274e04d42a985670aca04e439c8117004a14c430f80bf1649001e000826d09ae2cac060801915ca1ff445b83771292001a010c001018209b4001800503c622da00cc00104da135c59580c10006006400288b70abe018a00cc00104da135c58f8ae50b4a00641e4855f06da004409d846d1ed6039c1eb4019800209b426b8ae51656030437f801d0abe1fb4923401180021722007c71b2bfe22f442b88bf10c201240e9847d0b06178431b8614801312ac58c4003800209b406080030d7a2e24038803b002e2a1c51a869909d602c45654003800603041368005026a003c00484770dfe004400c837107160e241f480210046081c0138175005205f401585b50b422132015c00100b62c82014c0010e36013c00d86ff0052069c2cd8747115e22a442b917b0e76187c01880a301520284aff8222805302d40c98066804f0004002801907160e240108135001e006c23b91a12e4206742cd806901ea16a4040874f01d60eea011c005009e11dc09a871301fa0234a12804300c210443798321006a03c40554021812a023a00cc005003604d41a583ed03b607740774011800209b409a800f001211dc11380c107720f8c1ee870927ea0c54376809f0dfe5e4c2cd874f0c4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39540 : (runProg 6 (evenMask 217) (s39540,get4 s39540 0) p39540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h38 h48 h62 h64 h78 h91 h94 h96 h102 h103 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39540 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,Z7431,(R u1 Z5 1)⟩,⟨Z891,(R (R Z5081 u48 48) u112 112),Z891,Z891⟩,⟨Z1706,Z6142,Z1706,Z1706⟩,⟨Z2623,Z6943,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z167 68),Z3809,Z7574,(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z5281,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1939 38),Z6394,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2783 117),(R Z7072 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4234,Z7712,(R u1 Z389 1)⟩,⟨Z1212,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1212,Z1212⟩,⟨Z2176,Z6606,Z2176,Z2176⟩,⟨(R u57 Z2948 57),Z7185,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4566,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1415 u32 32),(R (R Z5822 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2320 u61 61),Z6825,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,Z7284,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3674,Z7458,(R u65 Z24 65)⟩,⟨Z938,(R Z5140 u103 103),Z938,Z938⟩,⟨Z1770,Z6202,Z1770,Z1770⟩,⟨Z2667,Z6979,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3861,Z7606,(R u65 Z208 65)⟩,⟨Z1115,(R Z5311 u124 124),Z1115,Z1115⟩,⟨(R u38 Z2042 38),(R Z6456 u94 94),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2836 117),Z7098,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4292,(R Z7742 u94 94),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z5559 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6682,Z2207,Z2207⟩,⟨(R u57 Z3003 57),Z7212,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4650 u48 48) u112 112),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1485,Z5954,Z1485,Z1485⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6853,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3422,Z7332,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,Z7486,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z5183,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6258,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,Z7005,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z290 15),Z3885,(R Z7645 u94 94),(R u15 Z290 15)⟩,⟨Z1146,(R (R Z5383 u48 48) u112 112),Z1146,Z1146⟩,⟨(R u121 Z2112 121),Z6506,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z2903 128),Z7123,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4341 u48 48) u91 91) u112 112),Z7776,(R (R Z540 u79 79) u91 91)⟩,⟨Z1317,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1317,Z1317⟩,⟨Z2233,Z6740,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7234,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4674,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1567 15),Z6014,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6899,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3495,Z7364,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3780,(R Z7522 u94 94),(R u4 Z146 4)⟩,⟨Z1018,(R Z5221 u91 91),Z1018,Z1018⟩,⟨(R u68 Z1863 68),Z6326,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z7042,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4171,Z7676,(R u4 Z347 4)⟩,⟨Z1178,Z5411,Z1178,Z1178⟩,⟨Z2147,(R Z6554 u94 94),Z2147,Z2147⟩,⟨(R u121 Z2932 121),Z7156,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4396 u48 48) u112 112),Z7812,(R u68 Z577 68)⟩,⟨Z1348,Z5778,Z1348,Z1348⟩,⟨(R Z2267 u48 48),Z6787,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u128 Z3244 128),Z7257,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4708,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6074,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2581 u54 54),Z6919,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3566,Z7408,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7438,(R u1 Z11 1)⟩,⟨Z901,(R Z5085 u124 124),Z901,Z901⟩,⟨Z1726,Z6158,Z1726,Z1726⟩,⟨Z2645,Z6957,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z171 68),Z3828,Z7582,(R u68 Z171 68)⟩,⟨Z1082,(R (R Z5293 u48 48) u112 112),Z1082,Z1082⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z6410 u94 94),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u53 Z2807 53),Z7076,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4252,Z7723,(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R (R Z5496 u91 91) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2180,Z6622,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7191,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u78 Z679 78),Z4574,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1431 96),(R (R Z5842 u48 48) u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2326,Z6831,Z2326,Z2326⟩,⟨Z3359,Z7296,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,Z7466,(R u65 Z28 65)⟩,⟨Z950,(R (R Z5150 u48 48) u112 112),Z950,Z950⟩,⟨Z1789,Z6213,Z1789,Z1789⟩,⟨Z2672,Z6986,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3873,Z7620,(R u65 Z218 65)⟩,⟨(R Z1124 u94 94),(R Z5326 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6469,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2859,Z7107,Z2859,Z2859⟩⟩,⟨⟨(R Z466 u14 14),Z4298,(R Z7752 u94 94),(R Z466 u14 14)⟩,⟨(R Z1282 u91 91),(R (R (R Z5569 u48 48) u112 112) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2215,Z6713,Z2215,Z2215⟩,⟨(R u57 Z3013 57),Z7218,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4656 u48 48) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1497 u94 94),Z5970,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3441,Z7338,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z7501,Z88⟩,⟨(R u4 Z989 4),Z5194,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6274,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,Z7016,Z2705,Z2705⟩⟩,⟨⟨Z310,Z4126,(R Z7649 u94 94),Z310⟩,⟨Z1158,Z5396,Z1158,Z1158⟩,⟨(R u121 Z2121 121),Z6526,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z7128 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4346 u91 91),Z7783,Z546⟩,⟨Z1334,(R Z5743 u103 103),Z1334,Z1334⟩,⟨Z2237,Z6749,Z2237,Z2237⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z7239,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4680,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1571,Z6034,Z1571,Z1571⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6904,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3506,Z7371,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R Z7529 u94 94),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R Z5232 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6342,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u117 Z2739 117),Z7048,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4179 u124 124),(R Z7688 u94 94),(R u68 Z361 68)⟩,⟨Z1182,(R Z5430 u91 91),Z1182,Z1182⟩,⟨Z2157,(R Z6561 u94 94),Z2157,Z2157⟩,⟨(R u121 Z2936 121),Z7165,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4524 u103 103),Z7824,(R u68 Z586 68)⟩,⟨Z1363,(R (R Z5796 u48 48) u112 112),Z1363,Z1363⟩,⟨(R (R Z2289 u112 112) u124 124),Z6797,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3263,Z7261,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z845 65),Z5057,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6086,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2599,Z6924,Z2599,Z2599⟩,⟨Z3577,Z7414,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R Z7444 u94 94),(R u1 Z15 1)⟩,⟨Z911,(R Z5101 u91 91),Z911,Z911⟩,⟨Z1746,Z6178,Z1746,Z1746⟩,⟨Z2649,Z6965,Z2649,Z2649⟩⟩,⟨⟨Z175,Z3835,(R Z7589 u94 94),Z175⟩,⟨Z1090,Z5298,Z1090,Z1090⟩,⟨Z1995,Z6425,Z1995,Z1995⟩,⟨(R u53 Z2817 53),(R Z7085 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4258,Z7730,(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),(R Z5505 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2186,Z6642,Z2186,Z2186⟩,⟨(R u57 Z2956 57),Z7196,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4596 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1449,(R (R (R Z5847 u48 48) u112 112) u124 124),Z1449,Z1449⟩,⟨Z2342,Z6837,Z2342,Z2342⟩,⟨Z3378,Z7303,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7472,(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R (R Z5165 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1805,Z6224,Z1805,Z1805⟩,⟨Z2678,(R Z6995 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u38 Z244 38),Z3877,Z7634,(R u38 Z244 38)⟩,⟨(R Z1128 u94 94),Z5339,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨(R (R Z2883 u54 54) u64 64),Z7112,(R (R Z2883 u54 54) u64 64),(R (R Z2883 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4311,(R Z7757 u94 94),(R u78 Z478 78)⟩,⟨Z1300,(R Z5585 u124 124),Z1300,Z1300⟩,⟨Z2221,Z6722,Z2221,Z2221⟩,⟨(R u121 Z3037 121),Z7222,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u62 Z1507 62),Z5986,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2415,Z6886,Z2415,Z2415⟩,⟨Z3469,Z7344,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,Z7509,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z5202,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6298,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u124 124),Z7025,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4132 u91 91),Z7657,(R (R Z333 u79 79) u103 103)⟩,⟨Z1163,(R (R (R Z5400 u48 48) u112 112) u124 124),Z1163,Z1163⟩,⟨(R u121 Z2128 121),(R Z6538 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z7135 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4366 u91 91),Z7788,(R u4 Z555 4)⟩,⟨Z1338,Z5756,Z1338,Z1338⟩,⟨Z2241,Z6755,Z2241,Z2241⟩,⟨Z3211,(R Z7248 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),Z4691,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1583 96),Z6050,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6908,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,Z7386,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3793,Z7540,(R u68 Z159 68)⟩,⟨Z1044,(R Z5262 u103 103),Z1044,Z1044⟩,⟨(R u117 Z1914 117),(R Z6361 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),Z7056,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4194 u91 91),(R Z7694 u94 94),(R u68 Z371 68)⟩,⟨Z1192,(R Z5468 u91 91),Z1192,Z1192⟩,⟨Z2164,Z6580,Z2164,Z2164⟩,⟨(R u121 Z2940 121),Z7173,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4536 u103 103),Z7837,(R u68 Z592 68)⟩,⟨Z1394,(R (R Z5801 u48 48) u112 112),Z1394,Z1394⟩,⟨(R (R Z2293 u112 112) u124 124),Z6809,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3319,Z7269,Z3319,Z3319⟩⟩,⟨⟨Z859,(R Z5070 u124 124),Z859,Z859⟩,⟨(R u1 Z1663 1),Z6114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6930,Z2605,Z2605⟩,⟨Z3585,Z7420,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7450 u94 94),(R u65 Z20 65)⟩,⟨Z916,(R (R Z5108 u48 48) u112 112),Z916,Z916⟩,⟨Z1762,(R Z6193 u94 94),Z1762,Z1762⟩,⟨Z2662,(R Z6972 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z186 1),Z3854,Z7599,(R u1 Z186 1)⟩,⟨Z1103,Z5303,Z1103,Z1103⟩,⟨Z2003,Z6442,Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z7093,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4286 u48 48) u112 112),(R Z7736 u94 94),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z6658,Z2191,Z2191⟩,⟨Z2999,Z7200,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4622 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1469 u61 61),Z5856,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2347,(R Z6844 u94 94),Z2347,Z2347⟩,⟨Z3415,Z7320,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3718,Z7477,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5174 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1817 u103 103),Z6242,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2683,(R Z6999 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z268 78),Z3881,Z7640,(R u78 Z268 78)⟩,⟨Z1132,(R Z5372 u103 103),Z1132,Z1132⟩,⟨(R u57 Z2097 57),(R Z6494 u94 94),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2897,Z7116,Z2897,Z2897⟩⟩,⟨⟨Z493,(R (R Z4326 u91 91) u103 103),(R Z7764 u94 94),Z493⟩,⟨Z1310,(R (R (R Z5718 u48 48) u103 103) u112 112),Z1310,Z1310⟩,⟨Z2225,Z6733,Z2225,Z2225⟩,⟨(R Z3073 u64 64),(R Z7228 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4669 u48 48) u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨(R u15 Z2419 15),Z6892,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3488,(R Z7353 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,Z7516,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5208 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z6310 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z7037,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4162 u48 48) u112 112),Z7667,(R u4 Z340 4)⟩,⟨Z1172,(R Z5405 u124 124),Z1172,Z1172⟩,⟨Z2138,(R Z6546 u94 94),Z2138,Z2138⟩,⟨(R u57 Z2927 57),Z7146,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4390,Z7803,(R u4 Z563 4)⟩,⟨Z1343,(R (R Z5769 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2252,Z6780,Z2252,Z2252⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7252 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4698 u124 124),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1637 96),(R Z6062 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6913,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,Z7399,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,Z7558,(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z5267 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u38 Z1931 38),Z6378,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2748 117),Z7068,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4222,Z7703,(R u68 Z378 68)⟩,⟨Z1205,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1205,Z1205⟩,⟨Z2171,Z6586,Z2171,Z2171⟩,⟨(R u121 Z2944 121),Z7180,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4561 u48 48) u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1403,(R (R Z5817 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2308,(R Z6819 u94 94),Z2308,Z2308⟩,⟨Z3337,Z7278,Z3337,Z3337⟩⟩,⟨⟨Z885,(R Z5077 u103 103),Z885,Z885⟩,⟨(R u65 Z1694 65),(R Z6129 u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,(R Z6936 u94 94),Z2609,Z2609⟩,⟨Z3593,Z7425,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,Z7432,(R u1 Z8 1)⟩,⟨Z895,Z5082,Z895,Z895⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨Z2634,Z6944,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z168 68),Z3823,Z7575,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z5282 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u38 Z1942 38),Z6402,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2786 117),Z7073,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4238,Z7719,(R u1 Z392 1)⟩,⟨(R u96 Z1213 96),(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2177,Z6610,Z2177,Z2177⟩,⟨(R u57 Z2949 57),Z7186,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4568,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1418,(R (R Z5838 u48 48) u112 112),Z1418,Z1418⟩,⟨(R Z2321 u61 61),Z6826,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7287,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,Z7459,(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z5141 u48 48) u103 103) u112 112),Z940,Z940⟩,⟨Z1782,Z6206,Z1782,Z1782⟩,⟨Z2668,Z6980,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3862,Z7609,(R u65 Z212 65)⟩,⟨Z1118,(R Z5313 u91 91),Z1118,Z1118⟩,⟨(R u38 Z2046 38),Z6458,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2843 117),Z7101,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4294,(R Z7744 u94 94),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z5566 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6690,Z2210,Z2210⟩,⟨(R u57 Z3010 57),Z7213,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4651 u48 48) u112 112),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1490,Z5958,Z1490,Z1490⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6860,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3424,(R Z7333 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R Z7491 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z5184 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6262,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,Z7006,Z2693,Z2693⟩⟩,⟨⟨(R u15 Z296 15),Z3907,(R Z7646 u94 94),(R u15 Z296 15)⟩,⟨Z1151,Z5386,Z1151,Z1151⟩,⟨(R u121 Z2115 121),Z6510,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2904,Z7124,Z2904,Z2904⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4342 u48 48) u91 91) u112 112),Z7778,(R Z543 u91 91)⟩,⟨Z1328,(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),Z1328,Z1328⟩,⟨Z2234,Z6742,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7235,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4675,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1568,Z6018,Z1568,Z1568⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6901,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3498,Z7365,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R Z7525 u94 94),(R u4 Z152 4)⟩,⟨Z1023,(R Z5224 u103 103),Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z6330,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R (R u53 Z2736 53) u54 54) u61 61),(R Z7043 u94 94),(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R u53 Z2736 53) u54 54) u61 61)⟩⟩,⟨⟨(R u4 Z351 4),Z4174,Z7679,(R u4 Z351 4)⟩,⟨Z1179,(R Z5412 u124 124),Z1179,Z1179⟩,⟨Z2149,(R Z6557 u94 94),Z2149,Z2149⟩,⟨(R u121 Z2933 121),Z7158,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4398,Z7818,(R u68 Z580 68)⟩,⟨Z1349,Z5782,Z1349,Z1349⟩,⟨(R Z2268 u48 48),Z6790,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u128 Z3245 128),Z7258,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4719,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6077,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2582 u54 54),Z6920,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3572,Z7409,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3625,Z7439,(R u1 Z12 1)⟩,⟨Z903,Z5087,Z903,Z903⟩,⟨(R u38 Z1729 38),Z6162,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2646,(R Z6961 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z172 68),Z3829,Z7585,(R u68 Z172 68)⟩,⟨Z1084,(R (R Z5294 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1982,Z6414,Z1982,Z1982⟩,⟨(R u53 Z2808 53),Z7077,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4253 u91 91),Z7724,(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),(R Z5498 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2183,Z6630,Z2183,Z2183⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7192 u94 94),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4578 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1432 96),(R (R Z5843 u48 48) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2330,Z6833,Z2330,Z2330⟩,⟨Z3373,(R Z7297 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,Z7468,(R u65 Z29 65)⟩,⟨Z956,Z5156,Z956,Z956⟩,⟨Z1790,Z6214,Z1790,Z1790⟩,⟨Z2673,Z6989,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z219 65),Z3874,Z7621,(R u65 Z219 65)⟩,⟨Z1125,(R Z5329 u103 103),Z1125,Z1125⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6470,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨Z2878,(R Z7108 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z472 78),(R Z4302 u124 124),(R Z7754 u94 94),(R u78 Z472 78)⟩,⟨Z1288,(R (R Z5571 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2216,Z6716,Z2216,Z2216⟩,⟨(R u57 Z3014 57),Z7219,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4658 u48 48) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1498 u94 94),Z5974,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2412,Z6878,Z2412,Z2412⟩,⟨Z3463,Z7340,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,(R Z7502 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z5197 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6278,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2713 u124 124),Z7018,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z328 u79 79),Z4127,(R Z7650 u94 94),(R Z328 u79 79)⟩,⟨Z1160,(R (R Z5397 u48 48) u112 112),Z1160,Z1160⟩,⟨(R u121 Z2123 121),(R Z6533 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R Z7131 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4350 u91 91),Z7784,(R u4 Z548 4)⟩,⟨(R Z1335 u94 94),Z5753,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2238,Z6751,Z2238,Z2238⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7242,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4682 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1572 15),Z6038,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2507,Z6905,Z2507,Z2507⟩,⟨Z3521,Z7375,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,Z7533,(R u4 Z156 4)⟩,⟨(R u53 Z1036 53),Z5234,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 (R u38 Z1877 38) 53),Z6350,(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨(R u117 Z2740 117),Z7050,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4186,(R Z7689 u94 94),(R u68 Z365 68)⟩,⟨Z1183,(R (R Z5454 u91 91) u103 103),Z1183,Z1183⟩,⟨Z2161,(R Z6562 u94 94),Z2161,Z2161⟩,⟨(R u121 Z2937 121),Z7167,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4525 u48 48) u103 103) u112 112),Z7825,(R u68 Z587 68)⟩,⟨Z1364,(R (R Z5797 u48 48) u112 112),Z1364,Z1364⟩,⟨(R Z2290 u112 112),Z6798,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7262,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5058 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6094,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2600,Z6926,Z2600,Z2600⟩,⟨Z3579,Z7416,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R Z7446 u94 94),(R u1 Z16 1)⟩,⟨Z913,(R Z5104 u103 103),Z913,Z913⟩,⟨Z1752,Z6182,Z1752,Z1752⟩,⟨Z2658,Z6967,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3837,(R Z7593 u94 94),(R u1 Z176 1)⟩,⟨Z1093,Z5299,Z1093,Z1093⟩,⟨Z1998,Z6426,Z1998,Z1998⟩,⟨(R u53 Z2818 53),Z7089,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4270 u103 103),(R Z7733 u94 94),(R u65 Z424 65)⟩,⟨Z1231,(R (R Z5507 u91 91) u124 124),Z1231,Z1231⟩,⟨Z2187,Z6644,Z2187,Z2187⟩,⟨(R u121 Z2980 121),Z7197,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4600,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1450,(R (R Z5849 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2344,(R Z6839 u94 94),Z2344,Z2344⟩,⟨Z3385,Z7304,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7474,(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z5168,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1813 u103 103),Z6226,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2679,(R Z6996 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R Z249 u14 14),Z3878,Z7635,(R Z249 u14 14)⟩,⟨Z1129,(R Z5365 u103 103),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6482,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2885 u54 54) u64 64),Z7113,(R (R Z2885 u54 54) u64 64),(R (R Z2885 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4312,(R Z7760 u94 94),(R u78 Z479 78)⟩,⟨Z1302,(R Z5708 u103 103),Z1302,Z1302⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨(R u121 Z3039 121),Z7224,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u62 Z1509 62),(R Z5989 u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u15 Z2416 15),Z6888,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3470,Z7347,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,Z7510,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z5204,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z6302,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2717 u124 124),Z7028,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z334,Z4134,Z7658,Z334⟩,⟨Z1165,(R (R Z5402 u48 48) u112 112),Z1165,Z1165⟩,⟨Z2131,(R Z6541 u94 94),Z2131,Z2131⟩,⟨(R u57 Z2921 57),Z7139,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4368 u91 91),Z7789,(R u4 Z557 4)⟩,⟨(R Z1339 u94 94),(R (R Z5761 u48 48) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7249 u94 94),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4692,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1588 96),Z6054,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6910,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3538,Z7389,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3794,Z7549,(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R Z5263 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R Z6362 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),Z7062,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4198,(R Z7695 u94 94),(R u68 Z372 68)⟩,⟨Z1195,(R Z5472 u91 91),Z1195,Z1195⟩,⟨Z2166,Z6581,Z2166,Z2166⟩,⟨(R u121 Z2941 121),Z7176,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,(R (R Z4542 u103 103) u124 124),Z7843,Z595⟩,⟨Z1396,Z5802,Z1396,Z1396⟩,⟨(R (R Z2294 u112 112) u124 124),Z6812,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3321,Z7272,Z3321,Z3321⟩⟩,⟨⟨Z864,Z5072,Z864,Z864⟩,⟨Z1680,Z6118,Z1680,Z1680⟩,⟨Z2606,Z6933,Z2606,Z2606⟩,⟨Z3586,Z7421,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7451 u94 94),(R u65 Z21 65)⟩,⟨Z917,Z5111,Z917,Z917⟩,⟨(R Z1763 u102 102),(R Z6194 u94 94),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2663,Z6973,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z202 65),Z3858,Z7601,(R u65 Z202 65)⟩,⟨Z1105,(R Z5304 u124 124),Z1105,Z1105⟩,⟨Z2030,Z6450,Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z7095,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4288 u48 48) u112 112),(R Z7737 u94 94),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5536 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6666,Z2194,Z2194⟩,⟨(R u57 Z3000 57),Z7204,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4624 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1470 u61 61),(R Z5861 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2348,(R Z6845 u94 94),Z2348,Z2348⟩,⟨Z3417,Z7323,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,Z7481,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z6250,Z1818,Z1818⟩,⟨Z2684,Z7002,Z2684,Z2684⟩⟩,⟨⟨(R Z277 u102 102),Z3882,Z7641,(R Z277 u102 102)⟩,⟨Z1134,(R (R Z5375 u48 48) u112 112),Z1134,Z1134⟩,⟨(R u57 Z2099 57),Z6498,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 Z2900 128),Z7119,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4330 u91 91),(R Z7766 u94 94),(R u15 Z512 15)⟩,⟨Z1311,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1311,Z1311⟩,⟨Z2226,Z6734,Z2226,Z2226⟩,⟨(R Z3074 u64 64),Z7229,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4670 u48 48) u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1564,Z6002,Z1564,Z1564⟩,⟨(R u15 Z2420 15),Z6893,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3489,(R Z7356 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3775,Z7518,(R u4 Z143 4)⟩,⟨(R u68 Z1013 68),(R (R Z5211 u91 91) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z6314,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z7038,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4164 u48 48) u112 112),Z7670,(R u4 Z341 4)⟩,⟨Z1174,Z5407,Z1174,Z1174⟩,⟨Z2140,(R Z6549 u94 94),Z2140,Z2140⟩,⟨(R (R u57 Z2929 57) u61 61),Z7150,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4393 u48 48) u112 112),Z7805,(R u4 Z564 4)⟩,⟨Z1344,(R (R Z5770 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2256,Z6781,Z2256,Z2256⟩,⟨(R Z3237 u61 61),(R Z7253 u94 94),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4705,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1638 96),Z6065,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6914,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,Z7400,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,Z7562,(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z5269,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1933 38),Z6382,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u117 Z2751 117),Z7069,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4226 u48 48) u112 112),Z7706,(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R (R Z5485 u91 91) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2173,Z6592,Z2173,Z2173⟩,⟨(R u121 Z2945 121),Z7182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4562 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1404,(R (R Z5818 u48 48) u112 112),Z1404,Z1404⟩,⟨(R Z2316 u61 61),Z6820,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,Z7279,Z3339,Z3339⟩⟩,⟨⟨Z887,Z5078,Z887,Z887⟩,⟨(R u65 Z1698 65),(R Z6130 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6937,Z2610,Z2610⟩,⟨Z3594,Z7426,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R Z7434 u94 94),(R u1 Z9 1)⟩,⟨Z897,Z5083,Z897,Z897⟩,⟨(R u38 Z1718 38),Z6150,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2635,Z6953,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z169 68),Z3826,Z7576,(R u68 Z169 68)⟩,⟨Z1070,(R (R Z5285 u48 48) u112 112),Z1070,Z1070⟩,⟨(R (R u38 Z1945 38) u54 54),Z6406,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R (R Z2805 u102 102) u126 126),Z7074,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4242 u124 124),Z7720,(R u1 Z395 1)⟩,⟨(R u96 Z1216 96),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2178,Z6614,Z2178,Z2178⟩,⟨(R u57 Z2950 57),Z7189,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,Z4570,Z645,Z645⟩,⟨(R Z1419 u32 32),(R (R Z5839 u48 48) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2322,Z6827,Z2322,Z2322⟩,⟨Z3355,Z7290,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z7461,(R u65 Z26 65)⟩,⟨Z941,(R Z5142 u103 103),Z941,Z941⟩,⟨Z1787,Z6210,Z1787,Z1787⟩,⟨Z2669,(R Z6982 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z213 65),Z3866,Z7615,(R u65 Z213 65)⟩,⟨Z1121,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1121,Z1121⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6462,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2845 117),Z7104,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,Z4295,(R Z7745 u94 94),Z464⟩,⟨(R u121 Z1279 121),(R (R Z5567 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6694,Z2212,Z2212⟩,⟨(R u57 Z3011 57),Z7215,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4652 u48 48) u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1495 u94 94),Z5962,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2381 78),Z6866,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3427,Z7334,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,Z7492,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z5186,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z6266,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2695,Z7007,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z301 15),(R Z3915 u91 91),(R Z7647 u94 94),(R u15 Z301 15)⟩,⟨Z1153,(R (R Z5390 u48 48) u112 112),Z1153,Z1153⟩,⟨(R u121 Z2117 121),Z6514,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z2905 128),Z7125,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4343 u48 48) u91 91) u112 112),Z7779,(R (R Z544 u79 79) u91 91)⟩,⟨Z1329,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1329,Z1329⟩,⟨Z2235,Z6745,Z2235,Z2235⟩,⟨(R u62 Z3177 62),Z7236,(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨(R u15 Z720 15),Z4678,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1569 15),Z6022,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6902,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3500,Z7367,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,(R Z7527 u94 94),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R Z5228 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,Z6334,Z1865,Z1865⟩,⟨(R u117 Z2737 117),Z7044,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4175,Z7680,(R u4 Z352 4)⟩,⟨Z1180,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1180,Z1180⟩,⟨Z2151,(R Z6558 u94 94),Z2151,Z2151⟩,⟨(R u121 Z2934 121),Z7160,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4406,Z7819,(R u68 Z581 68)⟩,⟨Z1350,(R Z5787 u124 124),Z1350,Z1350⟩,⟨Z2270,Z6791,Z2270,Z2270⟩,⟨(R u128 Z3246 128),Z7259,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4725 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1649 96),Z6078,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2585 u54 54),Z6921,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3574,Z7411,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7441,(R u1 Z13 1)⟩,⟨Z905,(R Z5088 u91 91),Z905,Z905⟩,⟨Z1736,Z6170,Z1736,Z1736⟩,⟨Z2647,Z6962,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z173 68),Z3830,Z7586,(R u68 Z173 68)⟩,⟨Z1087,(R (R (R Z5295 u48 48) u112 112) u124 124),Z1087,Z1087⟩,⟨Z1984,Z6418,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z7079,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4254 u91 91),Z7727,(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),(R (R Z5500 u91 91) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2184,Z6634,Z2184,Z2184⟩,⟨(R u57 Z2954 57),Z7193,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4580 u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5844 u48 48) u112 112) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2334,Z6835,Z2334,Z2334⟩,⟨Z3375,Z7298,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7469,(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R (R Z5158 u48 48) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1793,Z6218,Z1793,Z1793⟩,⟨Z2674,Z6990,Z2674,Z2674⟩⟩,⟨⟨Z225,Z3875,Z7628,Z225⟩,⟨(R Z1126 u94 94),(R (R Z5333 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6473,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R (R Z2880 u54 54) u64 64),Z7109,(R (R Z2880 u54 54) u64 64),(R (R Z2880 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),Z4309,(R Z7755 u94 94),(R u78 Z473 78)⟩,⟨Z1290,(R Z5574 u124 124),Z1290,Z1290⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,⟨(R u57 Z3015 57),Z7220,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4659 u48 48) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1499,Z5978,Z1499,Z1499⟩,⟨Z2413,Z6884,Z2413,Z2413⟩,⟨Z3465,Z7341,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,Z7503,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z5200,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6286,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2714 u124 124),Z7023,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4128,Z7654,(R (R Z329 u79 79) u103 103)⟩,⟨Z1161,(R (R Z5398 u48 48) u112 112),Z1161,Z1161⟩,⟨(R u121 Z2125 121),(R Z6534 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R Z7132 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4354 u91 91),Z7785,(R u4 Z551 4)⟩,⟨(R Z1336 u94 94),(R (R Z5754 u48 48) u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,Z6752,Z2239,Z2239⟩,⟨(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z7245,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4689,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1573 15),Z6042,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6906,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,Z7377,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,Z7536,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R Z5258 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6354,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2741 117),Z7051,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4188,(R Z7691 u94 94),(R u68 Z366 68)⟩,⟨Z1186,(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),Z1186,Z1186⟩,⟨Z2162,Z6570,Z2162,Z2162⟩,⟨(R u121 Z2938 121),Z7168,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4526 u48 48) u103 103) u112 112),Z7827,(R u68 Z589 68)⟩,⟨Z1365,(R (R Z5798 u48 48) u112 112),Z1365,Z1365⟩,⟨(R (R Z2291 u112 112) u124 124),Z6800,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),Z7263,(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5066 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6102,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2601,Z6927,Z2601,Z2601⟩,⟨Z3581,Z7417,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z7447 u94 94),(R u1 Z17 1)⟩,⟨Z914,Z5105,Z914,Z914⟩,⟨(R Z1760 u102 102),Z6186,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2660,Z6968,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z180 1),Z3839,(R Z7594 u94 94),(R u1 Z180 1)⟩,⟨(R Z1098 u54 54),(R Z5300 u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2000,Z6430,Z2000,Z2000⟩,⟨(R u53 Z2819 53),Z7091,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4274,(R Z7734 u94 94),(R u65 Z427 65)⟩,⟨Z1235,(R Z5532 u103 103),Z1235,Z1235⟩,⟨Z2188,Z6646,Z2188,Z2188⟩,⟨(R u121 Z2981 121),Z7198,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4604,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1461,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1461,Z1461⟩,⟨Z2345,(R Z6840 u94 94),Z2345,Z2345⟩,⟨Z3412,Z7305,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7475,(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R (R Z5172 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1814 u103 103),Z6234,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2680,(R Z6997 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z256 78),Z3879,Z7637,(R u78 Z256 78)⟩,⟨Z1130,(R (R (R Z5366 u48 48) u103 103) u112 112),Z1130,Z1130⟩,⟨(R u57 Z2089 57),Z6486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2890 128),Z7114,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4313 u91 91),(R Z7761 u94 94),(R u78 Z485 78)⟩,⟨Z1305,(R Z5709 u103 103),Z1305,Z1305⟩,⟨Z2223,Z6728,Z2223,Z2223⟩,⟨Z3061,Z7225,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u62 Z1518 62),(R Z5990 u94 94),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u15 Z2417 15),Z6889,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3471,Z7350,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R Z7512 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5205 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z6306,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2718 u124 124),Z7031,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4150,Z7661,(R u4 Z335 4)⟩,⟨Z1167,Z5403,Z1167,Z1167⟩,⟨Z2136,(R Z6542 u94 94),Z2136,Z2136⟩,⟨(R u57 Z2922 57),Z7142,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4378 u103 103),Z7791,(R u4 Z560 4)⟩,⟨(R Z1340 u94 94),(R Z5765 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2245,Z6761,Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7250 u94 94),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1594,Z6058,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6911,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,Z7392,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3797,Z7553,(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R Z5264 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6370,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2745 117),Z7065,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4210 u103 103),Z7699,(R u68 Z373 68)⟩,⟨Z1198,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1198,Z1198⟩,⟨Z2167,Z6582,Z2167,Z2167⟩,⟨(R u121 Z2942 121),(R Z7178 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨Z1397,Z5803,Z1397,Z1397⟩,⟨Z2295,Z6815,Z2295,Z2295⟩,⟨Z3323,Z7275,Z3323,Z3323⟩⟩,⟨⟨Z869,(R Z5073 u91 91),Z869,Z869⟩,⟨(R u65 Z1689 65),Z6122,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6934,Z2607,Z2607⟩,⟨Z3589,Z7423,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7455,(R u65 Z22 65)⟩,⟨Z922,(R Z5112 u124 124),Z922,Z922⟩,⟨(R Z1764 u102 102),(R Z6196 u94 94),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2665,Z6976,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),Z3859,Z7602,(R u65 Z206 65)⟩,⟨Z1108,Z5306,Z1108,Z1108⟩,⟨(R u38 Z2033 38),(R Z6453 u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2833 117),Z7096,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,Z4290,(R Z7738 u94 94),Z436⟩,⟨(R u57 Z1251 57),(R (R Z5544 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,Z6674,Z2196,Z2196⟩,⟨(R u57 Z3001 57),(R Z7205 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4638 u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1472 u61 61),(R Z5867 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u38 Z2353 38),Z6850,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3418,Z7329,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,Z7483,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5177 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z6253 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2689,Z7003,Z2689,Z2689⟩⟩,⟨⟨Z281,Z3883,(R Z7643 u94 94),Z281⟩,⟨Z1135,Z5376,Z1135,Z1135⟩,⟨(R u57 Z2100 57),Z6501,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2901,Z7120,Z2901,Z2901⟩⟩,⟨⟨Z517,(R Z4332 u91 91),Z7770,Z517⟩,⟨Z1313,(R (R (R Z5732 u48 48) u103 103) u112 112),Z1313,Z1313⟩,⟨Z2230,Z6736,Z2230,Z2230⟩,⟨(R Z3075 u64 64),Z7232,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4671 u48 48) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1565 15),Z6006,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2421 15),Z6895,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3491,(R Z7359 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3776,Z7519,(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z6318,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z7040,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4166,Z7674,(R u4 Z345 4)⟩,⟨Z1176,Z5408,Z1176,Z1176⟩,⟨Z2141,(R Z6550 u94 94),Z2141,Z2141⟩,⟨(R u121 Z2930 121),Z7152,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4394 u48 48) u112 112),Z7806,(R u4 Z566 4)⟩,⟨Z1346,(R (R (R Z5771 u48 48) u112 112) u124 124),Z1346,Z1346⟩,⟨(R Z2264 u48 48),Z6782,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u128 Z3242 128),(R Z7254 u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4706,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6066,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2560,Z6915,Z2560,Z2560⟩,⟨Z3548,(R Z7401 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,Z7567,(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R (R Z5270 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1935 38),Z6386,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2752 117),Z7070,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z384,(R (R Z4228 u48 48) u112 112),Z7707,Z384⟩,⟨(R Z1208 u32 32),(R (R (R Z5488 u48 48) u91 91) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2174,Z6594,Z2174,Z2174⟩,⟨Z2946,Z7183,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4563 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1409,(R (R Z5819 u48 48) u112 112),Z1409,Z1409⟩,⟨(R Z2318 u61 61),Z6821,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,Z7280,Z3341,Z3341⟩⟩,⟨⟨Z888,Z5079,Z888,Z888⟩,⟨(R u65 Z1700 65),Z6134,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6940,Z2611,Z2611⟩,⟨Z3595,Z7428,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7435,(R u1 Z10 1)⟩,⟨Z899,Z5084,Z899,Z899⟩,⟨(R u38 Z1724 38),Z6154,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2639,Z6956,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z170 68),Z3827,(R Z7578 u94 94),(R u68 Z170 68)⟩,⟨Z1076,(R (R Z5292 u48 48) u112 112),Z1076,Z1076⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z6409 u94 94),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z2806,Z7075,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z396 1),Z4250,Z7721,(R u1 Z396 1)⟩,⟨(R u96 Z1217 96),(R Z5494 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2179,Z6618,Z2179,Z2179⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7190,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R Z651 u79 79),Z4572,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1420 u32 32),(R (R (R Z5840 u48 48) u112 112) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2325,(R Z6829 u94 94),Z2325,Z2325⟩,⟨Z3357,Z7295,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,Z7462,(R u65 Z27 65)⟩,⟨Z942,Z5148,Z942,Z942⟩,⟨Z1788,Z6212,Z1788,Z1788⟩,⟨Z2671,Z6983,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3868,Z7616,(R u65 Z214 65)⟩,⟨(R Z1123 u94 94),(R (R Z5324 u91 91) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6466,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2847 117),Z7105,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4296,(R Z7748 u94 94),(R Z465 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5568 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z6702,Z2213,Z2213⟩,⟨(R u57 Z3012 57),(R Z7217 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4653 u48 48) u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1496 u94 94),Z5966,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z6871,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3430,Z7337,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,Z7499,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z5193 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6270,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,Z7014,Z2704,Z2704⟩⟩,⟨⟨Z304,Z4122,(R Z7648 u94 94),Z304⟩,⟨Z1155,Z5393,Z1155,Z1155⟩,⟨(R u121 Z2119 121),Z6518,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2908,Z7126,Z2908,Z2908⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4344 u48 48) u91 91) u112 112),Z7782,(R (R Z545 u79 79) u91 91)⟩,⟨Z1330,(R Z5738 u103 103),Z1330,Z1330⟩,⟨Z2236,Z6746,Z2236,Z2236⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R Z7238 u94 94),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4679,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1570 15),Z6030,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6903,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3505,Z7368,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R Z7528 u94 94),(R u4 Z154 4)⟩,⟨(R u53 Z1030 53),Z5231,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,Z6338,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z7047,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4178 u124 124),Z7682,(R u4 Z353 4)⟩,⟨Z1181,(R (R Z5428 u91 91) u124 124),Z1181,Z1181⟩,⟨Z2154,(R Z6560 u94 94),Z2154,Z2154⟩,⟨(R u121 Z2935 121),Z7161,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4410 u124 124),Z7821,(R u68 Z583 68)⟩,⟨Z1358,(R (R Z5789 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2272,(R Z6796 u94 94),Z2272,Z2272⟩,⟨(R u128 Z3247 128),Z7260,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4727 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6082,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2598,Z6923,Z2598,Z2598⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7442,(R u1 Z14 1)⟩,⟨Z908,(R (R (R Z5095 u48 48) u91 91) u112 112),Z908,Z908⟩,⟨Z1740,Z6174,Z1740,Z1740⟩,⟨Z2648,Z6964,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z174 68),Z3833,(R Z7588 u94 94),(R u68 Z174 68)⟩,⟨Z1088,(R (R Z5297 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1986,Z6422,Z1986,Z1986⟩,⟨(R u53 Z2810 53),Z7080,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4256 u91 91),Z7728,(R u65 Z421 65)⟩,⟨(R u96 Z1226 96),(R Z5502 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2185,Z6638,Z2185,Z2185⟩,⟨(R u57 Z2955 57),Z7194,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4588,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,(R (R Z5846 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2336,Z6836,Z2336,Z2336⟩,⟨Z3376,Z7301,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7471,(R u65 Z31 65)⟩,⟨Z966,Z5161,Z966,Z966⟩,⟨Z1794,Z6222,Z1794,Z1794⟩,⟨Z2677,(R Z6992 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z228,Z3876,(R Z7633 u94 94),Z228⟩,⟨(R Z1127 u94 94),Z5336,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6474,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R (R Z2881 u54 54) u64 64),Z7110,(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩⟩,⟨⟨Z476,Z4310,(R Z7756 u94 94),Z476⟩,⟨Z1299,Z5576,Z1299,Z1299⟩,⟨Z2220,(R Z6721 u94 94),Z2220,Z2220⟩,⟨(R u121 Z3036 121),Z7221,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4660 u48 48) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1505,Z5982,Z1505,Z1505⟩,⟨(R u15 Z2414 15),Z6885,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3467,(R Z7343 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,Z7506,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5201 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6294,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,Z7024,Z2715,Z2715⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4130 u91 91),Z7656,(R (R Z332 u79 79) u103 103)⟩,⟨Z1162,(R (R Z5399 u48 48) u112 112),Z1162,Z1162⟩,⟨(R u121 Z2126 121),(R Z6537 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R Z7133 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4358 u91 91) u124 124),Z7787,(R u4 Z554 4)⟩,⟨(R Z1337 u94 94),Z5755,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,(R Z6754 u94 94),Z2240,Z2240⟩,⟨(R u62 (R (R Z3183 u54 54) u61 61) 62),Z7246,(R u62 (R (R Z3183 u54 54) u61 61) 62),(R u62 (R (R Z3183 u54 54) u61 61) 62)⟩⟩,⟨⟨(R u15 Z725 15),Z4690,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1581 96),Z6046,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6907 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z7385,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,Z7537,(R u4 Z158 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1885 53),Z6358,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z7053,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4190,(R Z7693 u94 94),(R u68 Z367 68)⟩,⟨Z1189,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1189,Z1189⟩,⟨Z2163,Z6578,Z2163,Z2163⟩,⟨(R u121 Z2939 121),Z7170,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4528 u48 48) u103 103) u112 112),Z7835,(R u68 Z590 68)⟩,⟨Z1367,(R (R (R Z5799 u48 48) u112 112) u124 124),Z1367,Z1367⟩,⟨(R Z2292 u124 124),Z6803,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),Z5068,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6110,Z1659,Z1659⟩,⟨Z2602,Z6929,Z2602,Z2602⟩,⟨Z3583,Z7418,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7448 u94 94),(R u1 Z18 1)⟩,⟨Z915,Z5106,Z915,Z915⟩,⟨(R Z1761 u102 102),Z6190,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2661,Z6969,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z181 1),Z3840,(R Z7595 u94 94),(R u1 Z181 1)⟩,⟨(R Z1101 u54 54),Z5302,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2001,Z6434,Z2001,Z2001⟩,⟨(R u53 Z2820 53),Z7092,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4282,(R Z7735 u94 94),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5534 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨(R u121 Z2982 121),Z7199,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4608,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1464,(R Z5854 u124 124),Z1464,Z1464⟩,⟨Z2346,(R Z6842 u94 94),Z2346,Z2346⟩,⟨Z3413,Z7317,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7476,Z35⟩,⟨Z970,(R (R Z5173 u48 48) u112 112),Z970,Z970⟩,⟨Z1815,Z6238,Z1815,Z1815⟩,⟨Z2681,(R Z6998 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z262 78),Z3880,Z7638,(R u78 Z262 78)⟩,⟨Z1131,(R Z5369 u103 103),Z1131,Z1131⟩,⟨(R u57 Z2095 57),(R Z6493 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2894 128),Z7115,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z490,(R Z4314 u91 91),(R Z7763 u94 94),Z490⟩,⟨Z1308,(R (R (R Z5710 u48 48) u103 103) u112 112),Z1308,Z1308⟩,⟨Z2224,Z6729,Z2224,Z2224⟩,⟨Z3072,Z7227,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5994,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2418,(R Z6891 u94 94),Z2418,Z2418⟩,⟨Z3472,Z7351,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,Z7513,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z5207,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z6309 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z7034,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4158,Z7663,(R u4 Z339 4)⟩,⟨Z1169,Z5404,Z1169,Z1169⟩,⟨Z2137,(R Z6545 u94 94),Z2137,Z2137⟩,⟨(R u57 Z2926 57),Z7143,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4382,Z7801,(R u4 Z561 4)⟩,⟨Z1342,(R (R Z5768 u48 48) u112 112),Z1342,Z1342⟩,⟨Z2250,Z6767,Z2250,Z2250⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7251 u94 94),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6061 u94 94),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6912,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3543,Z7398,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,Z7555,(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R (R Z5265 u103 103) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z1929 38),Z6374,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u117 Z2747 117),Z7066,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4214,Z7702,(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R Z5476 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2169,Z6585,Z2169,Z2169⟩,⟨(R u121 Z2943 121),Z7179,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4556,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1398,Z5807,Z1398,Z1398⟩,⟨Z2299,Z6816,Z2299,Z2299⟩,⟨Z3331,Z7276,Z3331,Z3331⟩⟩,⟨⟨Z882,Z5074,Z882,Z882⟩,⟨(R u65 Z1692 65),Z6126,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6935,Z2608,Z2608⟩,⟨Z3591,(R Z7424 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7457,(R u65 Z23 65)⟩,⟨Z935,Z5114,Z935,Z935⟩,⟨Z1765,Z6197,Z1765,Z1765⟩,⟨Z2666,Z6978,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3860,Z7603,(R u65 Z207 65)⟩,⟨Z1114,Z5309,Z1114,Z1114⟩,⟨(R u38 Z2034 38),(R Z6454 u94 94),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2834 117),(R Z7097 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,Z4291,(R Z7739 u94 94),Z440⟩,⟨(R u121 Z1268 121),(R (R Z5552 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6678,Z2198,Z2198⟩,⟨(R u57 Z3002 57),Z7209,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4649 u48 48) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1473 u61 61),(R Z5914 u94 94),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2354 62),Z6852,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3420,Z7330,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,Z7484,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z5182,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z6254 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z7004,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z289 15),Z3884,(R Z7644 u94 94),(R u15 Z289 15)⟩,⟨Z1137,Z5378,Z1137,Z1137⟩,⟨(R u57 Z2102 57),Z6502,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2902 128),Z7122,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z523,(R Z4334 u91 91),Z7771,Z523⟩,⟨Z1316,(R (R (R Z5733 u48 48) u103 103) u112 112),Z1316,Z1316⟩,⟨Z2232,(R Z6738 u94 94),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7233,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4672 u48 48) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1566,Z6010,Z1566,Z1566⟩,⟨Z2439,Z6898,Z2439,Z2439⟩,⟨Z3493,(R Z7360 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,Z7520,(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R (R Z5219 u91 91) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z6322,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z7041,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4167,Z7675,(R u4 Z346 4)⟩,⟨Z1177,(R Z5409 u124 124),Z1177,Z1177⟩,⟨Z2145,(R Z6553 u94 94),Z2145,Z2145⟩,⟨(R u121 Z2931 121),Z7155,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4395 u48 48) u112 112),Z7810,(R u68 Z574 68)⟩,⟨Z1347,(R (R Z5773 u48 48) u112 112),Z1347,Z1347⟩,⟨Z2266,Z6785,Z2266,Z2266⟩,⟨(R u128 Z3243 128),(R Z7255 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z811,Z4707,Z811,Z811⟩,⟨(R u96 Z1640 96),Z6070,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2576,Z6917,Z2576,Z2576⟩,⟨Z3550,Z7405,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R Z7568 u94 94),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R (R Z5278 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u38 Z1937 38),Z6390,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2780 117),Z7071,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z387,Z4230,Z7708,Z387⟩,⟨(R u96 Z1210 96),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2175,Z6602,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7184,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4564 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1410,(R (R (R Z5820 u48 48) u112 112) u124 124),Z1410,Z1410⟩,⟨(R Z2319 u61 61),Z6823,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,Z7281,Z3351,Z3351⟩⟩,⟨⟨Z890,Z5080,Z890,Z890⟩,⟨(R u65 Z1703 65),Z6138,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6942,Z2613,Z2613⟩,⟨Z3596,Z7430,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39540 ok39540)
