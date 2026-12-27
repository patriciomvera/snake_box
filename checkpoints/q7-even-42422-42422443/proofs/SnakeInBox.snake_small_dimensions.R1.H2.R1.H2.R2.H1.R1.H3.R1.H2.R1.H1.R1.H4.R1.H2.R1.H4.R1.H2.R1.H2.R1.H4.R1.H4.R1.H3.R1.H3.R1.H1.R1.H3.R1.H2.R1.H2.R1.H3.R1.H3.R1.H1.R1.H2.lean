import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s29691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 3020251171) (lf 136354072559706) (lf 3020251171) (lf 3020251171)) (node (lf 6107521091) (lf 1022425977399590938) (lf 6107521091) (lf 6107521091)) (node (lf 1974385) (lf 6936804522011184791584) (lf 1974385) (lf 1974385))) (node (node (lf 7379454317793767374980) (lf 810742494416699399) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719405) (lf 95664357539886) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 124808529952848) (lf 14027432081) (lf 14027432081)) (node (lf 17114783959) (lf 8560172059089269456956) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422740499) (lf 131948912214023) (lf 3422740499) (lf 3422740499)) (node (lf 12819161239) (lf 9371909873022863589454) (lf 12819161239) (lf 12819161239)) (node (lf 1126020867820241050) (lf 8117243010447808053262) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3547567)) (node (node (lf 1812127759) (lf 131953073193006) (lf 1812127759) (lf 1812127759)) (node (lf 4094042145) (lf 1022413881831981068) (lf 4094042145) (lf 4094042145)) (node (lf 136355549880520) (lf 882809990501924884) (lf 136355549880520) (lf 136355549880520)) (lf 3178821))) (node (node (node (lf 1138823) (lf 95666437472263) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1044959918857977888) (lf 51132458639373) (lf 51132458639373)) (node (lf 974965) (lf 8560172043696106668064) (lf 974965) (lf 974965))) (node (node (lf 9887652990688889487364) (lf 95666437783598) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080961229026328720) (lf 1116991671688134708) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51133264076821) (lf 1022438076188426328) (lf 51133264076821) (lf 51133264076821)) (lf 136905775325369)) (node (node (lf 83418980840614172431630340) (lf 119853613268999) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622837) (lf 1117010363385823316) (lf 16711622837) (lf 16711622837)) (node (lf 8523571287) (lf 6493992582353198022670) (lf 8523571287) (lf 8523571287)) (lf 3195157)) (node (node (lf 8338730055520019054755) (lf 112162668904506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 1022413881966198798) (lf 55530505150531) (lf 55530505150531)) (node (lf 614443) (lf 7969714098252183502870) (lf 614443) (lf 614443)) (lf 3211601))) (node (node (node (lf 1220741) (lf 13825531982) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 9371873825534146887724) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 1022424878693253158) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8560118009296671146032) (lf 2023603) (lf 2023603))) (node (node (lf 113811198697611) (lf 1116994971095728186) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824083) (lf 963882476215369804) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 5903651734897633214476) (lf 135804250415303) (lf 135804250415303)) (lf 2089211)) (node (node (lf 2214797333) (lf 131950455947366) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 981902373356781654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777873) (lf 7674728318260832927758) (lf 1777873) (lf 1777873)) (lf 3162407)) (node (node (lf 1368103) (lf 13691043916) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 1022408384810631188) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194661) (lf 8117540252421261557782) (lf 7584194661) (lf 7584194661)) (lf 3318163))) (node (node (node (lf 598057) (lf 16107217008) (lf 598057) (lf 598057)) (node (lf 91277957880799342247591950) (lf 7600977388355065577518) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071970524325265550) (lf 1022424879901212728) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564533) (lf 8117540266714912718896) (lf 7852564533) (lf 7852564533))) (node (node (lf 5436219409) (lf 963883579015348302) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 1144026463994675276) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048106303450790821912) (lf 7674737324360576057356) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2089087)) (node (node (lf 7969822190145161576596) (lf 119858310889516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399665325) (lf 1144034160576069722) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798886) (lf 6493992585651732906004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809)) (node (node (lf 7046766629) (lf 819284) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1022420479572934678) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 8117396139432208695322) (lf 8523751535) (lf 8523751535)) (lf 3375473)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 16107044964) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 1044959918455324698) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 8117396142730743578656) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812062219) (lf 963864887183458348) (lf 1812062219) (lf 1812062219)) (node (lf 7583703087) (lf 1080959575597563950) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1022425980218163268) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 8117540273311982485564) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013707411) (lf 139646903238740) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270054) (lf 9371927887421373104206) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810525) (lf 6936669404126758780942) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 1288047087359016974) (lf 102266661453876) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 175925887369248) (lf 1022424876948422668) (lf 175925887369248) (lf 175925887369248)) (node (lf 1117024664621220008) (lf 5903651740395191353366) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293509))) (node (node (node (lf 1335435) (lf 11678048302) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 7895990184446622285868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 1022420480512458788) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 6936768495413189017636) (lf 974931) (lf 974931))) (node (node (lf 112711552835723) (lf 1116988374025961518) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959857203) (lf 1080962874132430900) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 855762003921321996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641238745)) (node (node (lf 810731505810817156) (lf 1135026961791287386) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1116994424494424216) (lf 1135026961187029076) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1040475) (lf 6789194530728616263694) (lf 1040475) (lf 1040475)) (lf 3326229)) (node (node (lf 88253503491431971867082756) (lf 119859250413626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 124807321600014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941707) (lf 6936768487716607623190) (lf 1941707) (lf 1941707)) (lf 3424597))) (node (node (node (lf 188423) (lf 14362386518) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 1144008871808630828) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 1022435873809694758) (lf 5302181903) (lf 5302181903)) (node (lf 1859763) (lf 7674692308155511570480) (lf 1859763) (lf 1859763))) (node (node (lf 927837190414786694) (lf 112159112200268) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339638464533) (lf 1080976068271833164) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 7674566187574735667212) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347548)) (node (node (lf 5972959257) (lf 1135039056419192944) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 9371927891819419615318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120960776274080) (lf 5903633724897170210836) (lf 120960776274080) (lf 120960776274080)) (lf 3326247)) (node (node (lf 10847144907794660253702) (lf 139651667968076) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 963880284776317062) (lf 124807321649172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501029) (lf 7674566195271317061658) (lf 8389501029) (lf 8389501029)) (lf 3424613))) (node (node (node (lf 1384583) (lf 16644104312) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 927837187461464110) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226540220488) (lf 1022435875017654328) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980549813) (lf 8117414170323392626744) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940559) (lf 1135020364721520718) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1144026463994691660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 5903624714399380570126) (lf 16711885015) (lf 16711885015)) (lf 1148555360443678910)) (node (node (lf 120409073868939) (lf 136350985551916) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916332548268) (lf 9372026973210245202010) (lf 103916332548268) (lf 103916332548268)) (node (lf 66527500755045) (lf 855780696156143636) (lf 66527500755045) (lf 66527500755045)) (lf 3391803)) (node (node (lf 11342766245) (lf 16912449620) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1022431474689376278) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 936853186433122330) (lf 7449927759) (lf 7449927759)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 16107044966) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1022418281220735008) (lf 14698504387) (lf 14698504387)) (node (lf 16175194289) (lf 7969840204539308245024) (lf 16175194289) (lf 16175194289))) (node (node (lf 13624254603) (lf 1080958477495304236) (lf 13624254603) (lf 13624254603)) (node (lf 7583703057) (lf 9372026949020989390894) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 1044959921273897028) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 7969930296323065118788) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 117656804704342) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 1144027563506303054) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 68725718556749) (lf 6493974567954688507918) (lf 68725718556749) (lf 68725718556749)) (lf 3178765)) (node (node (lf 10805772432) (lf 117659824472116) (lf 10805772432) (lf 10805772432)) (node (lf 97322144410151951708749891) (lf 1022438071088152588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1007725) (lf 7674539171474529533974) (lf 1007725) (lf 1007725)) (lf 3227975))) (node (node (node (lf 1597603) (lf 12482723845) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 7527082324569524437036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 936838889090973732) (lf 130306155323533) (lf 130306155323533)) (node (lf 111830139851395718072385586) (lf 7674737337554715590692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918828891447050372) (lf 98964972666932) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482931) (lf 963872581684478010) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400518164) (lf 5682272791614206427148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16711884985)) (node (node (lf 10256777027746147745798) (lf 9060532324) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104750433446281242) (lf 138546787418196) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1040463) (lf 6936804512115580141582) (lf 1040463) (lf 1040463)) (lf 3277079)) (node (node (lf 99517145063587) (lf 136351925076026) (lf 99517145063587) (lf 99517145063587)) (node (lf 112163408068740) (lf 1022431474152505358) (lf 112163408068740) (lf 112163408068740)) (node (lf 1958059) (lf 7969840199041750106134) (lf 1958059) (lf 1958059)) (lf 3227993))) (node (node (node (lf 1237127) (lf 14630821978) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 9372062976718496792620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 1022420481317765168) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 972881984928546864) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731791) (lf 112159112347724) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 963882477289128012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 6789194529629104635916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 114852565098911132447113276)) (node (node (lf 12416393367) (lf 1144052852743716988) (lf 12416393367) (lf 12416393367)) (node (lf 8389107771) (lf 1144031961552814166) (lf 8389107771) (lf 8389107771)) (node (lf 1859779) (lf 5903651739295679725588) (lf 1859779) (lf 1859779)) (lf 3359023)) (node (node (lf 783718705347707014) (lf 13825245262) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 1022431474555158548) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 8117315074638915878938) (lf 8389500973) (lf 8389500973)) (lf 3359079))) (node (node (node (lf 1384581) (lf 16912539772) (lf 1384581) (lf 1384581)) (node (lf 105015105872015) (lf 1135002771931168814) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 1022425979681292348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121147495) (lf 7969876246530466807864) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 117656804573268) (lf 11879587985) (lf 11879587985)) (node (lf 12416606375) (lf 1080977167783460942) (lf 12416606375) (lf 12416606375)) (node (lf 1117012018962432152) (lf 5682272792713718054926) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16980582641)) (node (node (lf 119859250946186) (lf 102266258800686) (lf 119859250946186) (lf 119859250946186)) (node (lf 138551150149804) (lf 1144050653250650212) (lf 138551150149804) (lf 138551150149804)) (node (lf 66527500755017) (lf 7231952420594004721684) (lf 66527500755017) (lf 66527500755017)) (lf 3350935)) (node (node (lf 11879653541) (lf 14362132566) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 1022405086678351898) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 6936714450018637217824) (lf 7449731119) (lf 7449731119)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 136355548954736) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1022425977802244128) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145137) (lf 972881983854805024) (lf 16175145137) (lf 16175145137))) (node (node (lf 11476885643) (lf 837765197128482862) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833297) (lf 927840484922605620) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380672499858) (lf 1044959921408114758) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130793) (lf 8117504250012521594950) (lf 16712130793) (lf 16712130793))) (node (node (lf 1220629) (lf 119855693725786) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 981902372551442516) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766861) (lf 7674566188674247294990) (lf 139103053766861) (lf 139103053766861)) (lf 3293453)) (node (node (lf 3422871587) (lf 131953475846196) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1022401787338113038) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 6789122477532624715798) (lf 909387) (lf 909387)) (lf 3457357))) (node (node (node (lf 172037) (lf 13691297868) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 8043618180232095678508) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1044959919126413348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 855785096081768496) (lf 2007251) (lf 2007251))) (node (node (lf 5301985295) (lf 981886982274367546) (lf 5301985295) (lf 5301985295)) (node (lf 1532083) (lf 7896134317226884448332) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 7305586270103599759372) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 1253401) (lf 138547391594596) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 1117024657037197396) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832836769) (lf 972881982646845454) (lf 14832836769) (lf 14832836769)) (lf 3195173)) (node (node (lf 774711505958748292) (lf 13690896460) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98530627489893313900199942) (lf 1022399588717477908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 972881983183716374) (lf 2056363) (lf 2056363)) (lf 3391835))) (node (node (node (lf 335889) (lf 1089638) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 9371756733043346669614) (lf 26941189349415) (lf 26941189349415)) (node (lf 936862535504150670) (lf 1022435874480783408) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566565) (lf 8117450194722365145136) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473613) (lf 1135019265209892940) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 9371927886321861476428) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 8117360102938608271372) (lf 66526426882133) (lf 66526426882133)) (lf 16980484317)) (node (node (lf 14563877013) (lf 112161729380396) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 9150666042126304673878) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280612) (lf 6936696429023057936404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413)) (node (node (lf 3825541159) (lf 138552290541646) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1022401787874983958) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 7674638252865355120666) (lf 16980484269) (lf 16980484269)) (lf 3309929))) (node (node (node (lf 1646737) (lf 17046757502) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 981880383124226094) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948559) (lf 1022438074309378108) (lf 16174948559) (lf 16174948559)) (node (lf 7986798679) (lf 936853188714823740) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 8926314580) (lf 1204243) (lf 1204243)) (node (lf 16577454265) (lf 963883576800755790) (lf 16577454265) (lf 16577454265)) (node (lf 121510733439179) (lf 6936651389728249266190) (lf 121510733439179) (lf 121510733439179)) (lf 139654890193136)) (node (node (lf 270363) (lf 117659421818926) (lf 270363) (lf 270363)) (node (lf 17114325167) (lf 1022401787203895308) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738601) (lf 7231970434992514236436) (lf 66527500738601) (lf 66527500738601)) (lf 3473729)) (node (node (lf 15637815465) (lf 139652339056726) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1022418280818081818) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 6936768493214165762080) (lf 17114718415) (lf 17114718415)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 3959791659) (lf 138553095848026) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 1022431474957811738) (lf 6107521035) (lf 6107521035)) (node (lf 62129454063665) (lf 855785095008026656) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1138699) (lf 837764092583575557) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 1080959575597547566) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 124809066823768) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089207) (lf 7969885255928744820796) (lf 2089207) (lf 2089207))) (node (node (lf 3422773267) (lf 136348368306260) (lf 3422773267) (lf 3422773267)) (node (lf 16577454247) (lf 981897975310270542) (lf 16577454247) (lf 16577454247)) (node (lf 1126020867820175514) (lf 8559964868217642598414) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3383707)) (node (node (lf 221207) (lf 136351119769646) (lf 221207) (lf 221207)) (node (lf 3825606689) (lf 1022418279878557708) (lf 3825606689) (lf 3825606689)) (node (lf 136355549880488) (lf 1044939577087557652) (lf 136355549880488) (lf 136355549880488)) (lf 3195205))) (node (node (node (lf 1204359) (lf 11543085061) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 139654889193596) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 1022408385884373028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 8117504229121800667168) (lf 958547) (lf 958547))) (node (node (lf 9887797105876965343236) (lf 95666437914670) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961229026295952) (lf 1144013269855010868) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 1044959922616074328) (lf 48933972254741) (lf 48933972254741)) (lf 16712114409)) (node (node (lf 10182981059645284720644) (lf 1080983766396960858) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622825) (lf 1135024762163740756) (lf 16711622825) (lf 16711622825)) (node (lf 745559) (lf 6936714440123032567822) (lf 745559) (lf 745559)) (lf 3227925)) (node (node (lf 1351717) (lf 113262180548666) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 1022418280012775438) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133264657432618) (lf 8117288050842128351254) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 1351813) (lf 688133) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 9371909854331165917228) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1022425978204897318) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 855787295105056816) (lf 2056419) (lf 2056419))) (node (node (lf 783705509597364358) (lf 1144016568860000314) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 981896874993287244) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 6936696424625011425292) (lf 119311441649815) (lf 119311441649815)) (lf 2056411)) (node (node (lf 3825410069) (lf 136348368306278) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 8855419057754612645974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564335777) (lf 7969885230639977381902) (lf 14564335777) (lf 14564335777)) (lf 3211559)) (node (node (lf 10846892702916925472774) (lf 131955086458956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 1022413882368851988) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389533805) (lf 6493974574551758274586) (lf 8389533805) (lf 8389533805)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 16107233392) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328842871013457934) (lf 918829988206706734) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1712209) (lf 1022425979412856888) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 8560280138883256778800) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956877) (lf 981897977390645326) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 1080976068271980620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900403601495359512) (lf 8560280119092047478796) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1720444884832141422)) (node (node (lf 1269787) (lf 11543543852) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 1080983764853375066) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563297027211302) (lf 7231862348601457147924) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277113)) (node (node (lf 3825606697) (lf 835668) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 138001461198870) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 855787293628661786) (lf 7584211023) (lf 7584211023)) (lf 3408241)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 3154468875) (lf 16643981412) (lf 3154468875) (lf 3154468875)) (node (lf 13893198019) (lf 1022407286104293408) (lf 13893198019) (lf 13893198019)) (node (lf 13577312604388730732592) (lf 855787294031314976) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9597722763) (lf 981879285692973100) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 1116988373153398830) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1022431477776384068) (lf 5839167571) (lf 5839167571)) (node (lf 66528440295481) (lf 8560280145480326545468) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 139647037456468) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270038) (lf 113256543584334) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 51133398294605) (lf 855768601125404686) (lf 51133398294605) (lf 51133398294605)) (lf 3260681)) (node (node (lf 1318945) (lf 112162266251316) (lf 1318945) (lf 1318945)) (node (lf 175925618933792) (lf 1022425976460066828) (lf 175925618933792) (lf 175925618933792)) (node (lf 1117024664621220008) (lf 6493947550754970746902) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342661))) (node (node (node (lf 1597579) (lf 12080021509) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 8043564137036567134252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 124807321780260) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 7674638258362913259556) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 1135002772535476270) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840803) (lf 9372062981116543303732) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632852) (lf 7674485122781442850828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641107641)) (node (node (lf 98966046916740) (lf 1144034161046044762) (lf 98966046916740) (lf 98966046916740)) (node (lf 1531963) (lf 6845923412) (lf 1531963) (lf 1531963)) (node (lf 8523538511) (lf 6936768483318561112078) (lf 8523538511) (lf 8523538511)) (lf 3162391)) (node (node (lf 88255274378863047984037892) (lf 12483067962) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904068) (lf 1022424877082640398) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941675) (lf 855780696290361366) (lf 1941675) (lf 1941675)) (lf 3490133))) (node (node (node (lf 319495) (lf 14362001415) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 1144008871808647212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364581849158054887438) (lf 1022438072832983078) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1728691) (lf 7969840213335401267248) (lf 1728691) (lf 1728691))) (node (node (lf 927837190347636870) (lf 963882479503720524) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538661720085) (lf 1117004865827668044) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068102) (lf 8117288045344570212364) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14020088513050675347516)) (node (node (lf 5973155865) (lf 1144046255808168048) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 117654590095446) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 855766402504769556) (lf 827491) (lf 827491)) (lf 3375405)) (node (node (lf 11342766243) (lf 13825114190) (lf 11342766243) (lf 11342766243)) (node (lf 963883583311200390) (lf 1022424877485293588) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693645) (lf 7969714100451206758426) (lf 7315693645) (lf 7315693645)) (lf 3457381))) (node (node (node (lf 1646727) (lf 16912449541) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 927837187595681838) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 1022438074040942648) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 138555110105268) (lf 8560136028093227171896) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 10805715085) (lf 1144027563506122759) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 9150666036628746534988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 6936642382528994508814) (lf 136903762043081) (lf 136903762043081)) (lf 2089213)) (node (node (lf 102264984453258) (lf 138550008840236) (lf 102264984453258) (lf 102264984453258)) (node (lf 1135011022429913260) (lf 9372063002007264231514) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66528037642343) (lf 7674638249566820237332) (lf 66528037642343) (lf 66528037642343)) (lf 3440955)) (node (node (lf 11879653543) (lf 17046683732) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1022435872735952918) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 972881983452151834) (lf 7449927727) (lf 7449927727)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 16643981414) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 1022420480244023328) (lf 14698504331) (lf 14698504331)) (node (lf 16175177937) (lf 8117414157129253093408) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403045515) (lf 1116987274514333740) (lf 10403045515) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 9298276001523035996206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1022431477910601798) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 8560226106682844512324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 1080981567373705302) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1080977167783608398) (lf 1515577) (lf 1515577)) (node (lf 1567303803656110156) (lf 6789122473134578204686) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3195149)) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1044959917515800588) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 8117261029244364079126) (lf 893003) (lf 893003)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 12483338298) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 810742497772208172) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1022431475628900388) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 6936768496512700645414) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401540) (lf 981883683739484212) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 981886980059775034) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 5903633720499123699724) (lf 1761367) (lf 1761367)) (lf 136904835801273)) (node (node (lf 118207768879251) (lf 131950321729636) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104750433446215706) (lf 131948912361556) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1576329144852725838) (lf 855785093800067086) (lf 1576329144852725838) (lf 1576329144852725838)) (lf 3326231)) (node (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (node (lf 112163609419908) (lf 1022435872199081998) (lf 112163609419908) (lf 112163609419908)) (node (lf 1859787) (lf 8117414151631694954518) (lf 1859787) (lf 1859787)) (lf 3277145))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 6862999539014284247086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 1130506872374657072) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 990896383438061616) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473615) (lf 112159246565452) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 9298122895628379537484) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270018969750) (lf 6936768482219049484300) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16980549869)) (node (node (lf 14563877015) (lf 95669054717996) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504365) (lf 1080981565830119510) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 855768601528057876) (lf 1859747) (lf 1859747)) (lf 3457327)) (node (node (lf 1384489) (lf 13825261646) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1022435872601735188) (lf 5973286983) (lf 5973286983)) (node (lf 16175177933) (lf 6789194537325686030362) (lf 16175177933) (lf 16175177933)) (lf 3424615))) (node (node (node (lf 1646725) (lf 17046683653) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 963865984614711342) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 1022431477239513148) (lf 14027448525) (lf 14027448525)) (node (lf 8121147479) (lf 8117450199120411656248) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 119855693643860) (lf 14027071633) (lf 14027071633)) (node (lf 12416606359) (lf 1135020364117213262) (lf 12416606359) (lf 12416606359)) (node (lf 1794139) (lf 5903633721598635327502) (lf 1794139) (lf 1794139)) (lf 2072825)) (node (node (lf 981886983751221386) (lf 112161863598126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 1022395190134030348) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 7969822183543728963604) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)) (node (node (lf 12416524453) (lf 131955757547606) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1022407285701640218) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 855774099891585056) (lf 17114734831) (lf 17114734831)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 138554572243056) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 1022431475360464928) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789224625) (lf 990896382364319776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624369291) (lf 837765192095219719) (lf 13624369291) (lf 13624369291)) (node (lf 797232803100295312) (lf 9371873829932193398836) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51133264076883) (lf 1022435876628267088) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130777) (lf 8560262142076933308496) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801122323) (lf 119855827943514) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511308765289616048152) (lf 117654455763028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353229) (lf 7969714093854136991758) (lf 16980353229) (lf 16980353229)) (lf 3326221)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1022405085873045518) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 6936696430122569564182) (lf 909355) (lf 909355)) (lf 3490125))) (node (node (node (lf 303109) (lf 13691314252) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 837764095536480300) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 1022413883576811558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 7231952435987167510576) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723237347941498886) (lf 102263507681338) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466531) (lf 927853680270098508) (lf 1466531) (lf 1466531)) (node (lf 5839052823) (lf 7674521151578461880332) (lf 5839052823) (lf 5839052823)) (lf 1007707)) (node (node (lf 1677910037) (lf 138547525812324) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 1135039055815114836) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810641) (lf 990896381156360206) (lf 1810641) (lf 1810641)) (lf 3227941)) (node (node (lf 810740302977712260) (lf 117661435084876) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217785703672605851654) (lf 1022401787740766228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 990896381693231126) (lf 1663147) (lf 1663147)) (lf 3473755))) (node (node (node (lf 598033) (lf 835591) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 8043618181331607306286) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 1022438073504071728) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566549) (lf 8560172052492199690288) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957261) (lf 1144026464464650316) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 112157031956556) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865737) (lf 855787292689137676) (lf 66526426865737) (lf 66526426865737)) (lf 16980484285)) (node (node (lf 12416458905) (lf 113261241024556) (lf 12416458905) (lf 12416458905)) (node (lf 8389107765) (lf 9372026971011221946454) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076771388835266596) (lf 855771900062990356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565)) (node (node (lf 7046766631) (lf 139651802185806) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1022405086409916438) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 7969786158045244817434) (lf 15906480301) (lf 15906480301)) (lf 3359083))) (node (node (node (lf 1384601) (lf 783720902088310828) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 8855419035764380090414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448465) (lf 1044959920737026108) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 972881985733853244) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 9060532308) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 8855401038958056620110) (lf 12416508055) (lf 12416508055)) (node (lf 121510733439131) (lf 855766402102116366) (lf 121510733439131) (lf 121510733439131)) (lf 3162371)) (node (node (lf 2214780943) (lf 119858445107246) (lf 2214780943) (lf 2214780943)) (node (lf 139650796044462) (lf 1022405085738827788) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642313) (lf 7969840197942238478356) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 15637881001) (lf 14630551642) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1022420479841370138) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 855780696961450016) (lf 17114718383) (lf 17114718383)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 3020251147) (lf 139652607492186) (lf 3020251147) (lf 3020251147)) (node (lf 13893214411) (lf 1022435873004388378) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510992464) (lf 7674674284960909033504) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 927836090164428844) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 1116988373153382446) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 124809335259228) (lf 16174948497) (lf 16174948497)) (node (lf 2023639) (lf 8117504244514963456060) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 136348502523988) (lf 10134659219) (lf 10134659219)) (node (lf 16577454231) (lf 9150566958536455831630) (lf 16577454231) (lf 16577454231)) (node (lf 9224362949183415074970) (lf 5903651735997144842254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761)) (node (node (lf 221199) (lf 138550143057966) (lf 221199) (lf 221199)) (node (lf 175925887434800) (lf 1022420478901846028) (lf 175925887434800) (lf 175925887434800)) (node (lf 131957033337000) (lf 7674728321559367811092) (lf 131957033337000) (lf 131957033337000)) (lf 3227973))) (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 6862972516317008347180) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1022413883442593828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 8117540257918819696672) (lf 958515) (lf 958515))) (node (node (lf 81000834017446539126980612) (lf 95666437931054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961228892078224) (lf 981883681659109428) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 64327672045637) (lf 1044959922884509788) (lf 64327672045637) (lf 64327672045637)) (lf 16712114393)) (node (node (lf 810731505810817156) (lf 1117012563281772634) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622809) (lf 119853479051348) (lf 16711622809) (lf 16711622809)) (node (lf 8523571279) (lf 7674584203072756809742) (lf 8523571279) (lf 8523571279)) (lf 3277077)) (node (node (lf 55528894308389) (lf 12482936890) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 1022420479036063758) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958125) (lf 8560009908611962896406) (lf 1958125) (lf 1958125)) (lf 3260753))) (node (node (node (lf 1613957) (lf 1089620) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 981879283612598316) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 936839988602601510) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056403) (lf 7231970450385677025328) (lf 2056403) (lf 2056403))) (node (node (lf 927820697673220230) (lf 1144016568994218042) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286629) (lf 112156897607756) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 855771899526119436) (lf 135804250415255) (lf 135804250415255)) (lf 2056379)) (node (node (lf 5972893717) (lf 136348502524006) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 9150566962934502342742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777825) (lf 8117459183229922230286) (lf 1777825) (lf 1777825)) (lf 3260711)) (node (node (lf 88859811084653856798556166) (lf 136353133035596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 1022418280415428628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194637) (lf 6936696432321592819738) (lf 7584194637) (lf 7584194637)) (lf 3375461))) (node (node (node (lf 1187975) (lf 16643981317) (lf 1187975) (lf 1187975)) (node (lf 11142328842871013425166) (lf 9371864819434403758126) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 62127843434573) (lf 936849884207251512) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980582645) (lf 7674692312553558081592) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805715087) (lf 981897977524863054) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 1117004865827815500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601361141784) (lf 5534689832924518449166) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 17114783935)) (node (node (lf 6107389979) (lf 11543560236) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021037) (lf 1117012562409209946) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 6789194534027151147028) (lf 1908841) (lf 1908841)) (lf 3309881)) (node (node (lf 7046832169) (lf 16107044948) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1022424877619511318) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 7969840201240773361690) (lf 7584210991) (lf 7584210991)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 3959775267) (lf 16912449636) (lf 3959775267) (lf 3959775267)) (node (lf 14698537163) (lf 1022408385615937568) (lf 14698537163) (lf 14698537163)) (node (lf 16175194345) (lf 7231970441589584003104) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403029131) (lf 94564711235589) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 1144009971320274990) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 1022435875822960708) (lf 6107603027) (lf 6107603027)) (node (lf 66528440164409) (lf 936856487383924804) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10403111059) (lf 981902375571374166) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675349635222) (lf 1080977167783592014) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725718605909) (lf 7969687072256372719630) (lf 68725718605909) (lf 68725718605909)) (lf 3293449)) (node (node (lf 270361) (lf 113261777895476) (lf 270361) (lf 270361)) (node (lf 1597507) (lf 1022431474018287628) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 6936669408524805292054) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 1335443) (lf 12080685108) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 9297942734051098345516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 1022424878559035428) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 8117360116132747804708) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 837768495663366196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959840787) (lf 918836585276473402) (lf 3959840787) (lf 3959840787)) (node (lf 102762974708232082422267924) (lf 5534689831825006821388) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16712016089)) (node (node (lf 98966248267908) (lf 1144034161180262490) (lf 98966248267908) (lf 98966248267908)) (node (lf 33539064487963) (lf 131948912345172) (lf 33539064487963) (lf 33539064487963)) (node (lf 712783) (lf 855780695753490446) (lf 712783) (lf 712783)) (lf 3211543)) (node (node (lf 88255274414891845003001860) (lf 12483084346) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 1022425976594284558) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 855787293360226326) (lf 1958115) (lf 1958115)) (lf 3178841))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 9298239971626505338924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1044959919260631078) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056518695862450) (lf 8117414165925346115632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 112159112331340) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 1135019264605585484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 972895731106496662) (lf 6493992581253686394892) (lf 972895731106496662) (lf 972895731106496662)) (lf 14020088513050675216444)) (node (node (lf 10268893333) (lf 1135043454465704056) (lf 10268893333) (lf 10268893333)) (node (lf 4094124085) (lf 1080981565830103126) (lf 4094124085) (lf 4094124085)) (node (lf 843875) (lf 7969669061156398088212) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 11745435815) (lf 117661569302606) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 1022425976996937748) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 8117288053041151606810) (lf 7315693613) (lf 7315693613)) (lf 3506533))) (node (node (node (lf 1187973) (lf 16912523388) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 9298086850338686091310) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540220432) (lf 1044959920468590648) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 882809992917844024) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1144027564110495822) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 9372062994310682837068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885001) (lf 855765302590472206) (lf 16711885001) (lf 16711885001)) (lf 2089209)) (node (node (lf 119857170497674) (lf 139649520484396) (lf 119857170497674) (lf 119857170497674)) (node (lf 138551150198964) (lf 136347495743588) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243913) (lf 8117360107336654782484) (lf 62129454243913) (lf 62129454243913)) (lf 3473723)) (node (node (lf 12416524455) (lf 119861129461846) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1022438071759241238) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 990896381961666586) (lf 8523735119) (lf 8523735119)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 11611234443) (lf 16912449638) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 124807321747488) (lf 1679437) (lf 1679437)) (node (lf 16175177905) (lf 8560136014899087638560) (lf 16175177905) (lf 16175177905))) (node (node (lf 11476787339) (lf 1135001673023848492) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 9372062977818008420398) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1022435875957178438) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466033208) (lf 8560262135479863541828) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161240211) (lf 1117010364392734806) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 1144027563506319438) (lf 8120639541) (lf 8120639541)) (node (lf 14832853197) (lf 6936696425724523053070) (lf 14832853197) (lf 14832853197)) (lf 3244301)) (node (node (lf 3422855203) (lf 12080414772) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 1022398488803180558) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 8559982887014198624278) (lf 892971) (lf 892971)) (lf 3293511))) (node (node (node (lf 1089541) (lf 12483354682) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 9371756731943835041836) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 1022435873675477028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 990896382766972966) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 1144013270459334708) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 981886980193992762) (lf 12148170915) (lf 12148170915)) (node (lf 5973401671) (lf 855766401967898636) (lf 5973401671) (lf 5973401671)) (lf 9187586568371679461560)) (node (node (lf 14429642899) (lf 131950455947364) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559987) (lf 136347495743572) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832836817) (lf 8117414147233648443406) (lf 14832836817) (lf 14832836817)) (lf 3359007)) (node (node (lf 99517413531813) (lf 139650460008506) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1022438071222370318) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 882809990636142614) (lf 1859755) (lf 1859755)) (lf 3342681))) (node (node (node (lf 1630343) (lf 819205) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 7896017207143898185774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 1022424879364341808) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 1044939578966605872) (lf 8121131093) (lf 8121131093))) (node (node (lf 5435957263) (lf 1117004866700378188) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 981896875664425036) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 7231916387398939181068) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549853)) (node (node (lf 10805780629) (lf 98967589650476) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 1117010363385954390) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 6051252713483388846100) (lf 57731139018789) (lf 57731139018789)) (lf 3309873)) (node (node (lf 2751782949) (lf 131955220676686) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1022438071625023508) (lf 7047028807) (lf 7047028807)) (node (lf 16175177901) (lf 6936768489915630878746) (lf 16175177901) (lf 16175177901)) (lf 3457383))) (node (node (node (lf 1253521) (lf 17046741118) (lf 1253521) (lf 1253521)) (node (lf 131404458745999) (lf 9371909855430677545006) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595533) (lf 1022435875286089788) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 8117540271112959230008) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 8926298196) (lf 14027202705) (lf 14027202705)) (node (lf 12819308711) (lf 1144027563506171982) (lf 12819308711) (lf 12819308711)) (node (lf 6241869851) (lf 6493929531958414721038) (lf 6241869851) (lf 6241869851)) (lf 2072817)) (node (node (lf 2214813719) (lf 113261375242286) (lf 2214813719) (lf 2214813719)) (node (lf 17114325179) (lf 1022398488668962828) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227529) (lf 8117396136133673811988) (lf 62129454227529) (lf 62129454227529)) (lf 3408193)) (node (node (lf 15637749925) (lf 136353804124246) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 1022408385213284378) (lf 15638143177) (lf 15638143177)) (node (lf 16175194319) (lf 7969732118148251156512) (lf 16175194319) (lf 16175194319)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 139654083887216) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022435873407041568) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 7674728328156437577760) (lf 16174948529) (lf 16174948529))) (node (node (lf 7453250302387237781643) (lf 918829990421299246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080961229026328744) (lf 963869282075836468) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48933972369429) (lf 1022438075651555408) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130745) (lf 8560280156475442823248) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836929063844724740) (lf 119853613268997) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 117654589980756) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 8117288046444081840142) (lf 138553297944780) (lf 138553297944780)) (lf 3162383)) (node (node (lf 12013838499) (lf 138550545711156) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1022407284896333838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811083) (lf 855771900197208086) (lf 811083) (lf 811083)) (lf 3457359))) (node (node (node (lf 565253) (lf 13825064965) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 7600977387255553949740) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1022418281623388198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 7674674293757002055728) (lf 2023651) (lf 2023651))) (node (node (lf 113809185431691) (lf 102261426962439) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466515) (lf 8855365009061525962828) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 7969669056758351577100) (lf 119311441748167) (lf 119311441748167)) (lf 1007675)) (node (node (lf 2214797335) (lf 139646903238756) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 1144050653250650196) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832771233) (lf 1044939576684904462) (lf 14832771233) (lf 14832771233)) (lf 3260709)) (node (node (lf 810742502000967812) (lf 119860458373196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 1022405086275698708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 8117450180428713984022) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342685))) (node (node (node (lf 335897) (lf 1106022) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 837765194913890350) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656526) (lf 1044959919931719728) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566517) (lf 8117504237917893689392) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288604689) (lf 1144026464598868044) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 1080976068271964236) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865689) (lf 8117414146134136815628) (lf 66526426865689) (lf 66526426865689)) (lf 16980353213)) (node (node (lf 14563942553) (lf 11543412780) (lf 14563942553) (lf 14563942553)) (node (lf 8389107757) (lf 9372062999808240975958) (lf 8389107757) (lf 8389107757)) (node (lf 57731273252903) (lf 7969714097152671875092) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)) (node (node (lf 3288670245) (lf 14362001492) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1022408384944848918) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 8117360110635189665818) (lf 1957999) (lf 1957999)) (lf 3457387))) (node (node (node (lf 1646745) (lf 810742494416699397) (lf 1646745) (lf 1646745)) (node (lf 8781505959233624260750) (lf 9150566940944269787182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 124807724646468) (lf 14027432137) (lf 14027432137)) (node (lf 16712130775) (lf 7969876248729490063420) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 131948912214021) (lf 1812111379) (lf 1812111379)) (node (lf 16577405095) (lf 9150548944137946316878) (lf 16577405095) (lf 16577405095)) (node (lf 121510733373595) (lf 7674521152677973508110) (lf 121510733373595) (lf 121510733373595)) (lf 3195139)) (node (node (lf 270359) (lf 11677761582) (lf 270359) (lf 270359)) (node (lf 4094107697) (lf 1022407284762116108) (lf 4094107697) (lf 4094107697)) (node (lf 108807456308923179341512744) (lf 8117414150532183326740) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 1400875) (lf 14630568026) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 124807321698330) (lf 6107537483) (lf 6107537483)) (node (lf 16040714415) (lf 7674638256163890004000) (lf 16040714415) (lf 16040714415)) (lf 3506553))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 3154468899) (lf 835684) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 1022438072027676698) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992432) (lf 7969822190140798730272) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812045835) (lf 94566926155820) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 1144009971320258606) (lf 3288719377) (lf 3288719377)) (node (lf 8855378520966094717072) (lf 127558584090728) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2039929) (lf 8560226102284798001212) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 138547391594580) (lf 10403094675) (lf 10403094675)) (node (lf 855785096216887446) (lf 9298140911126400680014) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1126020317460381850) (lf 6493947546356924235790) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211529)) (node (node (lf 188431) (lf 139649654702126) (lf 188431) (lf 188431)) (node (lf 175925887434784) (lf 124807321583628) (lf 175925887434784) (lf 175925887434784)) (node (lf 136355079848104) (lf 7674737328758622568468) (lf 136355079848104) (lf 136355079848104)) (lf 3260741))) (node (node (node (lf 1204363) (lf 11678031918) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 783720898799976492) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 1022418281489170468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 6789194542823244169252) (lf 974947) (lf 974947))) (node (node (lf 9887797121270329483268) (lf 1080959577006932014) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 98962892423220) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 5903597691702104670220) (lf 51132995510293) (lf 51132995510293)) (lf 16712114361)) (node (node (lf 83572884127876) (lf 1117012563415990362) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614280857) (lf 119853613269076) (lf 136901614280857) (lf 136901614280857)) (node (lf 745551) (lf 7674593210272011567118) (lf 745551) (lf 745551)) (lf 3293461)) (node (node (lf 55528894341157) (lf 117660227125306) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 104463134908430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941731) (lf 7305658333195195957270) (lf 1941731) (lf 1941731)) (lf 3342673))) (node (node (node (lf 122887) (lf 14362001413) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 9371927868729675431980) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 1022431475763118118) (lf 5436465167) (lf 5436465167)) (node (lf 1859795) (lf 7305757426680649449520) (lf 1859795) (lf 1859795))) (node (node (lf 7600842263877932630150) (lf 927853682484691020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 112157031825484) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 7231844329804901122060) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 3825475609) (lf 138547525812326) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 9298140915524447191126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1712289) (lf 8117504219226196017166) (lf 1712289) (lf 1712289)) (lf 3309863)) (node (node (lf 10847144904496058220550) (lf 138552156323916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 927851487757353094) (lf 1022420479438716948) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584194605) (lf 855771900465643546) (lf 7584194605) (lf 7584194605)) (lf 3391845))) (node (node (node (lf 1253511) (lf 16644087928) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 927837186387722286) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 1022431476971077688) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114357) (lf 7969840217733447778360) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879456911) (lf 113258623959118) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 1135019264605732940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 5682263785514463297550) (lf 14564384969) (lf 14564384969)) (lf 17114718399)) (node (node (lf 120409073868947) (lf 131952938975276) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100905971885) (lf 1135026961187127386) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454243941) (lf 6936768486617095995412) (lf 62129454243941) (lf 62129454243941)) (lf 3359035)) (node (node (lf 7046897705) (lf 16643981396) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1022425977131155478) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 882809990904578074) (lf 8523735143) (lf 8523735143)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 17046683748) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 1022413883174158368) (lf 13893197963) (lf 13893197963)) (node (lf 16175194321) (lf 7674692299359418548256) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476770955) (lf 94566926286892) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 9298239972726016966702) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 1022438074846249028) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 7674737355146901635140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 117656804687958) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287171734) (lf 1117005965339426894) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725718605901) (lf 8117261024846317568014) (lf 68725718605901) (lf 68725718605901)) (lf 3326217)) (node (node (lf 270353) (lf 12080283700) (lf 270353) (lf 270353)) (node (lf 4765294659) (lf 1022435872064864268) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 855768601662275606) (lf 893027) (lf 893027)) (lf 3211591))) (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 6862999537914772619308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1022425978070679588) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 7674728330355460833316) (lf 679987) (lf 679987))) (node (node (lf 918813498284261508) (lf 918833288956182580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289668610479358230546) (lf 1080966172667183162) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 102762974726246480931749908) (lf 7674512144379207122956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712016057)) (node (node (lf 1237015) (lf 8926314596) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446281258) (lf 136347495727188) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1040471) (lf 7674638246268285353998) (lf 1040471) (lf 1040471)) (lf 3227927)) (node (node (lf 88255274414894044227608580) (lf 131953878499386) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 109964384813188) (lf 936826794463068174) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958091) (lf 7305757412386998288406) (lf 1958091) (lf 1958091)) (lf 3211609))) (node (node (node (lf 1171591) (lf 14630469637) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 9372026947921477763116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1022418282294476848) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 8560136023695180660784) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 112159246549068) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 1144026463994544204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068054) (lf 7674584201973245181964) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14020088513050138345532)) (node (node (lf 10805780631) (lf 1144050653854679160) (lf 10805780631) (lf 10805780631)) (node (lf 4094124077) (lf 1117010363385938006) (lf 4094124077) (lf 4094124077)) (node (lf 811075) (lf 8117243013746342936596) (lf 811075) (lf 811075)) (lf 3522861)) (node (node (lf 11745419427) (lf 119860592590926) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 936830092997951508) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 8560009910810986151962) (lf 8389501005) (lf 8389501005)) (lf 3539301))) (node (node (node (lf 1253509) (lf 16912449543) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 95664223191086) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226540187664) (lf 1022424880169648188) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523817079) (lf 1044939579503476792) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 117656670355540) (lf 14026940557) (lf 14026940557)) (node (lf 12819308723) (lf 963883575726997582) (lf 12819308723) (lf 12819308723)) (node (lf 16711884953) (lf 7674512145478718750734) (lf 16711884953) (lf 16711884953)) (lf 2089201)) (node (node (lf 119859250946194) (lf 98967723868206) (lf 119859250946194) (lf 119859250946194)) (node (lf 138551150198956) (lf 139646433280100) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129454243881) (lf 6936804515414115024916) (lf 62129454243881) (lf 62129454243881)) (lf 3522875)) (node (node (lf 15637749927) (lf 14362116182) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1044959918186889238) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 6789140497428692369440) (lf 8523735087) (lf 8523735087)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 17046683750) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 1022424878290599968) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145169) (lf 936853186835775520) (lf 16175145169) (lf 16175145169))) (node (node (lf 13624270987) (lf 810743599364210734) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 837768493582991412) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 1022438074980466758) (lf 14698569875) (lf 14698569875)) (node (lf 13872496542763149099064) (lf 8560280149878373056580) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7748434236364146507923) (lf 1144031962157006934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 9372062995410194464846) (lf 8120639529) (lf 8120639529)) (node (lf 16980353243) (lf 855771899660337166) (lf 16980353243) (lf 16980353243)) (lf 3260685)) (node (node (lf 2886000675) (lf 12080431156) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1022399588314824718) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 6493974572352735019030) (lf 909411) (lf 909411)) (lf 3342663))) (node (node (node (lf 106501) (lf 13690830853) (lf 106501) (lf 106501)) (node (lf 95119232770189) (lf 7527109346167288709164) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1022438072698765348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 6936804530807277813808) (lf 2007267) (lf 2007267))) (node (node (lf 5301739535) (lf 102263507550266) (lf 5301739535) (lf 5301739535)) (node (lf 12148170899) (lf 102261427306554) (lf 12148170899) (lf 12148170899)) (node (lf 5973401623) (lf 7231799293808627335180) (lf 5973401623) (lf 5973401623)) (lf 1024123)) (node (node (lf 963853893275631750) (lf 136348502524004) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 138546787434580) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810649) (lf 936853185627815950) (lf 1810649) (lf 1810649)) (lf 3178789)) (node (node (lf 6641602578041397330052) (lf 113263388508236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056395) (lf 936853186164686870) (lf 2056395) (lf 2056395)) (lf 3359067))) (node (node (node (lf 204817) (lf 1089636) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 8043591159733843034158) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656582) (lf 1022431476434206768) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121131061) (lf 7674728336952530599984) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731789) (lf 1117004866834595916) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 981896875798642764) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 7674638245168773726220) (lf 1777753) (lf 1777753)) (lf 16980549821)) (node (node (lf 12416393365) (lf 102266124582956) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 1144031961552830550) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 6789122476433113088020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277107)) (node (node (lf 3288670247) (lf 136353267253326) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1044959918052671508) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 855780696558796826) (lf 16980484301) (lf 16980484301)) (lf 3211625))) (node (node (node (lf 1384593) (lf 17046683655) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 981880382990008366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 990895278759051324) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 882809993186279484) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252850316) (lf 9060515924) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819308695) (lf 963883576666538062) (lf 12819308695) (lf 12819308695)) (node (lf 104576584816600607743361050) (lf 6789077437138304417806) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2040049)) (node (node (lf 2214813711) (lf 11677630510) (lf 2214813711) (lf 2214813711)) (node (lf 140200551866543) (lf 1022399588180606988) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500738633) (lf 855787293226008596) (lf 66527500738633) (lf 66527500738633)) (lf 3440961)) (node (node (lf 12416589993) (lf 138552827412566) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 1022413882771505178) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194287) (lf 8117306070738196004896) (lf 16175194287) (lf 16175194287)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 1105925) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 138555109113976) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 1022438072430329888) (lf 51132727140365) (lf 51132727140365)) (node (lf 8892402629997261095088) (lf 8117450185926272122912) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1155085) (lf 927837189676056622) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 1080962874132299828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133264076869) (lf 1044959922079203408) (lf 51133264076869) (lf 51133264076869)) (lf 136905775456473)) (node (node (lf 10182981044251920580612) (lf 119855693742170) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622745) (lf 1080981565829988436) (lf 12416622745) (lf 12416622745)) (node (lf 6107619407) (lf 8560009904213916385294) (lf 6107619407) (lf 6107619407)) (lf 3178773)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022408384407977998) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 7674566193072293806102) (lf 811051) (lf 811051)) (lf 3178833))) (node (node (node (lf 1155205) (lf 13825515598) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 9371864818334892130348) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 124807321796646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 8117396151526836600880) (lf 2023635) (lf 2023635))) (node (node (lf 113811198713999) (lf 1080966174076698682) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824099) (lf 9150512914241415659596) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 8117243009348296425484) (lf 119311441748119) (lf 119311441748119)) (lf 2072827)) (node (node (lf 5972893719) (lf 139647037456484) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1144052852273938516) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810593) (lf 7305793436785970806798) (lf 1810593) (lf 1810593)) (lf 3309861)) (node (node (lf 810742502202318980) (lf 13691027532) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217821735768226848774) (lf 1022407285298987028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 8117504223624242528278) (lf 1941613) (lf 1941613)) (lf 3277151))) (node (node (node (lf 598041) (lf 16107044869) (lf 598041) (lf 598041)) (node (lf 11142328842871013457958) (lf 837765195048108078) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1071971074416623758) (lf 1022420481854636088) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564565) (lf 8560226095687728234544) (lf 7852564565) (lf 7852564565))) (node (node (lf 5436088337) (lf 113258623828046) (lf 5436088337) (lf 5436088337)) (node (lf 103915996881045) (lf 1117004865827799116) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691760790363645214744) (lf 8560136003903971360780) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9335178535360133824700)) (node (node (lf 14564139161) (lf 117659287601196) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 119853613351002) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563847118798918) (lf 8117288049742616723476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522869)) (node (node (lf 3825541157) (lf 14630469716) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 1022413882503069718) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 855785094605373466) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 1646761) (lf 810742499852582956) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 9371927869829187059758) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 114361960783952) (lf 16174948557) (lf 16174948557)) (node (lf 2040055) (lf 8117450201319434911804) (lf 2040055) (lf 2040055))) (node (node (lf 3422724115) (lf 131950321729620) (lf 3422724115) (lf 3422724115)) (node (lf 16577405079) (lf 9298122896727891165262) (lf 16577405079) (lf 16577405079)) (node (lf 1126020867820241098) (lf 7969669057857863204878) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3416479)) (node (node (lf 270351) (lf 11677777966) (lf 270351) (lf 270351)) (node (lf 4094107681) (lf 1022408384273760268) (lf 4094107681) (lf 4094107681)) (node (lf 108807751456828358694338600) (lf 8560136008302017871892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457347)) (node (node (lf 3154485291) (lf 131956025983066) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1022424877887946778) (lf 6107553867) (lf 6107553867)) (node (lf 1144046262788145326) (lf 7969786161343779700768) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p29691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd021a1c6c506850d163628344868f1b141a34ec38d6e3b0a36fc6bf0dbd3dee0278fda804b010c0124f538baa3eda757c6c31ef52a3e0298f52949b011475746fb8df6005a04bc0c3012a025c2de4a2d949a0a241468a2c949b2a3c1408a4c9fc70f242a883990c993f7e32681171fbd3f86248849300653f7e2da8fde9f3f051401e8f9e9fbf16cc04e8f3e9fbb179c2b04fdb81d211347ecc09701893f5e027805304f117362e681a704553f5602a84cc9fa7154c2da81bb049d3e66015840f1f313f267e489c69fa317d4202845c9f9f2c1c016810d03a20c42012c069004a06ea7e6cdcd1b46060468e4fcb8042008c0b64fc993d2142c50147c59d4e1f127e3c6591f8b08247e1c5ef0ecf1adc3b34fc18cb21724365c6b70d951d363f4874c9f7f00fc022847f087d3ef605c82649e4317d423c845e9d533aa41c346cd8d6e1b3275ec2091d791d9e3658f210ecd1e763f4879c9f77204438083849eaf1adc7ab86ca9f3f128c7cf44bd897a19327dcc2a905991f2e3e587e90eb93ede01f8043052a083c1274e6d8cce3eda6c0cd81059239b27dbc04100860ac47db4751902a1d427dbc32105d13ed60ea8c4c9f373e6c031426784ce09b41a44fb380c63e6c0534fb180da01c414d4faf9dae1dca7d6c2b906113eae3f487ca9f531b04362826d06f53e9e2f3855e8e131fc438480629f1711bc7c580629f23018c7c881a89f4b0bb41864fa38f921fe44054fa182a20202134c26903a11cae400872a8fdb20243f686309f3f3e7408f87af8f5e1c8640187209f3b0f642724f9b8e261c1a7ccc3c908c12c1e028805306211fbe3fc87ef0c611c76400871c95ff2c1c57f8b46960f14842958b069f2f1e84389c8030e253e5607980809f27018c0d58f918e721c1a7c7c50d13f53e36272870b80c61c2c3d94f8b9f161c223d8c7b11f171fc43d1473b8fe21cea7c4cea9070905c60af808082df05c4013816e95ff149457f4f8784060d5c1994f85852a17dc13d4f8386220c240868151026d3e060ee81a89e671b0c2fc840d0dd218fc27f47db8ba20d74367420d840608340d445a38b46181479987da8edf1df43b747d58fd21f52409c28104c51d9e40987670dc71ae4371862b065d3b8676b88049d5b1af40b28ead066216847704f7f9e7e16f2795c5c71e553df607380c49ef716cc32385049ef30edc2af4f778ace181a7bac1f706513dce20284349d4b0fbc0404ea38d8a3a8c1a38ea5057e0b047a64f718e16018a751c6c50b76087410f8ea28ecb1f043b247dd8fba168a7aec5d5081a3d727a4c6c50c960afc1608f490a0d201e24a80328dff1bfc4034f6f88ca18227b6c2190b793dae362821906ee17ec1a086410dd11ede40a87b69dab1b140b484131daa3da6362821f02d20d1a7b3c6b70ba20d7414086cf07123d9640388090ee93d8e2fa8f049d771b1475d4f61821a05b2150c68509a90a76150807705393d7e36283751d3d134e36283750dd11336269863f09993d762fa85bc9eb7103c20580329eb31ae43648f579e523d5635c86750bce1b8a2b1c54d0ac52a8632d8aa09ea7154c0e847038e061f6c2d14f518b46201440a87da9e9f1754784824d052a07423dcc8090f713d362098f489e97026c0b38f49882200ca7a3c02f02d90e6e04d839b022a00ca7a2c3650bb209327a1c28d0c0d3d063e988189e7f15442a980329e7b1b1415c83489e7720343ccc7e90f313ce63038f37900e20243f14f359d4e1f82799c8150fc13cc62ed8f049e5f1784796c6b90dc53cae14686089e533c8440947d38ff21f4a793c1ff0506097a792c0ed05453c8e3db8f21902a20123a9c7e90ea53c7e06580c9004e01d409b4f1d80c61d8c385c7df0e153c6e1c983c685db010c0f4819b03750b8e171863b05d902b601f823f01593c6624785008213042c084864c9e2f0acc1a04f158d0a04da789c5f7016602b42e98091043616f2788c2b106153c3e020815701013c360cd81b89e170b9c171866703ea161a784c1eb03d20932783c3e307ca10d2782c6c5042616f2000c00f0002128c1d34f03801e000425383a69e03014c0f68080824b041c0924eff820e055c0924efd841e176c77dc4090b793be60ad81909def01541f480809deb08fc1524ef3822a00fc0934ef184863b9a777cee7015e176c1264eed866e05aa775c0eb03213ba61f986af0c2e1622773c03f01591ce640187389dcb003c003800100c60ee4382878d90021e32771c47d01013b8631784f69dbf201438187670fd60cbc2cf86309dbb163c2ca8631065e1fbc3fc876a9db704140954ec78d863b1a76cc5fd08c13ad624786c31d6a141c20883c69daf20543b34ed58c96141a750cea10a0d3ae62a586610b9a3ae2769c2b305d53b46342864c9d9f1b0c20485048ef720741c487018e021dea766c2b90c993b2e3678595065d3b26361848f1d8f103427f4ec58d863ad2761c65d0ba20d7c3654ec18d8a0ae41a04eb78662189475b4ebf902e1da640487689d7b0aa41974ebb857208641a04eb9834e156a75bc3330b2a1b2a75ac40d091e141a759c6510b9e1b2a758c657062a1a52757c39307c60eba756c6bb02ca0cca755c2810bde0e143718ea98ee63a9e40a88129d4b141432583469d471414750c495092e00ca74fc6830dd1160e03a807b054916062c0807f0b05) (ReplayFast.packedGroup 6 0x17d4119845698933254624855d1945426e0b78116a133128408f5097983605d45f4509581162cf2849c4b717d142461f48586967b09b40614aab8ba2196c365423388ea17d42e982330c3e1bdc1f48aa383f6161a331caa31556198c59e4aa38caa195c551508f9fc2133a83cc6751eaa3d043ee4fa98c96133a119c475080a17d411980e708b908ce20285d308ea17d422e90791f520be4119507984da101483c508d8412098a83cc3c108723b7604580c287830f8c76e423383ee0154202907907860f040408151099e191c11983af0871422e3a98262a11319d47aa8ff1210f1ea440c5085832606a2841c23d037142065eb82cb187141fe1a6835912ad41ee5f08c1302ea2fea119c5bd08ba08cc83d507d8daa0ebc21a507b84da039c14d5079808a00fc21c50778d8a0ae4768507582b204b2839c63b068d417e15c905e85830b041a3507186b62662837c0eb016541b6046816ca0d7060468b506985720c2a833c6510d993f7632d8fdca0cb172c820506385520d34198506180ea0a8a82fc37320bb08641a44499822a1264015816c84cb07041324f9781b611c47cb80a4a0b7173c3675059821a04da750cea103a200a40b6505783fe40d27edc3211fb541560b287f786a21fda829c075024d41460d18558a09f069c33085589fb70ac47ed504d8cb61b32825c2b106420b92824c20f04a1411e107827aa08b083c2de50438bf60ddc3745041874a156a81fc3390c9940f67ad85bca077022c01950398cba196c54f503789b212a281ac0b90be2098a819c1751b7140c6328865b167140be2dd82509eff05a40b3833f1efd40b603c83aca0570a041c2502985660b9a813c33702dd409612285bca0471c8438245938b261b22810c3630dbd407e24584a8a03b084c1a0501b8566193280cc5c90cb21b2280bc095019540561098f16a027023c7735011899614d422b500f836609327a7c4091e9d40361cb83aca01717441ae86caa0131df43d1500789ae1a42794cf290d95203e3d5880ea00b1b2c801cee106613c560868f14a0030e9c3c580629fff1fac3488ffd8f4a1fca7fdc7d50fd53fe618982e49fef024c0614ff58dfe1fd27f9c1fb0b093fc632985690d253fbe0fd85889fdb1c1c3a081c29fd7055c0944fe984320d027f3c09301953f962b48f138b963c4a7eec5d10da13f6e33382e69f9f04c439586fc9f67024c7be4fa7812603127ccc473080a115a7c3c7ab0f993e0e2e786c89e473c8c3644f81881a145c27f4f7981d203227a7c51509fd3c9e0fc85849e3f123c27f4f13874a155a77ac1f90b113bbe07380c888b316bc22c4edd87260f22765c6fb0df93af626c86909d6f00dc7d94eb58d6e3b2a04bc04f012d3aae0108f989d430af47e74815960e3e0a404c0531e9d200e01f8f1290031b0c75047f9807e3bba2c8c5911db91fde35b8eb68fe31ae475547eb8cf23de23f4c0551d691f9e2a68fdc84cf1b1413347df8d7a3af23eec54d1f4d09a60298268841b00ec10647db8d7a3e1a3ecc03b1f011f4635b87da8f93179479347c780a23c7a000c3d900011f0e0768ef486671af419945578a96155a08ec0390239157e2a6855e835700ec0d541ad807606b20d4c03b03510ea601e83a8874f00f41d340a5806e0292050c0370141028e01b80a2814f00dc0534131809204c2090c039024102ee02380ba838b012c0e241c78096071a0e1c04b0385048e01c8122875700f41d541af807606ba0e4c04b0391047e01c811e877701341dd43bd809a0ef21dcc04d07710efe02683be8ac315342b047c190121f1a318c8150c611e9640a87d08e6b205439a47878fbe1e1a3a2c7df0e891cf63ef873c8e2f1f7c38b47938fbe1e923c8c7df0f251e163f887848e5f1fc439747238fe21c8a3bec7f10f211d7e3be875e8e9f1df43a747ab8f861eaa3cdc7c30f351ef63f487dc87231fa41c847b58fd21f9a3d4c7f90fed1d6e3fc875a8f4f1fe43d447978ff21f223b8c7710f791e2e3b8878a8f071dc43da477f8ee21e9a3abc7710f2d1d563e087d88e8f1f043aa47418f821d1a39fc7c10e7d005e40180168e1f200c3c146fb90021bea386c8010e8118c63f5863087231dfc1c842af8eae0aba031c70f00c51c1e38680628e0b1c1c03146fd8e0a018a00bc6fd002d3f661d285cb0cbe109c04f82530346156a197c6bd065d0cc635e83308d931adc36446d18d6e1b42367c6b70d9d3ace35b8eb289ef1aec27b45598a9615622adc54b0ab53f460278fd89efb013c7be4fbf88ea3f427dbc5d31f7d3e161078f849e2b014478a40ad81da02b278dc0551e353d161098f449e331b0c78c4f178d8a3c5a786c1e91e193bfe0208efe824b01040924ee983f63ba2778c08d1de1074602981d0879301541e443cb80aa0f2a1e3c055078d0f1602a83c48dd31b043744e9f8d823a7a0dcc0430371140e36185028a031b0c28043498d8a0d22283c6c30a0d13fe36184fe8a0b1b0c28240b1807e02c2057c03f015d06862a981a0873b15441ce412b808204aa093c041024d031e02780c68197013c0654edb80823b6a09bc051026d032602780c88187013c06140c5809e0312059c03f016504a60208128825b010409641b7808606da0dfc043037d06ee02181ba837b010c0de43ad808a0eb21d8c04507610ebe02283ae876701141d943418d8a)) (q (ReplayFast.packedGroup 6 0x25fc37b89830cde1f742b4897ca2df134c4c386d3130a44ac2e7850f1eb225fa2f9c4d30a62261a269c953130217cc34084d2a2db17242b48ff8a29f19fc185513b92a61bbc4c0496f902e1bfc895896e8fd715343f54953a29e261c1ba8953227625ec24789790c7e453c4c386e90bf214b44ba5169829e04da89dd169229e261c2fc913aa2d3254c31f914f09a6261a8b3c6ff21b544a68058f371e85254e894897912a625ec8a7898722d2147c8b35169a29e1a0c4c351598d923fd4348514d86ea0d22894d14f130e1bb48a789870d0244ac4c1912912fe177c2b582b906ea1ba42d885ad068241dc1a586d7130a170c365880d10161f543d4855f0d220ed426b84ca8aeb07842ba51298ce225fa7ffc3b508c6115a7fdc5e30a9a15ac7ff4953a29e261c1ba914f130e44a44a986ed1305254e4a98979229e261c7fd89750bf23a7a7fdce9f0da626142e1912b0b5e13fc4bf85090a9a15ac7fd86c88f4b1e944024ffb9ff620324a9c9532253177c4bf495392a614042838ec5081225d44b9846522b1254e8a789870d021b4c7a7898512e645a48a6897507f6456427f85a90b7616bc37483372252254a8b5c80d0f6a18124a9c5c322561b2440687990f6a1094304809f04fe0a341288952a2b31b4c4c2914d12ea0fec2e1912b0a121b244bb880d0f32108c1d2897ca29b170c8958ec9229a14248ac5169a29e261c7a789730d0211948b3c97522bf17e426951598c0a3cdc3644f498a0e104c7a4514fa2b2457c294914f12f5459624784caa29f10348b285070a5e05a48a78978a2cb123c8b1c52f12f145860d99122a29f209c414848f1d8a059c79f907692df1b243658817229e0d6c4b7515f8a6225d28aec67f1d9944a68948976a2b345644bb86d3130a178489585c30c7244a488cc6c9223220128a6c97f0ace25f2894c6d3130a14448a6912912e5456e2b98690a2b319d44bf4ecd8d8a3b328abc7a90d2145560e88308a2a7103422b51518ace177c7a1514f8dfe453c895900b12a645444bc867705663da441488270a123a8c0b3915112f220643d489770a2225cc8a99123036600cc24a8f4ea2a744ac333898312fa1364348856912fd454624789770a223d3c4b9514fa2560d848058952a29b143489fc9850da744ac89f86690cca25f44bb896f1306453437586f50daa1b4c4c389810cde178418a85730b821a4c3fd8fab0f6a155c2ac86070c0a3d0c1cf83a5034609fc231895312e610c421a514d8dae44fa8a5cf2d228b166c19751438eb61ea43f782cf093a1a5289fc6f313061bac37a89871302450c4bd8517228a44fc36f51498d26451e3d487e4a27f17843378f2d228244fa7dcc3151f7144fe40c87a910361ed48958f430d26254c18a913e9e87171c7a151458bc219bc2df85d912a625f414685730c0e44643f051438dd614a44c351418ae625f289fc36712dd44f634784a8a277149c4ba5139a10e3cb289bcfab0f751e6e3cd84268f9b155c211879b8f361f32896c3ef076544ae896912b130944d62f0876ca2571bcc8954faf9f5e0e12899c6c10d06433a898c28d070944be101832ea25b196c4bb512b930619544bb510d8bc219bc2b9910d1e5944a67a7897aa24f11cc7b95125873e10f27fcc81b10323eac3d485590d26068c7fc5115a22a206a891c2b31da60b940ab81268f831f043f15121a152206288fc5730ab2446c349511d8ae6155a88dc7c10fe941467d59050a2333a9c79651178ace155a88ac7b50c0d444e31f86b4a22319fc1908f10a21f19741aa86caa21b3cd4302510b8cb61b2234fc6a90d3e1932884c10921e5441e16481a8a20b0444087864ca207022c0718ee7015e42ec0619045880a17f4822510181aa028c38a877d088a0ee287fc0e5032143f687786fca1f7128c07d8120a1f316942d78438887f10fc2d48436a1ef0afc10e8346a1eb0f3c1c7811f21ce0e9a879c155024d07162ae81c4a1e315740e283bf0eae1d22877c70d0386095c06150ed806e036c37e50eb89820f227c9c7050e42047a000c00101451d1e251845f871e0e9a22cc45908bd0a4e3838747052515d6025803b03263e4c0e2870d0e6e1bf42ba81aa8e370e9c3c5871aa0c301ec83050e98b4a16bc21d50458bb64112873c78b0e5143962b38b54a1c71dcc1c34f93807615b42b38f92a1c31c340e150df820a049a79cc5c31e7143761ea8708a1b7170c32e835b0d95436615890aea1af1ed43bc44318b5216ec12644298bb219a436f430f885210c42de4307861e190418350d5828a03ec25c8130a1a70c6c2b481aca1a3044c32650cf85621932866c19d03750b860fa802d02120b840dd471980be016c03081a90e7e1c9c38c90cb823a003405050c1a18206a2864c107024d0bce17f82f30c99431e07e811ea18b023405750c3813205b2860c73f0e4d42fe3958130a17b0af401941c98e82072285dc08b01c60312371cea71dae1b8a85cc6490c7a0c323b6c6bd0c4e1ef43b6881b0dc5189e313862d216f3cb485acebf065d42ce0f881ba9e733ce436450b183e606e2857c67f06113a960228ea4a15b0f7406f8f8aa157123c26750a98f521a4a853c58d1e5942967d18556a147034c0688dfca143037c06a8d109ac7128c4c7446d807200f401d8d6288d311a402d846ca13f0f7464f509d8326071a119c475080a) (ReplayFast.packedGroup 6 0x2ec25acc2e721be0c2a5a7cb5921ca2d3a86fc14d21bd476e2ec8637024a1b7c37a853f0b02476a8fac14f217147ce8f98bc7058a2efa8f9c2c7059230a28f8c07b036a04b28eacc1118260df46074aefa3aa2bba8f7c38f22f947b621780aea3d315446b151e583c2076c61151e3807a00ec61651d787be0f6c6454f9183263e42865c15721912bbe2ec8637024a1b7c29f86f515dd42062a883b0a08f035c06f8b8c982b1c848654be1938215a44df4aef8bb218dc09286df0a36176431b81250dbe16d4823825315de09340fb8be102ae03b460a4d6388660ec25f0c6490aa218dc17591dd0652057c0a88be118e310cc1d64be18c7a191c2688be1179a2f5c5dc8bcb17a62efc25c855516a62d3c2b58b4c97c3191c31b863d09a219241758d6318f631c45f08c6f18ea12e425191bd1641358e8db8c91194642046b150478bb218dc09286df0a76411a8c7c039007a2f2a823d18b05b20b0c0f98221208e08f48ed918f01be46dc5eb8b930282321c17b8bef01f604743928717014202145db909b81ce09b41515047a3160b640f9804315de176431b81250dbe191c2da864904a2475c02982f505f6411c1a080e3011602bc79f85192135475e8eb8c21183630646068c0f0aba180c50850478b5a154c0e882f5208d46060108065015d2c4e2d685b308ae2c4a577c5d90c6e049436f85b50a762bbc8c0824d23c30b648c551818bb2049431b86df0a762bbc0ab85b503ee0ca416c825301da146c60ad1cd024d2bbe2ec81250b5a16d42a9855115de0f1c03f91e104a230540e882f52176411a60ac5d90b6a04948f082510aa22bbc1e383e307ce0f3403c83cb0c7a16b432391e323ce47ac8f28c3b096630548c7918101be47a48db8bd6a3d7012c0238b9ea3d300e40a08bc90e15479e04580c6a3c742ec13c51e18c8e154457783c707ce01fc03c83cb0c7a16b42da82a323c6478413e91e585ee133a8f1c2fb099d2bbe2d685b315de07dc22e80e70546478613691b7190d2bbe2ec8637024a1b7c2da8aef04a146b630191ac987730ec62e81d7189930ee0f281db1875475e8db8c5d070231ea8c7d1b7193d2bbe2d685b308ba038c045851b015d04962d685b30b6a15442ec8367024a2bbc0af86dd0d621bd4375854123a247745aa832900d201c48c791d7078e11741d7808b086a02ba8ebc6470b6613fc2d6845723ae46dc64f844313b614a44e74b1397ae2f445e18bc10c062f34221855d16253fce30d8ff2a3bf03f47cf4b5580ee01d41944aef824a0d9c31e86470aa21bcc37a8aef23ba0f245aa84cea3bb01f403f832896ab04bc5aa51dba36e30828eccc9d0c06316a8ebd1b719312d568e891b717de0bdc6434aef86ce049457786dd0de61bd48e891810dd618f432385490996118c8eb4b5396962d542b98b52a3af46dc64c84b513ea27bc4fc89f3221b17048865181a36e328a577c12506ce17640ad918103212b1e22184b515dd04960928545158d469e0a78190a30301b48c04bc99792128c63e4ac7958e04941b386dd0de61bd42c091d7234e328a8ebcb390b02469c6528bd70942279c18a898e967305540964b3596722cbe597856716692b1e09285b30bb21b7437986f50a8e1514635858118ce31a463691d723b2318421a849f158b2b2c5638569158947666338c690c7a16b42d986470aa20ec41d78f070876318c22b84cb047e110c25a8c4f0c062bea8ebcc6b0aa2105420d83b118c145f625a917c824b1bd409286f30b0231b48dbd1a5236a46da092c367024a1bcc37a91a6a38f041c09551a7a38e4692092d1d718420d9c37a86eb234e3b6c5f7804102ea3024092810700ce3cfc049817b176d469e610855323b2469c0dd81f1232d47664cc8997132a267c1c185df1eaa170488a51d78de6475637a8580a3a70fac8d751d183f6161c03e8328a317154c8c551cf9dae1d628e6c027015d472e22783c6a393155460b51c7862a46728e2c2ed2171470e026804917cd47061c18c54a37f185c2c051bd963a15a458d51bb8c7a191c26751b987ea161a8dbca110ad228228dac56b0ae6281a8d9c55303ea06ea8d8cc17094630728d7c551075d46b612e8292a3571da4197482d905a20bc0404829904e20a404051a988560fac1d65185808246128d3cc3917ae0b2463651a5941628642b38a12a347055c096519fa33e27928d0c2c9186d1e2e031878b0755467e4f1856713c146764cc89970ace26528cdc06b00d216128ccd1830d69465e636838318b946562a8919387da0eba8c8cc1f18d60e0c62d518f82be02040fb918d83e6093a8c5c1f3037546266088c0b05922ef28c3c1eb03a14616083808d1e7d460e03e807b0b09460603b80f101d63f4a8bfc5e10cde3cb2385c70b09bd45f61ee8443077245ee804846aa2f31e443d9517782a6130c8bac3e709e145ce1c983aea2e31e1c3d944c9881a1172263c4c7099219328b7c0ed1dcd44ee15f821d068104a60aa8128a23b176c1294f498ca644724bec69d0d4e19324bcc0eb087525d6881843a92df03947fb44d389a625e489d852f130d254e20485150a051f763258f488f9b16ec10e821f100117ce1d287cc89a7134c4c386d3130a17cc4b985cf22de25ec4b78f5512fd17ce4bf84d3130e17cc3e988191ea917ce2f9897512a626042fa8479080a115c1da84d3130e))) (q (q (ReplayFast.packedGroup 6 0x37e40be8da8801f4a3407c805d1f260f3408f87250e2e009c0178c5118a6028c0078087010a3754695810d022a044c6d4864d016e392c34f90eb1c8e43d41e88e451c9203a42c583ad08ea031205bc0f900ba3e4c1e6811f007200bc91e80b71c92472c72352699ace00bc9348e4b09464a12946c049251a36a2934cd67005e0fd49348e4d094e4a2e1d78e44898b13142785269a4d236a40868dd50a7249ae0bc8df8a4d314e493b526787ea49aa12ac4a324c610cc72240b787a602da125c24b0b56095217ec441088a49ba052cd67251637e4052802f247e391425184a71c960b8629c8e4c814b359c0528da924ce4a349458df9029e0b8402e80f9004e008c00d82fd1f26391406680811dee0fcc7238e4921ea036c20a9268a4cf314462981450286392c71b9267251f131493c528d805e0134723813525014a2e0528da92513043417fc1791ba90b860528da9005e0f3417f8e4705fa39141ec83d71c9639240a984c3249611ec1e240a585c2391c1f482fd1c8a02941ec83d71c964a1e7249277064f0574079924a814b0b8472382fd1c8a0fa46b3813b009200e402e8023005a0c9c9438075019a1c2438a817d1bf248cc07980e519a6392469580a5044206e2943c01b1dee49fe0ae927782fa37e2932d2651a550c9e1938e4aa43f0f2425981309e1701d491980f319a61074724432785c2391c17e8e4507d2359c09d80490072017401681bb05860adc87d87251ee23c2c00d80cd1dee00b40dd83e9064e161a181c0db1c9102de25c804900ba009c38f87250f1a3dc41dc80cd088202dc93742ff879e0bf472242e1805a06ec15b8d6705c2392c1fa8f0b07ea1acc2c342fd805e48fa170c02d005e4a1486a872d0e4204ec90f90fa80bb00b40e982ff1b520bf471b81df03ce38a4727830307d20fd41f78e471c9639141708d6700ba487e16181ba85c30bf471b81e71c9e077c71481d91c66314462982e09c871104062430385fa38dc0f38e4f03be38a40ec8e3318a2314c90f82e185c20c0c721521f85fa38dc0ef8e2903a600b490f81baa4d70574919521f85fa38dc0f38e4f056e3c2a030c02d03a1017625c806100ba43ec251921ea2e345c426f42fd85fa38a40ea927e85fb0bfc6d4805d01f200bc93b82fd0d0a38cc0ed8e4f24f2392c9408e47097204c4396872124d60b0c16c8d6721f64a1691f8e44a5030fa41e45277a4ee4a02941c3e507914a0672781db24ff38cc17a8e42a4fb10cc0575277a4ee49aa93dd27319a549e60af86b324f149de6288c5305c2359c01782c305a60c8418f8493247e391493b8e4b24f30fd4278527785fe36a402e80f921f61c7c39584b7026149ae0e9802d03750bfe0e98c5118a649ac71b82fb05fe38cc0ea92671c5149ae93581d903be38cc1768e28a4eb008c00d83eb1f2949ce20a927181d602ba936c6ab220949ae9358e4f03b6079c71982fb1c6d49ae16181051ace018402e81d301f2009c6288c5324da4414333926b0b0d49be0628d2aa4db0414087863305fe0b9a935c07907d20fcc1fa83ef1c8e39247258e450946048439287870e8e105420e9269815e334a933c111005a0b4c0dd526582f605dc6d4810d1ba9498e2519261875a39121c9c39307c60eb292fc0db083a028a92ec0870145496e1e883b8a4b3441409b525785ee390a92acc5118a605ec929d1031a55494604580e3015d0bbe17c82ef0c99493e0fa8ef6a49b02343fc521d820e487286ec04d21b9492e00d80230101492600c802101010b6e084812685a70b6c169864ca48f0f44221846a982b1c4c60a52458842028a800c04d071e4002921c2d3037549060a090c69dff0b5c77f408f811e02442de523f87de0eba7c9c0391f2548f601c814507ba3e4a91dc9ab132a0d545065239871e15741dd40a5810a1074052523782a6416291ac0e31dcd48ce01f80eb0101113622684510b7948c62fc86e89dbb1164202845721d217f476e47df869a1f7a917c6510d9548b610186e288530d9c2144fc9872e0ec222acfc908aa48b428889bca45b277c22ac50d0a1e26e2229c45308aa16f2915c0fd094e43d23c0c3cd00f21e043a38415015d48a607e82c90239489e11280a4846301ec03e8588845308a42ca8230a44b064c02587050e0e1ce43a081a90502070a0e3c741038d488e03c8077075e00c40dd522181fa0514250811f243f1ebc26f521d82b2049a90dc1d10052030a3c8c1d5032606b2002c7911ee200141dc521987e6161290bc03d07b23dc216ec2dd23454856126825301da02ba909c5b50aa647cc057807701da06ec126521189722fba907cf0904d20c2a053c0d7014d482e0498f3ea3e716d49054c5f809e019413e82a2978b47cc6138c5f05962f12906c0d1176104963798124a417094c8598250a413180c60d52078642462a902c4a3233d479686f8bda966b2ef40a28c1c966715ac59547bb8f6a1eea575cb33166a0e945758ae58ace2b92599c5730ad22b8c1d28b32a3af475c64883d7193d3ed68f28fb51871480e1659084a3f718642c051db829205045e94aef81c63b72092c12515de47ec8ed9205240631b2902c37f18f6480e37a91b6a403010c01f8252a3ff035c8fec087014147ee8ed8aef024a160430c91f9a3f2317c1c08c4ea3f30dfc1c18c50a167154c85951f7824e0b9a872c0e101a6) (ReplayFast.packedGroup 6 0xc0c0a783271c9203cc93a80811c8a0f942518e47009a3e4a193c7af0606053c0998e4b1ace0c9c2518e45085601340238e471a560f8c072924a8857359c3d7810d1baa0c0c0998e4b064e09540078e4f07c2029401c805d005e1c14389842b00f203ac9318cd3082a4972215cd6701f2009c3d7810d1baa04cc7258327094639142508e4d014a003c72783e100ba095401c8f710e4a047416187050e2600b493e8cd3010e028411081b71c520b2492b8e36864f1ebc181814f04aa003c72781331c960f840528d6700ba03e4013802300363e4c08f804d008e001c00587251c8e34ac38b878701ca02041f18e4524be49ec1d34303864e1eba12ac7af0266392c6b3802f0856128c2508e451c9a0c0c6fc80df01ae392466983eb04a90c0e0668027029e49d493e8302885710ac72380cd0f5e003c72781331c960f840528d6701f2008c00d84690102054471b868f096a1382234c46900fa10ac72380cd0f5e04346ea800f1c9e04cc72583e1014a359c01383eb1c8a0e3c3548cd30f021e3484883b90882031469580d1032237e2848c1331c9610ac7cec4b51c8d1aa606680cf218e34ac38f80c50f1a110425a83b888d3314462986a91c9110ae0998e4b1ace00bc23484a30942391472683e30726095421583038606334a234c0a51ace03e408f80cd0f5e003c72781331c960f84052802300361ca43c184691c8a0f8c04081511c6e1a3c27244698f5e04346ea846924d50f161f2844f078911a639487830e4a1e1c3c987af019a003c72781331c960f840528027029e492c1f28e4901b603546698d2b1f3a49cc85d83ab088215cc23447af8266392c0528d6701f236a43d78e45094612dc08f90bf0e3d1ebe6d481331c9612dc93b800f1c9e04cc72583e1014a359c07c80270046435472383e30f5e334c075927d246639340ad84a11c6e1a3c27047afa1aa391c1f18da90092003c72781331c960f840528d670072017407c802f0f5e38dc0ad924b019a03943828f931a561c4c84847af9c8e0f8c1f0805d01f200bc34784e124c61ebc2508e491d4b10ac72647af80923a92270c11f0f5e138286acda90092003c72781331c960f840528d6700ba03e4013802f21d64354396872b0e42047c2508e4d24fa334c8768e4907d610ac93151018eae018a875c3e10072017407c802f00f2033407580e521ba3e4c6698d2b0e2a42469318085082a028a785c42d015d3a9685f90ec98e3314462986a981b61aa2350c0ef23d9120e352869b220904ce09980b702660c9e9448df882671a8472381331b5201240078e4f064e39241ef815d014a359c01c805d18a2314c25d844309060fb4722838f07721e3437e90ed0d5303549298cd28907008c00d84828d4304cc6d4815d0046006c1f38483810203940c38d2a82670574011801b021a37540998e4707ce020407282e1830a34aa099c10d1baa003c72783271c9205740528d6700720174011801b005e04cc72283ed2466020466980cd010e437438a80a3082a0eb2099c04d021a37541ef803900ba04cc669808701b63e6c92f4133821a3754013927324560b82052cd670272017c0a0813b028a050c6fc8da91c9638dc0868dd5014a334c04384831c8a1314723838f02663924193c3f1064d13166288c5307ce130c17e926d09e1120e6288c5307da0bf488286ab026a13c217ec6a1098904ce20e925f0e2a1e141d384a705c102966b3813b1b52050c71b81451c9605046fc805700be04e40078e4f004e008c075923307ce0fb41f88e471c8a392417e927322f648e417d8e32801f359c011800f014a05040a28df924ce392a052c00f0046006c0528e4b07ea499c6fc81330102038c93241338046499c0a98da924aa37e2052c0a5001e359c07c802f0266047c39287870d5210542418e4507b21d1c8488e468d53359c946800f005e04cc8e6805d01f20334077923d1c91120e07c802f0266047c3948783251a0174011842d1c9248f41ee80cd01be137c7528df9029e12dc6d440a5801e359c01780a50d5a392c099c4a30942391472683ef18e1029605286af1ace38a471b82e30592263a007c00f0d46359c9468cd324d2003c3548e4b028a3c2c07c811f0e4a01740178483026643ac7c9923d242e0f4c7248e451c8e0f142c58475075943ae9258e4b01ae036c0678df91c9243ac6954f0b80ba03e41e683f306063e4a099c4b319a649a407c8d67001e1aa47258145023e1c7c3958483249604cc0988da8890703e40a2811f0e4a4a3402e802f019a48f490b8e491c8a162c24183ac8d534a3402e80f90046006c01783f50d520ebc7228f0b1b5204ec93f8081019a3e4c1eb92869e170fd4946805d01f2008c00d8153010203347858f93079e45dc7234f0b821a3754043801b07ea008c0a9808100be05040a18df91c6e0c9c78580e524f2392469584b30986391c1c79100801f359c6288c53001e04ec0a281431b52392c71b928f2209003e66992691ace03e4011801b023e003c06680d701b6033c6fc8e491a560fcc19380811c9643ae0a7926121d6391a930cda90e3e1cac86a50eb804e1a7e22780c4801f334c93480f91ace4a3402e802f1f260f3400784150d3e0f64930469f9ace334c934800f082a4a3407c805d1f260f340178e4b24c20f340178c5118a60f3c1eb8e471c9243ac1939105016f)) (q (ReplayFast.packedGroup 6 0x3b4c85882e6a3ef0acc89181b900f607cc8fb500f8422403a954c151026d4a9e1449114a54b3f9c0658095068d4a8e2b98c70a543085c0e781a0a53f3f044028ed71d4e19642e49005066618ac2cd8f2ca53b172432c85589e9b102428142b78c960adc7a68506a53719bc32887750ee61bfc75390a70d9531c62f28c70a533104c0195297892a104427f529588123cc2949c1b3034123ee47d8f3e9dc7191c2de4485842617549458251034615642b290ed08fe1214862448189023b8a948c5c10ae63eac3da8f4908361812947d1150cde0df48e7528d8bea1172945c5d504260932944d27721ed473e2b99121a24245fa88ac5e10b8245fc2b9911486a70d340d38353239e3ee2943c35912b94996402859b24c94a161098ec0a4ff083c2ea85bc9eef0a247bb4f638baa10347b1527b891e3d3a93cc2b9068d49de014802d02d945268a48606a4df00a41089214a10f421c8bf512f86be07fc1418ec30b9a1d3c4084f299e523cb21a9c2a906a644ba599c57316653dfe3628f7e8b6f16dc9374ffb87b23fea800c3cf2001317e0348c5e800b0134002507d8bae41f2856c14921593f8e02a8fe29f5f0d347d7510f87ba443a875c3d321d53a9632d8ea49b53170c6d44c718b8631c2916c34f2459484e2d392128c4f165c3134fd38b4e3f4a90bc3d3242d3e560288f94a453050c914522781b2489a91cc3db247110ae208842aa4070754901474787a61d1a87dc13f21f507160ed81c4a20f077c8834ff18ce23fc22a7c3ed09e10e462a78390847b03b411e478f86c61e3a921c1f3248549d61f783aca10b07548424f498b823d228f9c5a723e5436619090d88fd717a43f5508383e2420a851c0d52145428607090a08fcf19d43f3426983d609a23e1c1f70f8525c62698970a4a7038c9295235811648d2939c1552191479e07191e69e370f8c78d4f0d80863c32937c4e1013605ca936c34d05123eba935c35b05123eec86d526986ea3b027dcc6571f713ebe7d787dea4cf07041845049852a4122932ced7065d498e17490df061916362c68595216d05c60fb8170847b07c411e82a4a4c30fcc30d8ef485bb055c16e525b87ba038437e525781de02ca92ac5d70dbd0b7616e82daa4a7022c85d923d8bfa030a915c5fd1fed45e625a921722f2137a90bc4b508860ee28f6c07f00f20a8a8bdc049027e1c220d5c1db0aaa064c0d551738bea187c8b8c5a908b9445e27484cca13303f40a29098a21f111c23550f182961c22876c5d50c3d43ae25a84e2a1ab03b417e50d381ce3fda868c5b10b761182217c0ef085e4312863c1b9006248fa85fc09b013216f2848c5f5080a174c2de501f9002406e0b380329f2b053c7ca4ffba2e20e9a7cec6c520353c2e1ad83151f823fd47f84ea58a22407a719c3fb084536a6146900b19a73cdc3044c718512181a629c5510c8e18f42658b4987ca0f1a584cb091602149c5a44b098a5a148c5844c5182aa0642535c5f90bf629aa3d7c6390dbd1e3e78b86690f0316ac36f405f80be10d23b2c0b91a591c9e0a78137092e13fa21bd173086d1aae4068fab0ab51aa62e09116898b03947d3410b82aa049c864810b0a0910ae015802f092a05ac28243bf81d60bf60468ee685c319e426c8ffa8393170c88740a5842a027202fc5db1dce10fa02ec1a71c5100567b887b309c5003e6288c53001e01fc03d80a51b520054259805d1c96120c278405d802a3e74017800f00fe005425983c8802b02946d48135002a1aa4723401789860f2200ac00f00fe00bc00a83cf251500560528da9020a359c00780171c6607b471b81e91c520b240f78e4f00be04346ea805d24521c7c39287270f1a1cf43b28015001e01dc0138441089249ba00ac3bf07720054869401785c238dc02f80a51b5204146b3810d1baa003c0e481f51c5248a400781c903ea38a40c980171a5601dc01380c304ae0174870871e8393005c695800f00ee009c06280c304ae110402e8e4f0aba0efc0e4879485c3005c6958027001e01dc0618257018a110402e81f303f638a4727819321e1022627a89ec802f11240528da9009a017c0828d670072017407c8017002a0ee43c7878d0e421bf406880d51bf2392408f842b0a86392a00bc04d00be02946d481051ace00e40868dd5001e017400b83bf077215741c78e4f1c8a07d40fd8e291c6e02247b88725245102260078077004e035406782e0802f02946d4810d1baa0224026805f020a359c01c800f00ee017407c80270f1e1e3400b86fd071e03540678e4505c339247858cd280bf02946d481051ace04346ea800f00f601dc03f805d004e3144629805f028a050c7258e3703da131417e81f303f638cc72391051c52393c0c986ab09e212cc1708731818a030c220825721e11aa6007802f00fe0f22052c00f005e01fc05284b30792029425d8e4689c304548684469883e04ce0428132814b02940be85471bf110ae007807f005e128c25092631d4a3912099c0cf01450296724813302760292099c133014b02946b34327846e16f2181c44324b504ce01c804900ba00bc1818c7102663dc472283df247e393a181c73101f204c212ac30f015d04ce01e83d71ee1006e011801b02b20fc4040400f801e04146d480a5820e060c6ea400f80ba03e4011801b1ace003c72780a50266392c1f087af04aa) (ReplayFast.packedGroup 6 0xfc1254975a2363d22437c5fb06f23a7a007c6eb0362003c43789850dd60dbc3778a2d24464abc1048dd514361794695486f8362003c37589850dd61bb450f86eb0dde286c91182890dd621bc4a9926290df1bac6b48df90bb6280c20a8dd70dce2fdc37586c10a4e25d429b853f0a76376c6e18dd909b613740c78f4508d621ac4378dd30f460c5c384497593b211cc20289751c9537e622a851d1bb935a60b28a029a570bfc1c4818521161de220bc4170c11003e0d886eb0dda003c6b48a1e801f1bbc3758a2d06de26cc957800f1bf205ac049817f1a554abe1a7896a9ad31bac3778a1b03621bac4c286eb051235a49315275805600bc0b54d698d82485c2fc86e71fce2dc46b452638bca0a244e3912d1419488e37589b2872f0e5c93a521782de176c28a84091e9e39d408a821502d511f623e83aea3ef11cc89bc405087544b61d28d669df7174c77d511f9cd214fc700510186c23aea82ecb551df106c60d886ef0dea288a5b5cdc30306365a0d8c1b106ea2daa7f7cda1030e346a68acd15030e366a738cd750942129c7384b6b9fde2dac3758a1b051226125b5d2cd16d53fbe2fd8e9e9deb34740c38da29b330dfc689c17d02fe33e267bccf71a2535c66b8849f1ae5344e6cc81871a2533de0be817f19ed2dae1ba8b6a9c8f35240c38ce89c73084c1598361068d2dae5b58fd90dda1bac71c906123da3dd477a8e47209e39ba71cce3923ba3fbc8278e549c73391c71c504f9436287c80ac56b14293f661b090149edf178c7b74cf582fa05fc67a4f4582f205f417b8d8a9e1315ac3034b6b86ea2daa725c47308b937e66fc853f1c9a37e42a2927325ba392a5b5cb6b257d396e3e687dd068d391e4ce8315143d2dae3758e4716d64b345164e47a59a0a725b5cb6b066e35a496683370d0648c47f38b7182fe34b25b5c6eb06e20acc576c3750692293e2d88f5e8f770ddc82e43fd891a391a0d8c1b107fa288a36ad06125910ff61fe8a1c8cc73eac3cc8fd887fb04942ec83650de6198c334842924aa142428b8ebb07f912262e0911e87fb084c15983471c8a1b540d18163202a1b141958a4f21920b9c17c8ecd09c212240b6808d04a209fc1fe46d58caa197c5b843fd8f762dc45b58aed0b820e941fe86d48f772dbc3dd4e4787fa13da527c07520c24314128466386ca3aec10983650bb2198c28d8517149e38a67228e4703e238a23ddca0512e2272424685e50b8a0ff43dd86069c8f084c7228251218a01dc714d2770375293e10992788cc71bcc52790611eea0d9410985d90dbe18ec1a386330cc638a412980ed011a0a8c784830d021a04dc546d27b02d9198e1b282130bb21b7c31d8347141e170413f8663144215cc72281a30ab21e5c3f286070bbe17945464e45a42a02341294e2983e208f4151922301ea10fa6b3c5c10ae6359c7a447818a161e026b3c7c10c0d293e1958a4f051225c2527c3650426176436f863b068e283c128808d1e8a18e431981250de6293c6b38f810bfe4a526b3c2ed24ee05b40dd810d03e60c32527c0af24462d545278a51874a2722527d2d31c751b5627b91370ab506c60d88a228d7703b405941b1a5c206c475d829c872b0e541d8438d8bae449a0d8d2e10de61aec0b181b10a1214dc28d86d50a2e14fc29d8a4f143a0a3495791c724c6359c7258e491bf200e40a483dd0946037c7228a4d07620ecc8968e47071a4774727804d242e38dc0f39100949f29245278a51148e28fc3c0c65f0b8215cc24683a507fa1e042ab41b18d764b840d84a9196c2142c5704781a26e13da0d8c7810cd247dc92a8031005200b41d880b1224606c44b68a1d0de60a345078a21139215cc1d28e591cb633542c5841f07e6395a3c0d1c712da498c3c08ebb15211e060078e4d1ace129c2508e451c9615041f683b3075e175c04d929702d91aee97090f70de60cac3c0851b0a2e38a4159834703fa08644b68a0f143a28844e48a0512e2152c2e0857307fa1aec2f292aa9c5306f450e92db12da0a347148a0f034e267a3c0d2e1209e0acc3348781068d413e96d86f3209d4b8637983630696413e50e896d051a4b4c1c287791f56171c5078a21133e15cc82752df8bca181a6d9cd351c2605ec6d952dd8942359a75dc3731d753d1e0158f46a5b7267c1ac896ca4c70d644cf47c98b8e07fc3e4822b0382068c9314d699bf614fc9398d68a5b3018c3bf846aa5af01e496ac07d032135a67298d691bf612842a28e50a5a7267c18a8a20a5a328844fc92cf8ce6136434a4b6f8ae62dba02ec35900b907b60f681d0a59b17ec7af47bb8f7613da965c153026d4b260788190a58f19c450b4ee383f20a92548c96d051a0a045484e759dc613fa739c41d13912dbe2b58b6e8137026c046843a9aeb39d46ba84a31ce54b1624684f696bb03d4152451f96d62c5c28f8b5c900f1b141a4864d09c205a440352c384ee3df413e52c1857e49dc1a452bf9d8216c474f4ffd8ce2177c2b585611ffa1a4a95ec5c704594aee35d848d0fd94ae68a38690a56f01ec0f6812705d10b8632a82e0a56b1f343ee8348a5670ae482f848f02d2125440a81cf00654ac62e985f5080a3efc22b9235149a10e2957d27723ed4ab604680b0a5573d0c38187e0a4ab146c92a50518ae6194c2e0911522fe09fc40d9051049947de15991f7020e)))) (q (q (q (ReplayFast.packedGroup 6 0x45f2344c4150cb6170c36488110e02202c3d487a7101a1ed43a98a351496294c9518c71051215ec344860909520ea438787a108d6063c1c54a5394d63d7a525ca350d2615cc3ff8289146f0e2c0bf8262946b15ac33886928fff2adc5358a811e6218f482144f3801e1ffc279897510de292a4bac16314fd13ce27986c70a3a196c2e1850d0d9220143db880d0f6a12341fe84f70b320ffc3638a5310de28dc1b7829d06ba0a3472647ff94ca1ffc543865b0b861434364880d0f6a21bc4ba8a3512e12a1e0b18213057245323ffc1630cb6170c28686c9101a3eac3ff8e3914bb26842c1886f14b9299632d85c30a1a1b2440287b7101a1ed424683fd09ee0ffc341886f14ca0dd44d04a65a46229845328aba94ff0ae45764a658ad631c2529c3750d0648c451e8abb0ad63d0a525c65b0b861434364880d0f6a292c146835d10221c04528c1790711292e5128c710ad628ea524c35d2261291e1ba92be946b0c54935497594a631c42b58a968fff058c71c87fb8cb6170c28686c9101a1f3e3da92a318e215ac55b4779842649a233cc54d0cf10b4e15d92a0805f1034281400f801e00bc16986f314411d6610d821700651b662328e328da713840b545e98cce412a2cac2090665162e2f487bc805f003c01782d305b31bd450e42d3801e288a0d8c48f0c9900be343800f0c021be4712802f0362142428b86d90dba376c169899f062a0aa416c42d39bb609fc1468289133e1b4c4b6820f049a0b4c50241b19c4a06c4007802f133e0c541548ddb05b32dbc1c282d90eea16548d5450b8caa3af21b3d2b91e850b661c287790eea1ed43b491450c0d06c60178e250d0e003c30086f903620a341b38ddb0eb228d416c8369062a0aa4524858b0a151d6614486d30d7e19540929045133e0c543e7875914091f3e93d89db13f20b8450b475996de1d643fa92c70d251d661548759142d1d7e32a92ce8ebb122c81b47598caa37522c5c6550b160b3c25084a712ea1a5a2c5c6550eb90d9e146800f12da003c1b3858a8c17178c73842d383463ee4169875886cf083c343800f0c021be409285d91c4a1afc1b3860b0f9e27223aec75d0ebe3eac3ff8f49093e1a5a3e7ca0f1c96276a305c5fd081a16f22c5c6870c021be414486d28b070e947a4450b8d0e0d342c08e8a805f3894343800f0c021be43fd802e85a71edc76b8eac805f003c71282d3005e182c34386010df2175c3349255148e1af432a8b6f0a16080c2c587cf0b06171c5b7834b0562283c2a58a8703460ba40938027142e02b42ef92ab1ace0fe4892474f875e10fa305ce25001e0b4c017850b04061a1c30086f90bae1af45b785c70caa283c2a58a170bbe19c46b392ab093e0fe4305458b941e0c4c5328a168a17291c4b6402f801e38941698a470d0e180437c850b069619a4300868716de1d3c525896d141e1d3c5b782b10c0219543438a870b16068c2c182e9024e00bc1d8858114a23a5a525c31d0b02398c3e182a519c601e407a83b31d3a39cc74b474f96de25b45078655142e177c33891511ace1f9424f91568b17180434385730f9d142e15886690c021a1c53f82e503462dbc285896d14960d3c0f88e8b054a01e42c5450b8dbe16fc2d486550a160d3c101874f04562a443a58ed70666058c2814a878ae61d3a53fc6690c021a1c189831d16de160453f8e8b069e25b253fc6870c021604285834f1c9e0a9407a80ed1d0e337c20f8ae115d229968a891471fe1292e4b6834f1c99291e34386010df210a43fdc51b0a2e0d9e4e48a0f140a05943c042d98ad6292a169c28d001e25b4523828904fe0ac434386010df219a42ec842906ce146c28b853f14ca068c16982e702321604507857305b212261be83831c290b662e086550ae615647d587fb09123fc43148f4515d10b4e33482b104fe0a242ec83670852146c28b86bf14ca068c092865506260b64507848914fe19b47e482d294ff0c4c30086550d0e17042b985591f561fec34b858114fe35fc2518e8094ff0e044e483a51c41299612682eb041e04645328a8714fe12347a24a47851a1a1c30086f90a1210a44b64a41881210f421a80ef05fa254a285c5090caa495451f8a490a1615cc1d28e4b148e3d245208fab1d921fec5218ebd8ce63af23e7c5811cc51d3e2e385590f9e1e5c3a787e50456166c303422d8e9a08b2305c5730d221fec7d587b51e92182c1cf84630869337672686bb19b93d1632a83a51e923e1c2574e7188ca1812725c5e30ae617041d284651e921f063e086049c4b003c0d889b49bf315042a38e249bb70d344cf46798cf21fba6ecd17708b137562a686712575374e15a8dd2930b1364255400f8362003c37686eb143e1bbc3758dd5062a488c50d926d10de26126eac6eb133935d632a91428ea30fb41d643fd8a160ff2007c6ef001e1d44437829c8ea306c4007886f0ea135c67388d711ae91d4637686eb143e376437786eb2446286c34186eb1baa254c3a892311406149c4ec47518dd637544a986e704fe261450185270bca28344ec85c10ae634ac30380b50fc21d448464dd98dde1bac1588dd91baa286a6ecc68302de1b0493d8f4f242e0454373816b102a00a48c34dd5a4c6261268fcd1f030e36926e9c211252535a62d485bb04a534ae2028e4a801f21bc0074437887e0f8c21b4a2d8086) (ReplayFast.packedGroup 6 0xc2491881c11f7a275a080c6ed0a123ccc08089d7101a1a0c15c830901721d4c13241018dda196c365810106961672344c6ed06ea1a22345c86f13051a2650086832462149c4eb44f382c638e20d7c6ed0cb606bc34b8968847b196c8058968835f084c1ba928510de0d2c4b8865b0b861b2c40887010d1106262b38f128203196c3648511138902ee0bc83fc8137003c2e1865b0176026c1898315020206240d7880d245e402c1a589a9047a255a157c19b061908f67a7863f0c9618e42798b59131106be3ea87b5047a3d3c31c864b0c7e0abc43787b50faa196c34581af2016202c3d4879f14bd1a2e3da87530e9a31c42b5828914762a5c1ae87c8855f3d3c31f864b10de13cc18481c104c20abc52f44f392a61b043739216847b1ed44378a5b25462aca0c4c5c303122034346418986260c5408081890d8e08f493d8f4f0c72192c31f849720860dd495f830b06120dc409b90df00f60ba41ffc19b03a108f618a8189047909862ef856b0ce2158211ec7b507fe1d143da83ff25462d7a0c4c189101a1c720c4c5c30cb61f543da81890a2a16741a583610d96202c3d4868b132d06263da87d50311040608085c30cb608f44068260847b3eac3e78a5c8203170c11e8101101a1cd4279479f8bbe15ac338855f1e861a4428583b509ae10044378a288e6b1cd43da831306ea1a0c15c830b1ebe29fc2d787f51e3e48dc3cf47f58a6e1e7e12b828918e20a743478e508e6b1ed42e183ff0e6a1d164378a788e6b1ed414485e50c120dd456b84650d0648c458143ff8bbe15ac6388f4310de28aa11ec3150b86084c11e880d10161f543da87a907fe1a2c1ba8fd9132d1a2e32d85df0ad619c42af8c710d22142c1da84d706ea3f64200886f14a91006340916487ff170c109823d101a1ed43ea8315031306241ba8fd91549062610985c30bbe15ac338856118e2181c0e0827f031217ec1bb82768313295c1ba8fd8813702ec007865b07fe100404d868b24f6062432d900b12ad1a2e32d8a392016202c3d48a351569026e200865b135249ec04d818990161ea43af8a351561026e7a7849712a6145432d868b0136451c3af409b8b8648bc1a590db252e026c15781888d1749ec4d3409b8bb6177c2b58ffd0c0e18140e0827f08c628b404d88351312374c019440188021a2a346c631245d1a2e2e1865b0c621a2c36544018426176c2e186c10cb6100428a840924f6167473a834b0bf61b2c40588110f521c043af8a350d1229ca200c65b0e3a202c40887a90e021d7c51a84010d191c7610985c304791a5e8058f6514911a3653c81031681167610985db0d8210247a78e750c961b9c1a043ff801e16741ff886f12e10ffe1ff865b051217943468aad0ae6359c34b849f1e711a362f282890cb60ffc51a912d156d16762e1865b0b3a0404345c80b10221ea43808a3514922592318c34b148d040632d86c90a2204022cec5c3042608f44088701080213ce43784d28803084c344423d847a48ba1ffc5c30cb61fd437f82618d92082e28889a082071a048214101a016256207fc5a10416109c01b8eca8177003c2798415017603fc08087fb06320c5c32d850d091a170c364880b0f4e066440287b70f5220343da87d50e9a09840d783ff020613da1ffc28d06ba16842cc83ff257a36a47a180db0af64b620d7c86f1449040607f800f0cb6170c28686c910161ea451a8189001e196c2e1850d0d9206bc14488110e02040207fc4f3082a003c31880ff12ea196c2e1850d0d9220143db848d09ee166420083ff1496294a07fc65b0a1a12342e186c9082a20143db80ff12ea13da07fc5e5091a14342d0859d08020ffc07f4631801e196c2e1850d0d9220143db880b0f52123451a863112ea13dc1ff8a528c63003c4ba81af8bca196c2e1850d0d9220143db848d09ee16843a240bb89e606bc05d410382060622157d2a3156d0986437889a833300e401e84ae831321bc52f40bb801e196c2e1850d0d92202c3d4848d100a20343ea87b50176040c4d6410182f20e2a05dc4150cb6170c28686c9100a1edc40587a7101a1ed424684f70b420fe42cc840107fe292c45e8317063202ec345868d1e721814254829107ae11ac51b87a28177143424684150cb6170c36488050f6e13dc2d085990b3a10041ff80ff0632292c20183f90e6a202c3d4880d0f6a1adc31887ff0a163ce4302869105220e0c26d846b0f461e7c397871d01760624080813081ff0c5432d85c30d92202c3d3880d0f6a1d4c40286b7254631c4144857b0d1e1a2c30484a9095618c41d480ff0e1e1e1c15787a1033211ac06a8260917b196c20a8a4b0b861b2440587a90f4e20343da87450ffe3ce43028697051e0a4426d84dd08d61e8c51b84af007222f251bc03d117b22f438447ff8ae61ffa3a2c65b0b861b2414488110e0220343a98a36835f2a1c0d7468985120e1411ec34b24d1040e35b854d0bbe15ac3388561146a31c43188199062a0c5c08181c30e8a0aba0d7c4f30bb6088420a800f0cb6170c28686c9100a1edc40587a7101a1ed424684f70b420fe42cc840107fe1a2418a83171496294c9518c71051215ec34786090952118c1cf83a9086a10e43c4870f0a6e14fc39f87a1035e11ac06f8dff047a37d2525c5c30d92202c3d4880d0f6a1f542b586710abe3ce430286910522)) (q (ReplayFast.packedGroup 6 0x17d42e984571f7e29342548438890b0d6c4cf42658176001400786ef090a099471c874889ef149c4ed440388fe4ac2132c00f0cb6143436688050f6e202c3d4880d0faa0acc362848d000a174c23f86f70dde058c27b852707f2166420185f71d7608641b985bd06c24ac431e8b17162a2c4433882648807058c2018749800a11fc29386ef2562276a201c00f0a1a196c36688050f6e123427b84030a4e001423f86f70dde18041b0876f0e9228823b7c2130d8a42444ed47498442105463c8c730a6e14fc63a8c1309b63e5c0bf8b85174a12a605480ab01851216286865b069612a41318ebb0a4e276c2fa8a0f0b9240644068fab090a434c7df471d94b20c5454a40bb800a1bbc4e480050dde02ec502425f82a23dd205dc00f0cb60014377871d0b9e1b2412f86f70e9220143db88110e024b4c05d838684bf001437789c9000a1bbc50280050dde097c4da43fd811e02c212fc00f0cb60014377871d0e921b3440287b70b9e20347d5825f0cb61b3440287b707fa058c82f896d0cb61b3440287b712e202ec7b3425f8baa084c71c83611c8a058c0d183fd04bd1d2638e865b095228144e481630b9e3c8c1fe47458aca09fc30f471d8a22143456c447d887611f421e46798b661932299c3e10029126e1a8849a8137084c1b840058136001450e42b7856a0ada0c4c02b00621044400409b8a66003c2e1809b06a200140c486790e3a003c00286c70df2026c33f832b05620c843a2836f1fb617a486f8f0d06191d160078005013614cc1a8865b0b861b2c4028ed710221c0440687530ac206244c3832b1392145493d8735005e1b0c2fe92168e6b27e429689da8cf3196c365880b139249ec4fc8679142d1c76154899e83130d4432d85c303121b2a33cc65b0d6e122c33c462d8b3e18b419747118aca1b9a299c00f0136001432d85c306a21b2c402853314091bee37d87108e1f13a433e90aa8dcf19fc33383210d691a5e38787a0868b0d241a282b306e10ea62aa83a88d1b1434962459d8c72444a156d05f0bfd07362868a04813700144da82ad039a003c32d80050b3a1b1c37c867f13921a3428a809b12e11a3615c8373160e417c0b3887513924acc7a7459d800a073450244af8bfa1172156c00f000a170c32d82ad0d9206264068fab031112ae27d915c8313285c0c48a0e84bf41045b041cd800a26d412f800f0d8e001437c84ab05721b1c4c38ebb06e60dc488890d90cce0c8486f81cd039e06e417444ab84be0014255816320be261a255c005055a003c32d85c30d9220143db825f091a0ff427b852707f21b144b889c913b6417c75d83730bfa11cc22b904506c2293464291c70a6e0e2e5e48c8284c70d744b6425f801e196c15685c30d92202c3d388110e0220143db880d0f6a1d4c00282890bca31c4304826304be058c2548a5084c7196c2e186c910221c0440287b707fa058c25480bb0711097e1ef848d033213dc2d0826304be03540ed84af02fe0e2c0a58143095512be24684f70a4e168423582630f46011c38444a986b60d744cf896d1c7226d217fc63b0c821ad2156c00f0d8e001437c865b0a121444286867f013628144da887510f227244b8837320be3d3c0b392b28557118c6d4409b8d8e1be433f85c304ae0a242f28a05252e26d443a887910e621dc4e482b9081249ec7a789530c72125c0b4901f01361b2c40688110f6a1c046388609070a0e242b283df03ce037c18981470d6a1c2491b87a3061611ac19b8441254a366204dc34b06b60d744cf916112d90016007809b000a0aac3768a18855721bc4c0886f05560a7419586c706de0d4432d859d0d9a201476b859502c6259c7b3828105fd0aae32d859d06a21b3440587a70412201476b832f0c5e0ab4155859502c61f7c4068fab0d1627fc4a989c30cb6173c1108a091e260e942bc84a9095e156c26e90c10239167610483510a2204044e1895302c60ccc3b788110b391a2e1a8850d0cb6126e24d86cc800b003c04d80050dda196c1a885c30d96204438088051dae203434587530ac1126e2998804800b026c007865b06a2170c36588050a6620343a98ed710221c042b0886f093600144bf449b8cb60d442e186cb100a20343a98ed710221c042b0886f0f6a1f5440586b70a22126c4bf468982c6418a299ced70f6e0d442868eac862f16ec127400586a2196c2e186cb101a202c3d487b50faa177c2b58671146a157c79c86050a161a4418b83190522110c1e980050f7e14ca24dc7a90a9a177c2b58671146a09842af86070c0a1a4418b829109361fbc15581c30e921dfc9234561851217942ca908d02ee0e2211ec5df1e11026e376809b1432026c11e89ae84cb3fc42b4831324ce158211ec09b001e08f4437837504ca1a0c918880d0ea626044b389d50502415a200c28112cd099632d900b12cd08f604d800f06ea3f64132823d1fb241c42ce88110e02202c3d4880d0faa20143af8f5f0b5e17742fc85fb070a1adc0d789f313aa28444b885cf07f63c7c2a686710e0614dc12c84008b3b3f0450444018ac60ed42004265862a266211ec683246227fc29389d4835f270c93d89f2820314344ff409b801e026c37689b10dda06bc189868906ea040411e880d0ea61a2c14485e504c90406376868b0dda0c4c2e1865b0512179408086c9101a1d4c132c6830572) (ReplayFast.packedGroup 6 0xa1411685f705c6201476b880b0f52058c86a861f0aca142c131422d8cb625b4116898685c7196c805896c850b14542e9847f081210d4195842b050a17dc14a923f21d90a1623f85150ba6102421d8435073e49ec1a8865b050a202c40287a70f523b5c4c389f925a21d242ca848b09b20c4c1588163095a141408c863905ce090c174428586a23f045074189800a1bbc0c489c88457122c4c24189801e03fc00280bb0dde0d443df88051dae20343a6832b0dee1b1c2e7818906de0a1419983910a6e14fc29d822b06561b1c1b78351093a37943ed84d9148508ae189848f0a0e104c05886850996133c1c990df08960e0c4b6820304564b4c0d182e28897330c707841d1c190e46199828501fe0cac00786c703120dbc2e7800501761bbc1a887bf10161e9c40687c90d6e0e4426c8ea51d1215042a28e851c2610741c18cdc8667058c07f800f0312001437783510f7e201476b8332850b03fc195800f0d8e06241b785cf000a02ec37783510f7e0a144028ed710161ea440687c90dee196c35b875f08960e4429d92d1091e141c2d485f7100a3b5c3a2862b065e080c4b64391805e3c6463b83908897001400786ef02c60cce3ed896c8313003c07f800501761bbc1a887bf050a17dc40587a9101a3eac32d85d51ea6083c14a8fd70ae2062419985370a76187c2b2850b1e262d442478ec50d0a136a199c57106660a1400282950bee003c37780ff06a21efc40587a9101a3eac3e480bb0cb63c6422584848ae3058c00785cf01fe0d4432d9005001e196c00286ef0f9203fc1a887bf101a3eac40587a7066618bc2b8444b89b2142c2b290ed0a8237e41c18e6086670a1410780050bee0a547eb8f530baa003c2e780ff01761bbc1a887bf04ae202c3d487c90dee196c3af833302c6062422585370a76187c3a2866d0ce22d5c0b1848f1d8a136e30684ca8897058c2c543338baa08844088701100a3b5c40587a90f4e20343ce83510c02196c1c283870666401406e859b0b4218bc31581990d2a1a4c3a284db09ba0794231847905260134023844b11d50a1600286ef050a272224ec9f909b205e47084285850a003c00286ef01fe0d443df880b0f4e20347d587c90cb6127424585718ede283a24ec0050dde261c24e8285001e001437780ff06a21efc4028ed710161e9c4068fab0f9202ec32d8209065e18bc3b78b51100a3b5c1a882090c5a173c40686b7091e3b1428383f90f7a17c44ed449d801e001437780ff06a21efc4028ed702c61272142c00f000a1bbc07f83510f7e202c3d488110e02201476b80bb0dee15c4142848f093a058c2f585070a6e14ec2d4871c8ae3003c00286ef01fe0d443df880b0f5202ec37b865b0baa15c40b185eb0a6e14ec968871d82c6123c76285070b5e104434284cb10221c041a8838504fe187c306c3e9078d17ae32d858b9e324b422b8c00f000a1bbc07f83510f7e201476b849d8b2a261a1c8ca4316022d5c10183fb0b150a163af8a752056290a131c7db148503fe00286ef136a001407f85f701761b0c10c828504c611fc2e985150812290477d843b0aa23abc91f90d50c3d098e007865b000a1bbc14282630f3e20347d58390890b2d447f28b56872327245078fe5142d0a1e96181cf1e950a1600280bb01fe09de10c85f7052a3f5c7a986c306e6417c13b816902ce073c79f8f4b24fd09960cd824e81ff001437780ff1369081e204843a81ff02ec00286ef001e196c07f820708fe174c28a84090876027c1318971045a25b2103c00f0cb6001437780ff04c61e7c4068753017625c44b681ff050240d44ed84790bea132405a88130bd6285a07fc0bb01fe1024002847f0a2a175421d80a90156030c946927b0dde1cd207fc0050baa1bdc377800f0f6e4b4c132853b001e001437780bb0dee03fc2ea87b7090a1efc40587a90cb64b4424785070b5e4b1c3a240ff8176099427e800f0cb6001437785d50f6e12143df880b0eb61f2438e8337238e059c0b4853b0a6e2044380880d0f321adc43a887910ee27244cf89711e7e173c1c283871ec63c141438285031a3f9c4ed85dd0c1a0fec05c8a17174e34e46768d3d1a6e15c43de849d0946046c2218207072203fa38ec6f70dde4b4c2ea82131daa48540d192010dde1c741a382a70fba0b3445a471d9daa484c7b1853b0a6e084c2ea86f70c02471c7f384fd1e0a18343088251015e2d54735911f1cce39946988d6f1c6e07940238447007242b2132c0050dde1bdc05d800f0baa1edc24287bf10221c043e4826525a61f243db84850f7e2044380880b0f521d7c38e8f1913f11c76242865b066e4b4476483871fce05fc69d42658baa31e47b182650e3a0c5415c8a9b254a02e469a4265842639a45aa82b91ed202bc13283848f9314444e447bf9d6627223dbc2131c720d8472281a30cb6272450785110b9e40647d19040845b1744805828103fe08b4406479fa0163acc51f40bb800a1bbc05d8a048d171a4424f85568177003c34580ba8e931d244cf476f9e260e9489e47498fbe261a3a2c8110e02202c3d483850e8a1a4a05dc0050dde02ec502426584fe094205dc0050dde26d4293800501760994377840313b5099605d8265000a1bbc27b821305721b1423f86f70bea424431e84a906e6417c14a8f85012605b4876810d23a20c2a254c47f080a))) (q (q (ReplayFast.packedGroup 6 0x2b2c7c54431895217bc2f385dd0cce29c4298864f05c22d442e486370c6a273c53c8b63208a11e414a8ad7086243b41a58565090912a63338a710c9e0b842e4866f1e5a3ca440d8819102e0d2c1a88fab0f521bfc80c89a90d163aec2b484a914f110c6538852905c22b5c288843116c5165e26c8b568953172412b866f0a62168440d8819102e3eac3d486ff20321dac2cb868b0ad22c0c56b84a916c52d5e1d2876b101e3a9245ad08711692d465a0928f1f812d064028ea722fd160e2c18b3b9f461daa593c5731ce129c65388531139529c653886670cde0b8432786390c662ca45938b378ad22cbe83c8f55076a206426587a9200d2c9e2948b26965314a42978b1894e329c417085c90c9e18e4763850915e73d644f14a7194e2199c17086690c7218cc294852f0a622ca45918af31d8e10342fe8b370ad241e41da901094e3199c170866914e24a9c59d85290a622ca4579840d08f217d422b8b37076a15a483c44038c6e18d48228402962b1ed41be86068f8b1f143f64acb86320e1252cc6390c66132a3cdc40d14b110c61d285cb0baa18dc31a8475052a083c1fc843104a2068c04f879b14a92a0633489e894c719dc4fa47f781da4312333c6670a521fda333ca630cce2802531c7f71502298c33389e70a22298c17085c90cce193c555cf5914252a0633389c50c723d3a53bc50d0a1e2b2a254c4a90805298e3348667143d13ce2e08511074a13cc3b547f78cce164e00289e68b1f47b407a848689e73cec36c44858a22294c7d186d085c30b843338a0a85c30b844f0432d867e3dfc72281b31e950b861708b150c9e18e4002866f0bde168424288170dfe1dac50389630b1e27ec286832d0b2613cc4d54563809a012c2b1458f9e9e26fa196c6710b1e3d5419688168eef3fd43b542e1800a298c1708b150c720dcc4d58a071eaa205c3b486ff20aa1dac3fb89fb137e058c28a8ece85c3298c58a863b05c226ac7ec8fe906961ddc4028ea714ed1dde555896285c32c542948a77102e1bfc3bb876b0c6e18d450389bf13f6258c93d858b208a27bc50482e113a129de7aa8a06865b14341964a639502298c2948a7694c718e458a864f1e9e298c2e785111eb12c5e33885c30ad645623d2c5c304c21e9436445958b423afc2ca4b158cd228322cbc81b10323eac3d4859696232ccc5974b01901a1ed46384aed8c6648c433389e513ce27844e585e30ae6170c327863b0c661ba44f185fb0ce225dc95182890fca45243e9831324ce0982574c6390c6613fc2d786e895c31b8400245978cde165a55bc5f908ad2ad622b8ab387ce0f22558c09302d52ab633e86b4954b0c5432b8692953717141164a978cfe1ad254ac48f1f0107560ea8f90952308fc86a4a8787da011402780e702e121de0a280fd10ed29d607682a4843f02c4956821f068d29ce1e9917894d74a747d1901894cb3e6c8ff448b8d8a122a1d4c3db0751297e3618efc94bb08749604a5b86a24aba52cc4792519295e06a910e94ab197c83245638cea158a3b5c65b0ed50a162e9828494a7197c789419d833a490a528c04b21f9292e32c916c9493194c7fc473183b61cc2521c03b24492906231843a947f27dc28889ba947701f403a8486947308241974a378b8a3dba515c35120061b32512c3511445261614a90ec93070d344c742cd869a0b324bac34d133923ae2fa903c917b103428348b58ca6456a44dc7a909b521de81181208fd715ac3f54813841e09e2401d275078d1ffe28889c28f73437c267432d8dfe164c19686cc8b371634794458f891a163a2cbc6550b35163e28687b90b1e165c88c422b8caa08aa3fdc5c30d9117ae0fb8f0e87870acc175810722450e761e1839c8a33102428c85eb0c7213fa3f7c02d02d51fb632a8fe48f731adc3f687ef102e202c3dc455f8ad6157a3e5c08d24e10b463e582d08bd7175c2f547f58bde082485b47f1891e41da340c6810b5e3c7a3edc63306191c0e2f883fb0e051d161ab87451fb91f3e2d882508f7f192c3af84110a0d1ee685386c88f6f4a5c94c84fe8f3f3a9c76b914a8f3b175412845638bce158a346c357040617447e145938f721bfc2c9868c8eef0d5c555476f81ca03123b5c5111f051d7e15d90bc8eb30e547e485068e9703a47fb409181624ab404885048e9348b43a547459dc21f6a2b8c3150cde15c239ac7a710163e0a38ec66f0b411a46021804105d51a0634086e88c5b37ec6d5817b1a59189e8bf87c50b0517ae28c86de8b4317bc796459f8bc2170c794459b8ae63d2424f86908b171b0c2fb8efc8ae30d643f8449d8cde1ae424e44db8ed620648a5449d862a0aa41a6849d1aea12b62cf8626893b0d3418a876b0eee418c0bc8386891717dc7b644858ba20d7479444758bee49fa225c1eb05350cce26784cd0c8a191c249849100aa0cca1c8c16902ce3cfa1b3c2891e71026e04d834886671d642de42e39a7636ec0bd8e1a850b11d4202843884c70d94942422d85124b7a10bc3ed076506262ef856b0ce20d9a05dc289017503fe18a926c81771794304400f81ca025a002c00f000a1bdc3778a20801f02ec36180050dee1bbc00780ff06560d440c4847f0ba614542048fb70876027c142842b045a17dc1318eaf0a0a023c77d8803092e085c032803284c70d4493d85150ba611fc204843b013e) (ReplayFast.packedGroup 6 0x2ce45e54a7d83b2012c31e86490c8618dc03e813902ba05540a78c8d1796463c5f283dd01f63f3c25984b91da103c60788a770252000c0a5828a94ef07c4648868f0517151464641f18d0e47ea001cc8b03b2012c18d87610ec61c340e1800303263dc461691d707a2010c0f88ef7191104a60ec8f41185a064c1458c5521c204a2145c0dd01c23cea094c73705161d847a08c2d00ae07647898c1714ee2eac0678b8914fa45bc013831b05860b240948bca94fb088411f9085058a31ba53bcf13182e1cdc7a08c2d0326033453b8221220e31445e54a779e26305c39b828b019a31f4323826d1dde3fdc14e88bd1e4614fc37b82850dea29f46478a7715250a2e7a08c2d019a0c548428221051631547998c1701a2035c63e8bab212a2e22799c6871e662eac06a8c8b24c23244347854319193cce7918b8901b63cca7a0cf4118aa034c06c837d17562e24637824324693d062a9823b210631bc5c4837f01b63cee60b8f338a8e322a791c08b22dd3c4e1bf80d101ae31bc5d58b891e13022c0564efd83f218642c24efba3c2462c5e582c31dc7050408e4ee199c608840504ed19fc632223bdc77b1ea9330e2d685b5198635ea767c5690ace2862752cea502ea05dc5cb4ecb8c0e3cdc3174e978c323a5a75ec07b03213ab60728c509d4b2f6c0c08b9a9d3b01042a985510126041c0194e979ade3b8a743ce8718313a2e74583e107be326a745d09f19453a262a891a89d0f30342ae8c208d57172432c86ab20313a161ed83e119191e46616879118813a066448555185d39fe5c48b8f09462dd273ec6dd06e139ce60491df17ad2d760fb8b5c9ce346c45de42d785ae468a6edcddb1841121632f84849cd30fcc7f94e6387ea398a733d0df1bc9398e0fc858699c7154c6714e619712107c6454e51970a31bc20e8c72890b17242424e4d96f6303c1128c0a9c6f06e416a82509c67056c9644e2584ba30325eccbd9173205ec5f84e219842386e5f781751811385603c8e1380ee161a708c1df03c63092706c63d0c6e185c35a4dff849e0dba216c42d0759005e2a880169bf3308c2aa8c409beb3eec7e04de58c7a19242a9830b04d242e26edd1c91815375633c851c9ba72f548d08c6a9b330b2461a4d7f8d5e16026becc93191210745c54d7b83de2a3a6b7c07900ee16126b3c5df225134f62a8923e8c1b15443064d398bbe196479c4d378c7a1924136826b061134d68fc91d499db18f43238545099508ee2a9823b19c707c40dc4cdfa3b2329266ecc212412303a661c30104f5320e61b8555191d31de21d83b094cb305c5c48bff01ae05045324c71821a482a5e4ca21141e15a450b4ba7942e28842b58a1c96df42a44054b678ba248ba5b0c56720f1026e04d834296bf16948b84b5986e23aea5abc35f10592d1e140828d114d2d063af8ed0967f11cc22c4b178ca22c5a150c48f05412cde033806b09e12c5657886510b861784337917f22422c5440d4af18b862d0491746678512199c05d4ad38086493a0d7cad3035e2cdc5788a1c967719948ae4af18a62286c2478f8113a906be4d78ad3143a2cec24786850ffe0ae40d782e11f3a19e42a8855302ce05a443080328fff014402a84d4835f49ec29881af0a121ffc7648af0835f12cc0d790390b9e3d645084b3b95a62cde50e8b2f8a5e27ca593c52f0a622bea581c51508e610fa576c48f0cfa19e2573c5db224d2b5e79f86c305c2193424a916100652b4e57089e49597176436f4a8182a2416253cce7f1afa128c74447678bde1d9a538c4770a9129562ec8365042641cc36f47e79eaa3d043f34a458c423cb226dc75b09b5289631286ca8cf31b0c33c85069243152c2e48f511f8124763b58fa314a922d610183570ecf1d9c45a8625216922d679686210ecd18be2e186ca8c5307d40dc42c18256471c1604623811a00ca196c361065906c636181b08b3718bc314862306a216362c6859b24ca1b2a3f6ca2513691f36170804300820ba2196c2e105661a44196466983d24ada333d0d70711108e6bd84a71cf9075602581d485c3108c17044038f6a4a8a170c4030fda199c1708a810b9219a41a8922f101a1ed4951897710de100a334c66913490cfe19f87cc8fdb1bbc4f2432d865a38e2334c66913ca1bbc20146698cd227a4300840306ea2bb2201c423080627aa345c3131fe116662f18b268b07175482445798b4a115a26ec4090a2a10d2258cb3b14a50cb61968fd8889700144f54431800a2cfa213c0e704d6112a211c0050807108c34582e10b92100c31c8f4f0c9e109c76385091eb22702213c423080618e47a785310a5e2ae42188aba8847199c34582e10b9229c4298866f0c9e0e94288876b0b06203440588051f561e643d387a91d4e294c52a87ed0aee15e401d84b11e5a1664213842301b6216c7c544b189ba1a540a184b08f8b14c44db468b8cd20b843338a710d1612a450a468b880618e47a7852f0cd22b4c2188ae68c6b19bc45a44a98f8a3d52218c66705c215a421844038a52100a218c66f0c9e18e43198b2e8807199c33782e10cd2193c31c8633080614bc5a38b3716cd100e29884a90bce2c0c21884a90bde179c2cc866714e214c432782e116a2172453c891d124229145b1835d2016100c94d880d15ae3eac3cc83a50a22121452a8427084615dc2bc80db044a)) (q (ReplayFast.packedGroup 6 0x3dc41e683d1243e3222003c003191602146308143023200e4324863700a2009400387630e4a04a40048bab008e1c1439c80f1185a0ba41649229023a2ffc07c8011035206b41358b89044a31544cb831b03e21d82135c5530aa200fc31140f18006322c0948039004a0214630814300122eac02387050e26001c3928051023216b42da85a70aa6154402186fd18aa03c4161811d01f2003407e803317fe02345c480a1044218a47868c910c3e310413c860304ba2602078c08502321bf462a804718c2050c01c855305da46cc0de8c41192208848d640098006322c09480070e4a0094028808518c2050c01c855304d631540048c2d008631c45ff80fd023a0b0c16382ed236606f46378c4119220884121879117121c4c0784009800e1c941358c550006322c094802500a20214630814300720b24914811d17fe00240088c710e0a00fc39c8b89044a06a2135c08518c2046437e8c2d24522ffc69b90d28253021463080cd01c2035406d80df18aa2eac5c48c170252022c620826b0185001e0018c8b0e7a001c07080d51afe31545d58c41051707ac07ac26b151d001e0018c8b004a02146308143007218f42d685a70c6e3dc4026804b008e32246208bab000e01fc1f383e9151e323464886b504d61a3c62a861f0c062862003c0390006322c012808518c2050c7b880471756013464480070e2e1e4c2a883c7088211bc235841501ea02849288b8881eb011c5d5804b18820884146842718a900961e683dd07a21d0c6464003810a0464324863700060ba437e8c5518c20e0c07a4003810a31842a38c172382000c5ff80fd010a31840a18025023a1c9439e81190dfa30b41b4828b17550da62a98c7d0c3a09a4136829d18820884842428b8a8e305c001817717fd03c604380d9014100960018bff010a31840788143023200e431e86470c92190c2a985510c6e0b241638c2d18de010c37e81bb236600940de82ed0486315403f8c91044231045c480d9009647f438a870921ba0f5464491cb1fbd000e00180f58a8e305a001c00301ae03445c48bab007e013c638817d17c9000e0428c61028600e42a9837f070631bc63e8c550c3a08ec5488269185a2e2462082c90326000c12b829d04421c640ea40f183a6079c0f18c9118aa186c90c40858e5a1c4c35980f118aa03d460b80dd010a050453287390e420e0463e8c6f066e0a2c17e8ef104420494616836d05861f64008811c851729940788c5501ea305c1c08c6f18fa0cdc06e81410e5a1c8438985b50b4e2e2477180a1182a00341618efb049e0da2042c0ef01d22e245d58ee3010a028207ac5470d6503c63598e691922299408c86490aa618dc0788b8921062a446168c6f05d60b2c30e919c81e31acc396871301ea03c45d5808514ee0282078c0f505161acc7348c9114ca1cb4390804f1da2024c61681e11c66305c0a08c15023a088407c80fb1e7e2f947d883d5084e095c0788c4081eb0a2c35980f514ca1cb4390863d0c8e015c06b80cf023a305c5d580f901f6056c0498be5018a04dc2a1844f09950a2e35980f50516035c53e428b85861cb43898a93014200347758f750d620a2a742c26d1fed0a2e161918b185a1acc7348c9103c20a2c6468e85028a3e4c250853b191d3bae0a8815b17ca31460be8c1695271acc53bc22103ee03d430e82a494cb2ffc53286b30e5a1c842a1853d191a42646474a65982e05e45ff46b38e5a1ce401c8a771882012c6bf8a9318aa075c7758c17028231f4789825704ba2eac5778c511dd629dc6208a9318aa075c02586b300722e247718a6498a32a4c62a8a77188200e4025872d0e7235fc0eb8eeb182e050464586b318fa3c4c12e8bab04ae314438487a31fce11042374f139916314435985b30b4e0a4c1c082211dc631bc5c49235175605dc5ff92ad066e10d436e836e9dd7056c5498c550e5a1ce453b8c411afe1c4c7898eeb17113c8e0758ef89e273b8c050808517563bde0728ef89dc7154c1108225216230b2549cc7d15260bdc5f24ee181fa3b8a768c04f03ee1cb438985530086462c0dc9083058608845c48c1523fa04ec5ff8c7117c935fe645855301c2035406d8c5517562e2478490831e4631bc616822124051ace1e68c8b07ba475c64686b31545314630086031afe3242396c72d05ee31f2396c72d17ca04ec07d81310966154425b84bb191a2acc6444a93830e2eac073826d1fee2ffc0ba8a7d9df2305a53bc2f518f91e4602581db0e090a2e025804918820bec5f2412983824b2418991f48007000c0a3814b0516305a001c3130382000c85c40f180961e42001ca7d025201040ec804b00a2041479f8083000603c43c8cc2d23c6064c7f640f18aa6420c5c480371f363b82001c1c10c9218f41898309025205340668791182e29dc2a38c8b062619242a9863701e20b0c00180db01aa2e245d590831e120b9253ec3cd1dfa32448eb85411d0904a618986fd02511e4606880d717562e24136808b019a030a3b0c56919210f561e68e8507aa1d0e00b8c888dfb192431b823b05ce42ca094cbcb0286463c0ec81c1009630b40c982c903861d0c38687390ec21e4418d812903e21bf42bb8c9081e342cc53e80f1182d29f664580df028e30b40c991e303b2012c0e1870d0dfa0f3477e91d681e304a46458a7d01e20b0c8598c2d0592) (ReplayFast.packedGroup 6 0x1f6664a81e7016a035c01b8003009a437438a80370e0a1c842a98551235e0ec403f841501463adc0068221023a06e46cc47b3949a000a216c00323a610b23c9c5871c1a16123c8c0a30266021c5d9808518091d8e5be91e1170510b600185510b4e10b42d98c76885b000c05a842d031615223a1c9e11f1e28321dbc9dd13c60edc4e5474182ea2fb239ecb1d163646f459085670dee2c7a39dc5730ad624c2398c0dd01ae2e02396c149027a2faa359c4b90e15188e026804b188513963118c9687c705240a38c6886d7037c90641c58c7a19242a981d104e20c2a07acca32422326205ac00301ea1acc05a4129980a30243478bf881e72d3c5a9856b0ad22d3205ac003016a03d429f80f3176a42045ca85ad0a8e15145d88bb31a5612845268bad19da2b1a082c9f70a1a27b2079c53f02aa06442a8807901e503d605a80030aa22e6c91f91d3184203d460581e10076013c0228c1b07be07148ca8c1d06d6303c66e873d01c20f8c39d917b17b6041479f808b1c9a0bec606812921090f8e070808517e21c543d184e507c6307a272c5511ac60ec45bd8415010e489a1f1c471082a107c9288b7a86d7071460d804f008a154c2a8836b01b62dec0458033020a37940e2804f0aa2154c0228c1b06d6036c5bd808b006604145ed9195183a03d4605828b181a064c0738c2107be07dc78783e3183212e4398436b81ea0a2c0e28c0d0096308460d83df1816078401d836b0e0e1d046068c2103c22934743909c86d7465460e813f23c907166108c1b07be2ef40e28b7b01b60dac2728143028a30445438c1c89cb03d4605828b181a064c0258c2103c200ec2a887050e2613945f8826724b913961458c0d01ce024c528436b838a03d42d685b50b4e337430f8e4d049e259a133c415076107165de81c5028a1d0a0e2c04f0aa2154c022808b006603e45de8c1b184203d4605864909ca0384607828b181a064c577825704da1d84638826706d6047438f870d038a1cb21b5cbbd18160b0c1659189182607dc3e18151047e0ca4378836a8ec30a2c31e8649062113969288c2101ea302c0f0803b18360f7c3b08f710f661c243d184150866465460f8bbd07be30742508471166613923b0c04d0e591d0e8ca8c1c8e7b3044610863d0c6e135c34786b50e7903d661080f51822079c8e98c1b07be18f42a985510c6e465460e86b502961a3c39e908319c62dec11083b1149a036c20a8c19009a3ada39ec5ad0b4e337430f8a1881eb30848e98c1b0aa607cc8c591e103720b0c16a8bbd232a30740a2873d01ea10cc92840f5807208841ef85b50b4e2dec12880db182a1e4407a8c0c8e7b30745de8c210b5a16cc2d38553183e4204250843b233e420c87640f381e60eb2359c6b321fd03ce2d985a701e625e205ac003016a110478d91af07d6001a1f7cc9f088a326205ac3ef01691cb65268c18816b000c8e98551000648fc05a85ad0b66293422d872d19310fbe05a80030b5a16cc1da83ef1a7a474c22d8c9f0e5b274c39689d08e3303cc0c8461b87a643c2268c61b1e4d0fbe1da80b50b5a16cc231845b07de000c8ca83b50aa2134491f871889a330741da863d0c8e2f6c26884b913991c664e989d10c7a18dc6108e870ad2275c17d86b487df0fbc2d983b50b5a02d4231845b000614fc8ca83b50c7a191c65084cb096a2732311cca109722fb21f7c0030c4614242d983b50b5a02d4231845b0006169c2a889d113a61c6421d83ad136e0fbc20f8b930e5b159c2b489d50dee275a38cc0030b660ed42d680b508c6116c38c85090c8e16cc28289cf13a627442a8923f13963024286856913b21cae37989d68e3316cc1da85ad016a116c31e8647004a1c6426883d513991c668ca80028c4716cc1da85ad016a118c22d8623083e142432384150b66058c28287190aa20eb403e807913b20494059819116f51c6628789ce8c470ed41e880d508d61e8c39185b30b5a02d4231845b232a14242d985a70c4610ec4db46238c4602d47528c1d2132437c5de47178b9219647ab46b380fa46ba311c0eb25aa46ba216c55107d610b2213cc9709762fb21eac3d5096a12dc5f343d5992a12ec5f54369829e4162012c051021a09aa004c6ad0b01001e22384491925000e004800717fe000c90e8bca800f00242a08007191e00945d584f50c8e16cc0b185050b5a322c22e8447139d00960038c8f009e000c5e58e9d17fe13d42d385b3004a10d4323850524a239844de410b87ce005a012c54100133234003864700062f2c86f8be5001200942d9810b020e14145ff8c8f0c7a133c0444025896612e4012410b80062f2c86f8be521e63142004c0031796437c5f28c51000e169c2d98435191e000c5e5810b24e643cc22a8bff004e04940588e6109ea26f2003c00702f200245ff41f18c7a191c028805509a106b6027903a82530b0c76d40f180f64322042c04f1d39009664480118aa24a0a004c003179601040be817f17ca2eac0288c70800f14fc60b400380060214630811903c6077c62a86fd1859000e0018c8b010a31840a1800717ca03ec0088b89004a047400480e11bca3152012c08518c2154c16182c9058e30b46378243037900460038be501f6000c645808518c2050c06d8009023a0b0c16491c51859002607d80491916021463081430072154438f87250e56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c0ef84d481f7151460d405b8c7a191c26780a301b2033c00b800301f605c40e3826700b62f6c29e83d503562fb2133c003183a2ecc62c853d023a0a2c1ea8ca11892108456841c780060e7c2d985a70a7610f202dc0d9019e005c02b805b0006151c5cd8c0f18320474145838f09723a1c1de8ad116961e341d287ad09bd05c607d80a3019e036c2d685b317d22ec422b81708357108424f8ac082e303340c18fa7180503ee05180cf01b6000c2a8801125022fa45d88c9b193e12dc0c18c03010a2f44251873c8147005c5bd80a3171603ec5c680d502e22dca07dc54301f505c60518b8b002e2dec2a28003073e2ddc31e86470aa22e3c26784b725022e4c0c18b79010a39fc39e40fba3760042051cb7702e22dd407d80a30356061c5b941ab8976000c1c7805700b603347d3844107721d5c399813082e32ddc25d8b7703562e3406a817116e506ae0d58b7301a62e0408e8b9316e60ed431e85ad0b66191c22484d508c22bdc57c85670c3a2bea0d5cb7702e30214051c18316f1005e06b8017014605f45bb40a381ae005c0519047023a2e4c0688b7305162dfc0ef8b8b0aba06ac0278c7102e106ae0018043125e15545be417181ae005c0bc8b78802f028c06f80cd002e0dac0458b3d1901047e8778736802f154c05180d1023e005c1348ba8802f034408f8171002e2eb400180a3023a2edc2a99083173a155402d8059019a2e7c2ae81c704ce15fc3eb861d0e722d7411081aa84cf07dc2d685b50d0e18745ae82a3024a09f41bc86f8838f2ecc5db863d0c6e1ad45d1868f16d905c6068811f002e2eb400180a3023a2edc2a99083173a155401f80cd07e2071c1338b9f0aba24c40b841c787e20f8c00180d1023e005c5d6838f014604745db855321062e742aa803f00b603340288153010207ac5cf855d1616071c3c483a9082a121c3778795089614ac1de41c7832601640e343e3823e005c2d685b308c1099e0298170802f033406880a3023e000c08e8bb70aa6420c5ce855500220f940f0853b00aa000c5da8ec904ce009400b8b99176613d424f8b2484cf00fc31e8647099e05c60b88de4823f047c0efc44f03c1047e2d380a303be2a4431b842f0dbe000c02791850c8e16cc27f8025007e022c79f80f9051604742a990830c7a1354133844107620eac08f8bb9177e2f045e685550aba12ec5a543ab82fa2fb208fc05700b6000c253811f0e3e1c943c6878707c62c94598850f07550f8e001839f1d0248e46fc43b182fa2fba133c0a301163df20f0c5511691077e051808b019a05e459e8bfc823b0fcc26840a381ba1cc40be8bdf004a05e45fb40098c2e0022001c003232a000c2a8923f000610b42a88d63014502d62a98c3b21063ed2051c0a3023a076c0ef80b504ce028c08e81e103be074c0f283b10b6a169c2a98c251c6e462a1d8c55303a20bd46158553037208ec9038583236d099e1338c3b17ba05d45fa817b173e04cc61f426785f60bdc61f411d8146074c0ef80b50b6a169c2a9811d231606e416a83e304a2321c17b8bef1c3605ec5db813381ce3a1208ecfb505ea321a053cca303c230d2051c1df016a029c0518157219230140ba90df17d5028e05387b3192a077c31180b5000610b47448c9b01be328c745855123b62f4c01c90dd0e0a1c543d1872107621054219846b171e110405140a7800615441338003085a3a2405a86fd085a000c7448e8b03be186c3d987910c4602d40a48313023a04cc3b180a70e0a018c389877f24ba11145e690cb1801111674487d923c2055c8d78981219201e403f8471088a2fcc5cc86010c062fdc152828b054608845fa82570ae91f662208bd1177611c42228603172a3ecc5e140a78c4602d40a483130ec6018c3bf80a6826747a4001411d885a000c7448e8b03be1ecc3c884410c4602d40a4855100721c1403187130e421dfc0518d63014f000c7448b8d248e2e2a051c42d016a000c05380a302660884041800d023a0b0c1ac91af00f2031473e8ba48f23188c05a81490626000c74480450aa246bc1d8806b0866411c3b1870500c61c4c3bf846b19262e3492e8c03014604cc7728bb1097231c45f44763807200ec01b876316e9188e31182fb23851bf6066836b208e022c93e461b8006293405a8003085a3a2464f80df02923a2c2a88c99009a0f8c5c980370e0a018c389877f235e0ec403c8415014604cc23580831c862eda1f1c00323d210b20efc003085a15440ef83e30c36358c5c940fd81fa3e4a30dc003085a077c1f1863d0c6e1ad42a883b108662e3c4bc8b8283bf18f42da86490b4e154c0e981df03ca079c0f081db189e309c61e81b904761bf486f920e83bf31b40f181df18ba30e473386fc87c702d41f18003085a3a2474587911946327c63680b501ae00dc0018551235e0ec4526807900fe105464c804d0c363adc3d19197044211c430082a48f23000c2168e890f22319c05a80d7006e0f8c7458a4d18c6013486e87a30aa246bc1d8807900fe105475b847104420a3430082a5189d1e4605a80d7006e18f431b86b507c6000c21685510fb225e45e983b1149a105464a90dd0e2a1e424c0cbd12192300a4bcc68f000602d42a889788fb302d431e86370d6a0f8c001842d1d123a2c2a88a4d0fb21a3c4bcc3b10a3646dc5098a0b143e1bbc225837f0e2d) (ReplayFast.packedGroup 6 0x6b22bac49b02e2228442b82b30f9a0c4c170804100863b4c1a5849b1bea0a0444344b98082010c25c82e10aea0d84769457589720a142e781710aea15fc44c88bb0bde1964794866f1cda23022bfc2850b9e126c0b88505114115d61a5826689730a142e7849b097215d42bf83511f8915fe2ea857f06964804109835b115915fe24d8575097217bc14285cf1e5219bc37b88668aeb197445844b9893605c44504285893612e426888c90afe22c432e8575050a205c37f86c90a123eda2bac66f0dee240a25cc4b90936221c133834b06c215d42bfc5c911e915d60b888a111ea3f1c45b450584121d9a25cc49b097223d432c817111420d74140868d1bea22dc18982b30f9912e624d84d10dee12e2268c49b11fd12e60b888b11d86201475389030e3a2282142c171007e01142d08f2d113a17b4142889e8937218424d86f710ce12e426882668973141425c835b06a222b2282c1711132127444b44d182e20d2c41384b98cde196c2f785a11e52205c2e485cf0dfe41342848fb71199126e37b82b902e212e413387cd06c20d2c18984d1100a20447538701093622a48158892893719bc0b885a1093512e625c8505100a3a9c2d08f550cde250a282c65b007e010c3b5900b09a20d2c1ad88af10fe084c88e44d18ed641342848fb7107112e60b8889706b6126e24d8531113d126e32d8171007e0114142889d0b9e3d5c45244458bc2181a219c5e11e8510be037806d00e201cc416442d84ce22ba0b8c07100de01b4039817087e301247e743e58b92170c49943e38b861b3a1dec18319e50ee66f782cb1c010ea61a8897486d7371c8358d9c8543051c6b941ad86de099a0b9c7770a1505c60b8808102e606b4298883e85171a1417082b1036105ce0b8808110de0a2c0b98874851705c4040828b05420012199c03f008a2c0a150c52f109105ce0b981710102123c7c0886d02e202040b9828b2496492493d8ec502d620e475d834b0cb6173c7ab8858851705c4040886f0516242429888de851721bc0b8808102e60a2c924924b121214bc477927b091e23247c088f902d6241c75d85cf06960a8448186511ead0a8693d88c90b9e39b4458865d1ead0a2e484852f0a6223bc76288de82e705c4040886f2492492c42881730a522424294886f12a2196c286816d20be126c46141c78b863d620b9c1710102492c924828b02e6071c4288041008a21bc29488c3121224f40b28de71aa6129c1d28ded0a36236a145c16d20bd071e0b8808110de0dcc0e388b91256247c145892906a21c5c48c428b91e61bcc492849d1eaa22cc40c82b10f9a1ea4345891884cf0b841588690838f05c40408529035b21bc0c9c005121105c64378051009e01540c9817111da116476c840d080a06ac49688dd06e623142918165122e11e488b894b129e242c3c0893e82e321bc0c981708357014c02785bb0b5e09f20c9c193035614bc29888e083570154028868509aa123c294853111c9064e02a804f0bfa3b6420690d11fae09fc0c98055009e1164028852908f2445c4918927222a246a0c9c52f0a5224320b8c05500a2149c296892d0542245a08fc1ef07d2161207dd07505c20b6a066c6f5135d022e04589b1011203ec4d980cd135503ee04486390a5226a47c080d98a62268a066c2e1131219bc78589ac8117269400282e1131219944d9835b135617243278f571359022600289a480b7172c2f940598892111c747401b89fe1152004c01700122f6c02d8003073e16cc2d3854717d203545cb92510a7e10d2004c0090a8e006a02bcc5b01a62ed200dc00900b6015c00d80cd1df1015e0668003073e16cc32385a7086a41bc92890c5024a141422a8c9d01aa2ed200dcde50012016c01f80cd0036022c85d80c30c7a16b42d985a70aa214e4199845725aa0f2200dd0e51742035462b400980b6005c32386490aa6015c02c801700b6002402b8bf10036191c01385b30d42141436380d9181e034c5cd81df004e1a8460f8c190c7a191c26a84bb0111036632385b3004e1a842828c1f00060e7c2a99083023a376c3a1401b802e016c00d8bf080af016c00b8003073e154c06c8c1b00ae09ac051805300aa2e6c0698c0f210604746ed8e871261015e00b80d91836016c2a9810700ae2e6c0698c0f210603ea02bc003002e016c06c8c1b085e307c0838bbd094e03e406690c5082a015c0ef90f5183103ee001842f183e2ef4253839f023a376c4f040d9802e033407d4009802e033400480d9183603ee06a80e11736303c742876081b3016c066800905fa049400b8003085e307c06c8107177a129c4f440d9802e09ac051806b00a601544a38b9b1d0e034c2688c0e8013016c00b8bf10012006e0518ea48013036400b805b019a000c1cf86470c92009c08b8ee70d42049460f801b01f628340048dda81f7000c60e91bb093e004459184b91831006e00b80270d42307c0668ee7024a000c8f8801b183a127c4f440d9802e016c32386490aa6016660d80d501c22e6c607808b014648d484181170442036400b8c0b051630340c98059019a0b0c08f908481b3468c6f240a3807e154c2a881ac80b7028c06c80cf01b6005c001839f0b66169c02d817101f6150c008853517b62e6c6078c19183e047414584bb08423a1c21e8ad081f7036c00b80fa82e303ec31e86470a86)) (q (ReplayFast.packedGroup 6 0xa1e1b18eba850b00640b485af081a0a1a141c01907223aba134c6650dbd099e0bb8d0084b7332c711841d1c3d09160a481470d29086e2398f9908b2494c87442018032087480d41ff852a48d20c9c245046a114a0b8c36f06e20ce407dc2e105d1031e0018b87083a3202060c4f5083e26f205cca1f138a143c500409d86b60d744aa40738cde19d45b240718ca21974550406f8d3a1a9c270406d82b203ea02ec0931d55016612e8e34808b0064320864b0ffe0e740194043811a2a3486240418436030404e4035861609a4186401f803201447d0401d8b4a16c4129401982e2209c1af8861006a0074133834b1cda007c1f28019117e230491788bb0806203201ac289003e0d4410483e5006a3f04365865b11e900d600e880510223b5c380832f070a0a9c18987cc803300d443a868306ea48c400c817100da030c022801d05c201040218ed306c23ec4037807100e620a43b2883e808b0074170804100863b4c1b086ef02e22d1c1558890803f064c436401d832605c40368019008601c41af842f0402031c00e82a3003e22ac4a488e911b201141448939112a069c05c8d20803f007401a801f000a232200fc01f06be0a1402280591122223c2b986ed1125016600f817106be0a1402c88a7114615cc37688a880b310bc02c828303fe080486d880d225e1d4c81a88e680b301140b8806d00e20d7c151842f0326010c4998b4706e2017200fc35f006a007c00288fe803f007c2178193006a00fc0028906808b05c4036807106be0a8c0c984b9074500fe58090da803f05c41af801d040210bc0c988ab114e227c44e865d0bc644a443d84b906da172a00ec201003a00d400288de803b05c41af825b114e11942f1842f00da01cc1008415090e0064063801d003e011403881d1078e229402c803f089205c41af825b114e11942f181931156173c217865d00da01cc1008415090e0064063804100863494677857f1a4e0b2c368855d22d500fe0c981711156173c32e8041007e010c6708d871c62108416586d1101a1ed430285551145096e268806d00e60d7c1008415090e00640b880c70086119412d85cd017234922e6c35f0b9a05c4036804100e20a8c1448d6a8b9b10bc1af817100da01c416485cd05460a2471e45cd8b9a0d7c0c9817100de01b403882a306520a2449c86af0aaa397a2e6c35f02e201b4022807105460a2472b425b88ca1714036807306be080420a8487085e010402180450d6e197412d86cb0d9217342108e2f059636122e6c041007e010c65782cb199d15fe01f80451a821084655425b88ca17142f8806d00e60d7c1008415090e00640b880c7085e0074038880d100a1ed4304825b175e1c0c12c81d11a4d096e23285c50082010c12d825d0e06311463f8bcf18620bd41648c64893719743fd4201850a1344100849a89a30d7c430449b86be064c24d894902e222ac0368071054617e4217806f008200fc00c8043008a030c3768d2b0652253446c83150b8a389c6b28e3b19a234a4165841d02fe199a24dc6ed085e05c41af85f90936286445383151f5e3d7c45f449b885e19740b890db10161ea424d88a9062a28d4452449b885e436c4028ed70fbe49ac2178315118210b6341915e87470db4516435f806a1bbc43a43338d060dd47d642ab82e22d1c144887a853f0ae41884285806a21d202cc0591a82110c69f422f85c244ca0c9c0350dd6064a08dc5f508f2454a01ac11b0de600d208dc11b045e219c9538856840b17042f78f771e6a3d5208dc11b10c10806144822e8393107c72b41ad85521fd208dc6f5006b21b40b881ad0c02178421684d1039212e414288a10556225c0b8887b1d8620343a68fab06be2084036860100e20a7c020803f006a010c1468da90afe081410088a3034e3ae46668d610746497c08d86fa8557180425c817110f639b445488a30ae644a2142c333085a011401f81ad0b861784142828309a20aac28487fb101a1ed4304846321f205c403680190a62030c2948d2b11c50cce14281ad0bc210b42688515055700fc02282ab087d0a160d68601085a072425c852911160a14444852b06662212142c1ad0c0210b40e484b90a5249ec44541c9835a170c0e48285093620ca2e5c5db0b8600fc0218045049635a413f843d087214242318cd30ff50a160e48285085d15d62848f3889370d5428241c982e2228c0b884d1035a072444b8e6d16a222a20e4c171113206b40e488051dae0aa41aa842d0aea21ec2ed860100da00fc0218071065e07f424d4575835a170c2f081710aea22d444c457f82e21734451457589a206b43468285115a44bc45d44d18cb6196447a44b982e201b401f804300e2176c109849b8546093a216c845085a126c2ba442d893613440d685c30bc22354337917f1e52205c1a584b9085915d626881ad0b861dac28888051eb23a9c8bf894289a3194432d8902893739b424d88af0972205c7aa88d08973459c0d6449b8936205c37f876b1089126e7aa885888330d442824285835a170c2f08e6d04ce0d2c28288b71182196c3378f28835b13440d6822f82e2209a0d6c4b90936221c0d6849b11ea01bc036807100e62d5c0ff85ef050a1ae4037806d00e201cc7e08921101a3eac11784191d7220b2117cfc1101a1d3414281ff0b9e126c11781a7116106b625c85750d8e) (ReplayFast.packedGroup 6 0x16c422b47778aa216cc2d68ab484b7096c42b877690f7370c6e786031b9121d6144828d145121ce2e085c712c521b6014819f0ff121ae435817902fa364a435cdcd0306368a433ccc1030632ca432cae515bd21868e690f28893112474c485f86de0db412180fa907f272c4ec850d139d20b641f8d1e9003200441648598b8617144e347b399ea1eca224c4491a8d12262448b6a90af107c20d8cc690ab023419c816a820b04144ee485194b6255c1ae89b28d1702a434585db047216f2427cea517b121267128b9a908b176c128478b8bb6084412740d38f16034a421c46513b1209e1368eee8993129c20d89b884cf08fc35d412f904e04bc1338fcc80b301647294345868a0dba1c8c4c90722117241fc17f02fa340a41ed2971e8d20e621f802b075d20de7e88506886b169c2d984349067169c2d9843c86b302744b58359133920c615882e68d171924323868a905b36940c18dce905301fc414482b80f201d4278482980f613c2413c12f1b251ede40087b7091305f424447d787de2eda02cc0591a750dae1b587d69047023415542538b4e16d412942a1854239ac1c08e40815f169c2da825080bf017c05748218b5240ba3e7c5a50f9d207e1d489ac902315cc2b58ada901f18048da91a4846b08d48124327856203ea18bc37520d1091e1238326858b16a418b417b82f635546ab82c51ab11f766b58e3d059238aa07ec14101f90ee60dd90cd07710bc6178864d0b6a1f72403c6010b023372400c17902fa36523fac1831b3d1ede30187b68fbb09ec54747bf8f7e3462345c1170d151ede0bc87b68fb305fc678436b86d639941c08e3c8faf37f4702837d1c1d1ede0be8d90830301240c0478b81ba1eda069c0d30f6d12260bc8d8a81a7038406943b98aa619321b5c37f07063922150c48906fe393a01dc03b0aaa0f6c3c54181809a012c6d340d78092035a0bdc3b9058e0b246f840df9bae06046d540d7808e33ca06ac791054103461b5817a819f034406780db01aa329a067ccc9019e3462068c0d701be0344655451389ea144a3e6cce9030a35423dfc1871b3d1ede85190a11a5d1ece68881871b2d1e1e2e186511d951c967e08659214904ee0a0813a81a7034c68c46678092199a09dc1450276368209ec13d02923532241c483026d002e0a0924101fa1c940058787074d1ebe2d385b308710ef683f8989069e25520bdcd8f1b8e05ec685436b86d605dc0ba8cfa850b05e4009c013030a0ef2009cd05030e3622006cf9f0946003400982848f5b129c21089b886af0d5c10185d1144a0cba3d2cf810a2e1eba3cbc28d144d1e56083906c8f27106c1eb80db08d61e8c3d087850e263c0c9224791828a05240a58d5688b716cc2d6845a8f1b009c0614789a20a45a2153c2a9069a1974153478185c24082097c12f1f9a05d40bd8d0e8eef38742108cc88edb0144029830683df014c0f780808ecf11ec23b80808ecb14a429889ce8ec7148429289cc8ec3380c6f982c91ab51d7e3af85551b011d7e6c182c91cdd09be1378f7b0b791d76158832101f51d4e083816c8e93194c3cb87a90ab21a4c0d1831305c9105e2f08203051a0d3c91686a90eda1f8420b41fb83ea07ec07d47439e5a3afc831471b85aa06da12ac1f703e6092a11bc0ef046e023c12a4285a4be107438d41ab8432417c1b981ab05091b3e15882e48d53080c2f0828d0e924af233dc6eb13d11896312862e8ac307a41ff42298b861b3c406880510221d4c76b87010ac102c605880b3004e414a0ccc6a910ca19ec0cc8742806f00dc01d828d04510666421865b0a1a066440787fa8eaf02340b5473d86a23cb440b87690dfe1b343128eb48cf72194354873d0eae14241a58843109e207c1ae835106b614444118831105620dc71c8169056649ec0b388470e7218fc33d8ec710e614ac41e4757807600f435588548e7b1cf435447438dee217a39ec73d10a91aa643586f310c9198686f80fa8ab7197c354448d8cfa4592168c03b007221f444688830cc20aa4168803b007a19842ad4199891a066239ec5c91f823e8c01d803d0cb2156a00cc01918e11ce600c8ad68e6f00645a0473380324ad219fc019067d1cc600c88ea8e3f006472d471780321d7a38ac0190f6d1c0e00c87be8dfb006495944818032120237dc019100d0ade00c82b68dbf006447d46d980323e52368c019203d1b2e00c87dc8d67006484746a180323f8234fc0191fa50e6e00c839a8d230064751468f80323d6a346c0191e951a2e00c8f3e8cd70064400466980323c02019c0190065020600c80808ccf04fc35941c98cce072472e841d1cb1072621081c88ccf336466b841b19a9191620e8cbe8c830cdc1b6461b8bf607420eac03b03a916662e08598839b0734511461785c219a22fcd2050005080604c82008be7191403645f187e61e4a2e6c6550eb9172e32887a48747194c1d1440f81d21a7a020c40f008112461ae8b66873b12441ce438d8a360e322dbc2e1205115fe1708f9c85cb0b8417242eb85c20baa173c2e105cd1346170866a89730b84525448785c22922229c1dd14850b3615482cc87870b841e1442f8d8639d2201c653251d0f963379120874719bc8e743918b6616da1afc03d20010c260298c5e85d32bac00142cb8b8a1b62155cecd0da50a9e33b858c82230c4418481112551))) (q (q (ReplayFast.packedGroup 6 0x16d41b68641061223a200ac0150a91012625e8eaf08a900563238003073e1bb437b86f30c7a16b42d985b50c92169c31b80150872051c33c80491166222c2b291831ade466c12788e903ea2b4c22b8fa7014f18f432384cb0b5a16d432480a7061609ec08740a78c7a191c265844b0b5a0dec40981c106021f9c1ea89f080930c8c190869e802b0054379864910be18f42da8049061600941a440499166222c121864910be03543438003073e16cc323887f06e6141c6bd8aef028e075c43280d323d6105430683ce802b1abc37386f306da154c2f986ed089616d4324868b0692009409d86470c7a16d43248349004a133c04686af0d0e000c2d686430aa6154431b8b070646205401988e905e203e40a38049217610542208015014e0f447cf8bc28d171bcc1b686af0c8e16cc19b85070d16051a47cc9e3233e41e2345c415066e000c1cf91d70d0e0bd482f82f70d1630ec0258aef001204ec02a853291eb0f5c00648f380060e7c73841d783ae23aa3a0cc1f0e82301a477d0831a690486251812091db071485c48eb9c22313a235c003073e16cc2d3843d0c8e13fc34386f30dda11542258ca117222f5464e80db0946051420e8ac30a4a148423548e98b66154c2a881690da11a7e34f8370816302c4092851c91cf10d422a40498c8e18f4267800300922ee45f584a3165123967da804b002922fe8f58003007a005c385817f176504fe60e813f17b500560048003073e475c01e92d91936424c00a404b809601245ee45f3848617ca1e8c1e503ba481c61c43cf8a660f441e78c948a67000c01e88bf0a66326a45fc003007a018c3c18f8d094643ac5e6488b8c92154c314888a8d1716b42d9864306e20bdc34543ff80062fa46498c9b07fe2f420ebc1dd03ae308a45ac38318d51ec608687568abb1574488474780d601a42c343d385620f4c1834207840e0eb21ffd0fb21ce1d1a1e9c3ff01f50f461ee83d286bf1ec418641ed8376092a09cc1ed061500ee0018081151e04e48f5835f007632621ddc3d10776402423740298052008401382150e6105d67058dad02ea378a112c41d044921b6083875690931a1418647c39e0e0f1a087c137005a043c8aa46958cde44e434a47b190da07423c8c51b0bae47da38bc6850e2d1c264248c0e82bf1ac40af46b390ca0f1a132c2ff229d07fe0ff91e6833f067c13245bd8fd2133209ec3c7099904ee09e813a8493111c7c54239847209242de44e3899a015435944c18c6618e426744bd80062f5460391df1941112611f87c3116a29d21efc4c109790f6e2248443088e351209dc13b117e04fc6a441438286138c74d83db1d21050e1ee83de81ab03543c88142828f1bcc28e41439c0e050c0a38d5c87bf0f5c1ef8e948a6714cc02680471a8514ce38492d90f46491c2238d42802b005429983d91d250f4e1e983d91d1d138e1ec83e11d2511ae1ee846b0f62138a436c19b10d9238e8d1812d20ea466246fc12511bd138e1ee84e291bf084c2ec87cf104216f246ec66f062a0aa43cf90e291b701a403383290ed91f0648088fd052512ee25a84bb1b61174e2e087c0887711fc2e9843a91b300145674609a26a182404f83f914812356940845891a3001457a44b79d0612dc6d748cd881a2ada0f6c1ed06211c46388822c8f0f15ac3c348c986ca2b2a15ac36d06de0ad40d980fa843b087415f81a0918b37140c18d9a9187229c6e348c18eda1c5a45fc13d027635723d7c003073e1eba45dce091abe0b246fb48b983e60c1a45bc64919c60baa45ac1f90d6922964528e16890f121c70c48b38c6e18f435a43eb87d64032458c5a90b5e187a457c45724561162456c67f11410f16207802b078922ae0be8d8e915316ac2d8861e914f060c6ce41518d3a1a9c0a89258914b37a40ba8db6890f40cc6f5430f861e29e2211c573090d0c3e211849f094235e2077c0ef24ae404c187464d8d461a6432643559332286c1aa89ae914703bc86248a185c2433a44fd287131d227632d862e9137174445a43578ed21bfc1ab48998d4e0bba108c2110065225e17f867f0dce3e92179c2f3152d224e3618f5c8c1f183c449403b800600ec1af8c2e912b3aa42d042258592089451844218006108420d8b8c8cd319bc154889b1d610a7e15c829f0615057e0af8f74853f057c5aa91dd0cd20a7a449c6130b79224600183db079e3262447c04f00aa1162446c16b01a10a5e14b829901011fbe01487ee911703ec1b84407880e10ea3a7c28b06d9101e203874e9113222477a47d9830a345a06fc0df1a590a1628384130e05004e142801302fa1f6243dc4051fa121de086906c8e2f1c5c18547f590f6180c3fa41118c9604420a0cd131a2903560a080d4850b058c14247258b921c9220bc5c5082d21861a8929e90ab03ac430471b8226215218bc683062d04f60a0813c891b13a424645f383e61c6a205c63f0be500660278018873b102c1ce4039807221da37ec3730df912e633884b8911305f40bf8d00910f05e40bf8d0e910b2dc46fd48839c7e0b2471644d5a01a0e4c26a487f866e217a432c5b30b5a11721f3c3e7078d215e362903e8af300bc7e88502858b215c16285788f831f042ac476396121d8c4e7852b13d9204640888648a3f147c43f85250a422bf243fcb050a562d1243ecf2f1e6a111242bc2c5049e) (ReplayFast.packedGroup 6 0x3e649408fe300fe071402588e525b2425c094411f8c8e18f432486370cf202c2071c5b50c92038c11d8a91047e0dc41a280a305ee03ea071c63d0c8e192431b80e3023e009433c851d082a192401280d301aa16b42d3885f03f2180430f86ef0aca222c22582210486089485d8aef08823e6412b83b520f2216c1e78015000600f40ad8f8b05261f72112c6490c6e191c31e867910ca1834265876283f316d43248349001a0dd437c411f81c618f432480a310fe0c2a071c01501a600342d685a70aa617cc071826b01f2047c28a81f90c3e2a8c8e8807905fa0d840b741f98c7a00342d686f9204e1ba208fc02501aa0034001803d0c7a16b432386430aa218dc92890c5255a219403c8077078e161c08f862307aa43b47da83f116262fac251870a81c7003431e85ad0c8e19242d386370cf2028c0fc861f0dde2a8c22583e905ee132c07141f9801a18f42d686f905ee1ba20adc003007a1c1496c872118362f447708c028147191c32481170146213a006c15b0a8e00320adc3bd044a056c21c8003073e10d42d382691166003400d837d1dfa07e430c8c8507d2426c676845b0dda0f4200dc5b30c8e006a1becc7918d60df462d415b88721abc00682250b4e09a40ad92c900060e7c21a85ad0b66191c2d3861f0772006c66f427b893e199a112c3bd001a151c31e863704f61ad416b822500060e7c006853f086a099c235427b801a089477e807d2591089631e8637044a1ad416b8225001a14fc13d8003073e10d42d385ad0c3e0ee42248cde84f7000c1cf800d0b4e16b430f853f086a03ac86286f304f50896006822502aa003437b8d6f0321089621c82250d5e19242a980fb03f606e4121846a887314fc00642258d5e00348d9853f1672000c1cf843508720894224c421023a26e2112c5b50b4e093c001839f086a316c6358c37193a2e441128bd4823b04740014439801a03ac86280b308723abc09284551ba5076e0018c290aaa31ea0ecc1d903ce076c61e41d998da0764626443d932a265c4ce919d1a72266221cc003132a263c1d2898a877b13a429b8541087109ee1dc8eaf07790036006854104f613a421cc6ed0eee0f462d9864709fe1d8a1e6c421137106f62a9824305be06f21dec45519bd0ee600189e514120e944e1427b8a6e0032005c4a30015082e31e86470c8618dc0f982d50771055e60e8bbd0bf2308208ec49f094e2f4a082c553216103862da86490b4e0bac12683bc802b005c60d80e1181d0036006801502ae22cc2f8807b2192055c459800d0a761bb437980150c9217c40fd85b30c8e13fc0fa811d00060e7c2da85a7020a093c21e888b013a082a0abc27b02ae432400a43098006232c47883a5121d09ee3238003073e005400685b30b4e14ec37986f70dda1abc27f8105087a11540e0cca1194a17e45ea41058b66191c27f8025114646ec239876280bf26ec4f783a513b9005600680150de614ec32385b30a0e0f3486f847323761d040f0804987aa041200ac00d0a76191c2d985070dda000c1cf85a70092449c6298762801b003445986f72306070486481c1001a1bb437b86f31166005432482e72366017c1298e971a69017e459864905ce46cc5e2844b1ade15940468003073e16cc2da8995132e26744cc924d131e017c32f85e704fe15d20e0c00d002a0c240e083d100060e7c2d985a708721bcc86f907b04f63abc22a8c1f06fe31aa13dc5b304f50f4632482e50aa623ba184c1c10dee18f431b88e2838316d400a8649068e0034376844b11661bdc6b786f30d0e0b9c0e091b3077a2f1412983090c920b9c2da834700060e7c2d9805f2476207c1aa898f133a142432f81c6861302a4024420b88aa31e20d3c25300060e7c2d985a70872394461489bf1316069c4ac400d8d5e003437391a281c7000c1cf838b1651003607192070019012637986470d0e16cc1058048801b1bcc00a800d00060e7c2d985a7087219241758253013b000c04e889f141a0e944e341238e42000c1cf8c151cfe048a006c0d50d0e000c63a8c73170a00345e340e3a40e038a178cc7518f617e45e340e385e21abc06980150dee000c1cf86870b4e038c0fb80ed1e4a431426e8ebb02dd038e012800901aa18f42d686470b6a190c2d385510c6e4934126807900ee038c956811f082a02d402586b30a650bc635786f70de600549038687038216d4324834700060bac1aa881f2476159c7398ca28383000c63a8bc723be2fea08fc2f505e1005637b8015038222cc8c190c9002a000c1cf85b30b4e047c21c86f306120f321e7c8eb1c22077461343cd9d5e437c22a87408613169c001839f0b6610e413dc6470417141c0a341c185ae005209fc72d027d047e00a86ed0dee0b5c459919b230a070432385b30a0e18f42d6811f03af132c22b87628383437c85c40d580060f5c1ec8c9a81a7476c59a401580060e7c37b86f30c7a16cc32485a70c6e005411d84490872035445980fb1dfa466c1b683cd01a60704141845481a71bdc37980d3028d0356001839f0b66169c37b863d0c6e005422484390dda112c37986870d5e475c06a804902c607042108455137220ec4df89c70506218410541c18d0e000c6508c9d17aa00345c840d5802a1abc001839f0b66169c37b863d0c6e112421c86f3028e1b9c069c6490c6e191c31e86790b5a)) (q (ReplayFast.packedGroup 6 0x2e0038003073e10d40258011001a18f42d686490b4e154c22a8eaf0016013486f90c9219601f403d8587006a187a026c11d0099002e0038eaf00060e7c21a85ad0c8e024486280ed001501360038003073e10d41e6404b80221bbc2258601000e0034001803d073e16cc3238c1f1942005c1ec8149009246fc23c861d09fe32940f08c5318b6147c57f8c97070246440f29067009a31e4383880504161d547538c831eaa15f2024c0070a91002e00590ec8023001c00680030c7a16cc32385810096017c04284ff009200440f081df0966133c239814d013a1d9c6108ca303a6005c1ec849f0292029a024c05f009618f432384cb0b66001c27f90df0091021602f800700060e7c21a808508aa001c2d986470aa23c7c76383ca813b0034827919f05d214442868ad4810b001c001839f086a017c02585b308aa437c7578f1f050621b4210800d0b0246dc07a89ba8107018c3dc801080c7001c0068581194a328431e86470996325c25a80f280bf001c0068581194a467c0068ae10df1012e00685810006034c0128157023a467c651804b0076326402f838f096a10547fd403b83be00ea02fc5b30c8e001c27f8ca30c7a132c64c84b515822c642878b22809700342c08007004a04748cf8bd700060e7c21a84c9193d00960068581000e070200cc05100aa00343a381f1061203d400a873b05d224da003c53b0b5a001c02785b300aa1184323863d0ffe00343a380510a6e0f5448a890f122223842b487d6802b07c4006874700aa0144489893512823b3c07a400b801a3852003c53b0a6e14fc00381250c92154c00586f50dd61b74225801521be006486491c7219601ec0dc82e4803300342c091b71c4100560068581000646dc6518c21193e2f5c5c98017094610748f788f88017145c28d8125001a16b432485a70aa602c435d80b300f201dc2c381b90c3e1b7410f80e105e1001e29f800721be001c00587af010600342d685b30c8e169c28e850711d2006400a8025009646dc30f8851116e338c0d3404b984200ee0bf8bb6802b1ebc001839f0c9247cc17382f70716031c4dc400780161ebc0418003073e18f43238551027e133c00a803b0096021443283cb07aa26ec4e689ef1afa001c1d083a5176629cc5d8404b8b6a19241a3885120f500ee057825323c2379200ac00b0f5e020c2d986470a3a141c4748015004a00ec67188b7013a069a01dc5ad0b4e187c42882f0804b19242a9862910a20bac0d34015801a18f42d680af00be04cc86986e90b061be2005c00b21be002c8c28083002a00946f280ed0aa6420c00691fb0c8e18f42678003073e16d4324855103ee17ac1fb80cf07962024432831104664942012c0830016461400a85b50b4e09348f08d34802b48d4427400b8106003431e86470b6a19242a98637007600941a386790a3a105400591fb21060bac12f8bc5132a26241d481da801734d400a802501aa003400185ad0b4e0bec025861f016a46dc6518c2117ae002c604404b8c9218dc32380250c7a19e400685ad0b66160455183e90dde075a01dc0d301060354284800d000600f431e85b50c92169c2a98009014609ac07c80a104fe47ec84187f721aa0bac20a822100762f14907804b03b2018c3bf843d0c0211c462381d5186500ee324855321060bac076800d23f6191c31e84cf00120354001803d0b5a16cc2da86430c6e07dc8ee8fe308ae0f540678809052a07fc05a803b07e22fac2518bb8819f003431e85ad0df23c941bc86e88143020c69a8083014609ac07c80cf01a6192404680a105d604140da82c30b4e16b430f826b001a18f437c86e901c6147405580f71fee3dac0b740f78c8e18f42678003073e154443283cb07ee0c7c92540e38b4e16b430f826b01f2002406a8003007a18f42a886370a2a23a492890c5072201e417a83c7009602d458983d50e0a0fc4390812117d5028600685b523160282067c6470c7a133c069855125020f5469a800d0b02180400480d50006474455182c300f2431420a83ff08e21e8c391872f02622fac0908bb881432d543fc40838106437c05040a7800600f46518bb7008e1c2a050c08301c6028477f8de501421ebc2da85a70a3a471c47482df1bfd02863d7863d0c8e192431b8dd48107038c3d785b30c8e154c2a8851d0a0e23a4053810d0066020c00c80cf01a603540068003007a18f42d6864906de0db411080f723f608ec07d82f705f62a0437491eb1f6a12cc37c86010142306c1248b9a814347ac06a8003007a1c14389839f117e028473f40f78586088443280cf01a60354006863d0b5a16d42d38551049e0b540da810f0c3e1be437086e9060247ac0ec811f079612cc07b8005117d03de38480f6823f0354001803d01a6076438285a70b5a187c0918b12821f003431e85ad0c8e16d42c08cc30b0e1834377827900fa132c1bd810e814f003431e85ad014e0dbc02f813321a61ba414a86f880bf191c31e84cf0f5e000c2a8886507960f5402f40a78b6a169c1b7836d049e06d416a88ed014d03de06980d5001a201c47987c1181d029e0b086470c7a133c0068003073e154407b886501020f2c1fb85650b021bbc05340e381c6461408f8f0921be004a08fd0df037a0b5c08f801321761054323863d099e04fc1e7801501aa000c01e85ad0c92190c2a886370882) (ReplayFast.packedGroup 6 0x182c4dd408f811e2732041c7e501061f8a047c9d913ae272c0b989b6810f1fec32d865113cd020e3d486ff0092287c4f4850b13ed018e50c89c3143627940b989f2808f19bc5314045808a1f646e3404582f205fc685401d803a1602020c86f0df21b84004c00512ee26944f2800913d100ee14489e4806b288451189f9139205cc4f5401d8002159428e86c30a121a8c34c86ed00c6103400e91650e1e06c476283b5220a00d4020816b012611742fe803b089501062068ed5057e011201ac00106721d3a00ec51d00c6103401a86ed0d321a8c3618041008e023c45e864b0d0e028422b84590bfa015c006809d10a2158400e404780021a8c0434041800200d4376851d00c6103435786990d461b0c023836f06da0ad4047866b117a020c0528041017a03ec0fd837b0546064c053800c808f0d2c376844b0a3a1a6435185650a120cac02a88bd008e001c26940478162205c05786ff008d02c62f78f2d0a5e06bc310836713ed02be40d88170f6a1bfc82d8a9b1435028634c86a30141029e2b082c48147196c2cf40a187d23f8a047c0010d86138493a816b01262352031c6990d461474031848f22ca0fa40488803011d027666d8d771cee39ec47a8e78812300043f8408f80021b0c142864c810f12ac38f408580024572041c6cb056e0db2031c6ed00bf0134225405784ea0dea02ac00109f6215a024c7fb0936196c4c7403d8bc217b44ea4035800200d428e86c30d461a64024800124a216a43618507091e004c8c19258806b000428e86c3006a13f420984f90e06193201dd07912fe26b45088009142900e64c189a4806b0004351851d006a123c387850722ba1ec201ac0010a3a1a8c34c803924a21b0c01d80010a3a1a8c34c80350dda1abc3618509007a012627d8822807b17742b285070e3e192c173803d00920d543f6881f00aa012c2e2881b102e1ed437f86050ed6210a02ac3b720f1012604f804d086223442e7804920b5013629785311399012e2988f550a5e2be201ec03d11b1011e0238acd07c62b2201dc45911aa0e6401582ab0a0d00d600086c307fa023c782803524de1b4c33540398d46147401d85070c962bb428e803b0d5e141c325885f0d8600e424a86ed24a22354156404987f620343cc842508ca2872023d04d138d00f6298852f157100ee00086c309f61c6c3264039800208e41fe40358002091c1fe40258eda1c5a00dc34d11b9001e31f800680331bac16c401782f2229a00ac34d0cd100461a786a8801b18fc088400b85661ce2004c3510451001e24b86fc8007062c1504001800200240038003073e151c21a4001801215140008009001a002c09286f50a8e41bc2c080110b66191c00384ff0012000c64f8b930f5a03045eb92731811002e003801b0003001c001839f0b66169c2a88001194a00640058435224e11fc3e180628017000c0048007002a2e44005841d0a8e327200ac00910aa00540124001800e000c1cf8019002e10d400040198a8a0022000c00d0b0218040048007000632841ec80151722005c64e841d01b611c43d187a10f0a1c4c000925f17aa021c9398c06802f151c00440158006001c65080090b6a192442a87cb17aa3abc60384a3002a0d2c1a389df02ca269200ac00724a22ed40238ca1001221545ea81450006128c3e58c0720de08841ec8601031600f463c82670486316c02b8c370dde07742258f8d00720a4c33782c91129002e5f0800d13890026006863d0c8e002c00b80090ffe2cda004c00d0e8e0154028800303e200d4004847f00760c2407a80150a220e9437a893a802b008c010800d0dbe24142b488f6801300d4003800d0e8e0154029805100060e7c00c8015106602d4004919f0e76127c6248944801322440048003007a328c5f7827b193100d60f8800d0e8e01540298051000e32946258c9709ca157200bc00b000e000c1cf8435002e00d402491810841012600688d711a615a4467403b80aa0144006874703e20c2407a805311ae234c02f84d9189100d6027805508b6001c001839f086a00343a38c9f176e106c1f788c6802f002c027805508b60144003863d0c8e109c1ed87ff11c1002e006800b0dea1bac2c0844b002e150401a804b00063084651849f0076001c2d9864709fe18f42658b28806b18f432380830049005e00586f5024a012401a8017009700348db4017801a1604001839f23ae001c21a85ad0b66308464f80170096115c08583b08097135c2a883e70006106c00685811932012c22184a5157e2af455d8189147900d60038003073e10d400686f50b023274652804d083a2e449288bb510ca111c174800d16162c3c2b58b0c8023001c001839f086a467c026849f0069002e005854100210136006881115ba3b3c571404b801a000c025881119320e3c9238697074d012e00680030836013456e8ae30f463b3c3c2845f1931004600885b30c8e001c27f8003073e239a008c0070016307c00b80110096042c1d5404b800e16cc0018c9d07ae16b464b8457071e110c02586010dde11bc22587a30efa14bc181404b800e32742218ca500060e7c21a84d7001a413c025881116220e945878b171615012e001838f001a28641dd856916190046003800d1cc60fd462d8aa31169002e008804b001611fc003801a80bf0034562404d883611c201ac41b1935)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc5a140358baa00d20b9c2890f2d059600486eb00121bd4004851b0a2e112c3798529137a27fc4ef8a010c4e27ea0b0cf8922fd056e25d84b682af3de413a811882a345fc0a6c53113ad00a60748fa6801314ec0044001800200a2007c001001d050e00083de827f00040a8413b800222b2077c00101dd04c6000860e825b0004449412b80022282094c00112f904960008b3a8247000442b41218002496208fc00104690476000848282330004137411180021e22087c001046d042e000840a82130004145406d800201b2082c0010e6d03ee00081b081f3000439840f78002122a07ac0010b1503ce00090be81e3000452f40ed80021bea071c001208903860008f6281b7000494a40d78002424206ac0010afd031e000844c817b000427040af80020bba052c001098d02760008ecc812f000488140878002442202bc00120ed012e000809680830004084403d80023cc201ac0011e0900260048515006a280c4ef8ae10a2a142401cca05007220147538f5513f900e680c89fa806b142401a80390dde1bb40204039806a10b437080050a4e272a01ac529089500262848009073e00e4370851d072600d437786ed01aa021c4068799000a23340574039801214741c980bd0a12002428e844b07260e7c025803d0236029401c403d807a27dc50f89e9143617343d587fd202a142a01ec0d5010e2014753880d0f32011c01e840d08ae1774796404b80120274025403d807a3cb4593867701b5012e00086f70d0e142428e844b0d860e4c1cf804b08821034063845908ae403427d83970b3a17f402b807900fe47b40a881992436122446188a50302121c40081e50f6e42b2025c04b1036205c3cc86ff015e035c4e389d90596286a06bc0d5221502be4dc89e50596272a04ec00100120e4c28e809d01ae02bc06b85090149036e4dd82cb1399021e36480872061035e00080d700120e4c28e839f13d6272406d809d13f1036e51086551446142439a85cc81af1bdc00483930a3a123422580af0012112c1c9851d091a000428e86c301ae403427d83970b3a01fc399815101062cba06bc51d0a12000406a839322ba193c1ca875907661b2403c8805115e3a9c02540d58b86173c4e140d386b6262a067c52913f9031e1c9840d117a49d481688ae818b17dc4c240c196d2148c5ad40bd8d0a459205ac10d1e2a459409b409d94b21fc2004c09d0dde002204ec0090a3a02d437b844b0a1202744f489c7143e28542548a0c813b02f404e87c50b9e196c2988f5913a5027600080bd0cb610342fa80c1138a270433785e71eb21cf42df809d1e0a2682060cec502c6103432d848f0d86173c555866f00021dac4028ea70b42173c32d8f5912fe11d44b28745135a134483b40bd9372279c2e7865115e502d6284844b014a02be29789f6814b029405780b18a5e26ea057c65b0b9e14bc7ac89f0814b14bc4ee40a18a5226f204ec5d10b9e256204cc27716b10126158830c803b005c4fc85231409005e294852f13d90026284851d0012012400e89c30002279450d8a1902321dac40587a7045627cc1458016803b0124004801d0002147486f86c30df2005c170822f0d060ac427d82dd05b60c2c03d8082811f177c2af406f9fde05fc0be8cfe8093002400e86e70a3a005e86f812d0256471c03a8027092e22f406280128013005c0044035800a27a2004c6f90dc21474284886f00121a0c53f8a4709a2015200bc01d0dda112c00b89c3143627942e7865b0dce26641ad8f571421005e00e86ed0896147436185090dce005c247848d0e1e00d431d864f0d4e012427e806f076a02640e389c1132e278c503875f123901be1da8135060201bc04c81c706b6265a037c3b510b2023c0b5837b01260264257806e811f0ed40b4833f011e0e7404c8033038e06844e089e3140e068c1d286aa811f2164037808e809304d42478ec50a0e10442098033009242bc02281cf0195012624785070b760fe42d48ec5076a216418081a10fd201fc0df80990092071c037880d1382278c503834b0cc5026650a8b611419023e29889d880df3d5c031c53113a5005e28e801d0a121bb4225801709f6018c28e86c309f600d432785090a5e27dc0e389f080c7005c361806304ca000433f86e70d0e25f4353806f06460ae415d82ab06da1d5c0dd80990126027442885310a5e39145af89cc80c704ec33f86e70d0e050c320806305fe0c34176846d01420504138808e8143000432080a1220604cc1258358814320b467b81e706fe33dc06b87bf02f6262c18d84671e39023e0008141220604cc05b824b0a5e21d2031c0011131005e00b80010dce1b0c0a8859d117a012c40b86ff009200e64ec852b13ed005e37380630b3a0c8c041873306da05d400b84870072379c2518d5281072004009909b09121edc3fa4063800219fc36188bd0a0e0a14209897d0026453c1868271019500d600082f2803b14742848565003a029405a806310b200d4370800513d2021c40687b5045a21bc4bb40358aca018c28e8509006a020c058800105c2159428e86c3011e02bc45e408f8a62023a041c8590256471c0418497117a028404740b5a1be13341f4858901e216f2059c8c502f205f46c640b184624322057c63f04620b6a053c0171156230a052c001003a147436186a30d32460c16d40a18a56) (ReplayFast.packedGroup 6 0x3d42b280e3051a178450981d5142a0d741018389070a062c189814903be118c3278da8840717843ba87730dfe3a9c522900a83ab038c0d8c6f3142503fe40780f58a62171c14684450fc23a9c3f186ff10fa3d543108677201627c44e98a15152a033a071c6870b8e0a34337880f10f9011e375844a802300440ea4023892e00ca008c01113e61bd40118047002227cc37080e301ea0072071c9a713ee06fc20c85c913dd008e4fb89a712be008c44d404793ee26ec4f786590b9e269c1a880e28047179c4f84011802226444d38023037e03fc4fb834d035a1bcc0234023802226444d3802313ea06c41a682a90dc2170c32e900502c6013400e81bb840200ba011c1bb004626440dac657062a0f92011c0110d0e06d4011895e8387036c0e141f9947e27720eac00513b9008e4fa85e1008e07544fb81bb00463d0c4d387e5050e1ea4552899083ab0a342e38491101a1ed411e89f0836b27d410189f7036a27e458a81bb8ad627c20dac65106ee3f644c890db062a202c3d48a3513e106c637989f682eb0b8400886c505660d8471c817510363cbc33680bd002e06667b4800a82eb05d400889ef0b820d8415986c50f6a0c8433f8ebb03aa1c440df4175802227bc2e0836105661b844fa81b5039d004600889f701ff170c4d3835113ba196c071cf5713e100464d380dd12be105c4dd85d70a360042056c53d02c902ae94481ba815317641b28a55042638a2047c36305661d2203fc169011d01ce20a80730a3201fc0f8407381520d941a580dd0de6105422586b900fe054440c87a9015602b429484ad13be264c5008073055235d2056c989136226b432b8a348153102428d84ff092e4a5c2ec86010332105403f842f015211f2055c52913260c5450040a98152090c01982d30bfd01fe1108791015602a403f80ff0159037e8bf8f55142502b63c880a9015a0d9405586bf01c60dec0b78097037e0a240fc91a701bd03fe1c68a95078205d203fc4730f22037437986010bb21e9492a807f01fe112a03fc63b0c6602a405584050d7e038c10983471e8e05b483e810d00fe47748f6835e81ff495406e86f30d7e038c04581bf036203fc10241b18362266a102ca0b040a284a110c22101ba262a110c9c90bb208841b287a5014108864e482210de62712110c9a1093a26e200ac8fd12022a7c5968015155d07a6035812a834b07a445c412b8d0a04aa0a4c4e90041008e2f0802281bb080421440158ca619bc1a682a9062a006c00a8353035a1e7c11081490ee61fcc0d28385154a03742bb8292844b14a44ef41c586a20712110c2a9069a136c166421f8cba173c1ad8f28842b27940df82890cf6177c1a88786842316c42d580e9009502d605a81d8841713a408ec1530239080e1b28eba840314ec29f85370041071e0d183c2808301047f540218042071a004c02100110666010819882cb00840b2417b804205ea0ffc021052d078e010876683c30084100400b8042002a082c0210209076601087328387008419640f9804203e20cbc0210e3d052e0108714800f008400340ed80421202068c02101d9023e01086d081030084919406b80421a82034c0210735019e010869080cb0084347405380421a32028c0210cd500ce0108032809f008404040498ca2170c364880b0f5220343da87d50a9a177c2b585cb162e19c411e8a350092078c302814b07f2496c3de870d04b2065c0e140498bbe15ac0478fff0c0900fe0be8d16804748b43f084328043019c0328191004200fc379887080430124032804f00a201a4010883506e606fc011882505360a043d94023804220d415c80d1007e21c410983471f9601ac033805300a201a42148acb06521f6a010c32b00460084027805102d6004a068c049004600847768051009e004a024c06700ca064402480230042013c028888c809300fc438804f00a20784068804910c607643c786f111b507667e5806b807e145c4384049807e21c4131806500ce0644300804f00a201a441282a5051a18b201fc03f10f214a4297853110a6213442081d9111e14d4764403f807e1bbc431403f8dda21a4328885d0ce215ac034860100d616242ef85c300ca014c02881ff037e0a8c144803f22923954372882f062601220ffc6ed10d2194442e856b1ace20942ef8053009e17ec107881304fa09fc1bb878706a220d20fdc289037d079e1d489b306b60d444c440118bc2171c1468203245a0d3c00887e10c11078e0f181e70c0d07e66fd8d2d02ee375a0c4c01321be06220fbc3dd02961c1a0f8c76509ee2812000c5d5000104be09783371b65079629189ba83c3019c032819083bf13a455641dd8942137a0edc24506320e1a0ecc0511fa9075e1c984d509d613320eac06d05cd074e1a8889c839f108c8bf41c782ca15220e2c7690dfe189451c41c18a9615cc2d141bf837e261c5708976837f458c4b8913f06a244ac4bb81bf12f649ec4b985cf15c2261c7ab897e837f25dc294800480131b7429b8008837b27fc2948a1c83730c5434a41b5808e27e43398a2083634a9c4ca41a7834e3b3c54485731515069e54291411505066610a82108327064c0cc81791a3a128468d41999a1e1284686419382fe06146e684a11b9506263e6817f02f2339a0c0cab308b105d659f923d1f3103060ba80c082f714dc0b241758a52)) (q (ReplayFast.packedGroup 6 0x405a10bc183030a3402108c29d03ba1eca102ce0902f237820afc15f0a9105f625f812a81ef05f465840e98d8a3dec07480f7019107b615983c3068d07160b28f1e833b024c20784cc809f212418e831f009d010e086804306d105560038084828b060c29f814f02aa05746568cbd197e426425087290f061dc428981c50a8e32ec1ee841b028a32dc25a83c1197105ee3428fa9061505be22083c707b505ae7af861b0665030668781871b2502c62ed8406815705bc26280931d8e04540b5405d842649e400180eb04261f2c9268f2324e64b5c2db853f0a8e20f405585db075e1372001c24b104208bc02e8003032e059c76a86c504021ac4352869b09d213bc27f81210016192c7d24003842621143ce8779045e017427480b10182085c2a280a30d621ab42a081c906d6096c3018002814714e40bd405d8146092c0ce822f00ba0c84055405d833a028c100805d10421f3c77c80e508ba1de40f2cf1f00bd067602e802081470174117819d014600820cec24b22763f6480e81ed03ea0bfa051c0a31c7249cc2db40a38496208405180ab83aa02aa051c20105da065c27f8f1f067a18fc1b4830c80bb151c0f2822f0d0e1de410982510b7e21141028821033a167402e8aad0c9e059427f84550896033c2948f5901450176410822f03ca06742ce821302ca13fc108847704961f3c17f834700ba3d8444b421184260794117819d05fe0d1c3ce8845049628ec82c8896833b08bc109879d108a08141258255033a0d041a382f706423aec192874b03c60844110835b0281079612581f507e6084c3ce8584816302c40f28ad8845f1de4109879d040a1be2116ce4702fe05f4672409d82de126404e422b8f92288a114c2712435088e01b8960844308844cf82230a52264a111c2010442267c1118ec90a5e2642111c221133e14c44c642218dc200144c74211938e016c50d41dd837e07ec20041d785c202bc41840c9819217d40254145828a077203fc67d03ad002e1b0800a80a7014c03f42058d8a237a101c5b9042102b629a80ac821f0af4016810d027103be08780ee83d332a40c38cb482330b4c0f4406d8d0a01b2063c45102320844063415982b2153a0fec6c30a0218fc04341d580ee3af20e2c1631e3212840c7404381d6010a0e0c14f21fd06c60fa90c6831f13d44ef4147828e05f40bf8cb5012e33ea0a3cd9d198a061c04b8d1681bf037c0c2818319f5037e68581871b1d036e286895c80b7037c298805a80c7018c3b5405b81fe016c06f8a2313d613cc507405b8402016c37686e10b25016e06d80df01fe016c57089e080b7105402d84550ae6194c1fd85e30b8a392c2cc85d3252227a43f281a3101a1adc3e98eb303820d2c0fe822312ba051c4ee87eb13c5051e78f81470b52391202dc5730ca60fec02d89e920323cdc2cc4151806e25a207fc6f301be036c02385e30b8a02ec40d87b5101e181207ec6d70dba0d2c37980df01fa011c3638037017625a440b80dd11921da44cd89b105520cc40b1852b13ea3c6429480a281fb0d2c06f85e301b6171407f80470176206c40c87d50f6a1d6c51b8605051e0a442b5857b0172054406e8997003719bc32b83150552006c24e874301fa0b3a0a8c03712c903fe06f80db008e178c2e280370176206c3da86050ad6259446489ac81eb258401b8a0481bf03d44ec872b02a2276c06f815101ea27644ed80dd01fe26320a8c0f513b21b8402340f582a2275c0c789db01ea179443781be81eb03d406d815113ae19446d4895b0b8a063c4ed86050fc61bfc759834b06a21de44d140f582a203d44eb418f81ea2c520a8c151031b14444e541518dda05444ed4125824a1f820a8c0bb102e1bfc80c89d081b7119406d80051395051e1008f18824b3a9c05d40e380c6436a06dc46501b611944ec872b08ca2764071898d008e03fe33780bb10321ea455280f58ae62742071c46513b2011c23289d901ba037e071895a81b7018c3b589ca80c7201437f8ea700c502ee05d81bf00c61bfc2f080db1eaa3cb4310862f06960d4475d89ac81b73d5450a917f1eaa06c205dc0630ed200dc370917f01b602ec06f81c50fbe03d4298895b13ae26340398109028e10a207ac9d9133a14940848a0281bf037c06d80bb01b1037e06d80bb00c61bfc37081f102a214c42478109024a263486d89d881b7168433b917f00c61bfc01b89f512be05d4379899121b627da05dc5290b4218847aa80630dfe03fc0678ec90122037c28486650ff62852031c063031a03d43f1803722fe3d5406d81bf0176170450340db8a5e0dcc2fe89f11426033c4b280db09d23b2424689c1149a278c50380ad074a3a320c6c063031614a407fcf55135a27f42f08f2d0c5618847aa80fe831714bc00840ff9d923b1428481631456145c50a40639eaa018a07ac7750a623d5429789f113a63d548bf8463019e284c54a8109029249ec50a89e3132e062c4e0835b140e0e2430184b08173158c42d40a394021bcc5014037806e02e429789f7014619d44f840a3806e27741ae80a281731bcc07f403781ea203c07a81d50ace00dc3798a0c806f17840ea8f5510361ed479587d50ac6207438088170dfe1d3407a856d0ade14c42b280e30b8e0a34363835d1eae1f443bd8037070a193c284818d031e0c4c96c81df082a275c76480b883ab) (ReplayFast.packedGroup 6 0x19c1928ebb148e0214048809f092a0bdc07f871925ae25bc22583c908b2013207fc02103c603b42c78f791146000c10840fd8d4e0ae4042809f1ed2080424b849505ea019c01981e10341027e15c80851d820d0c24a81e080530aec1574027804e36ec5f18d4b01fa029c0a38d9d107a05fc67d809f005211dc23987ad075a36d204fcdbb013e152407f87ad0ea236d207fd193087d03f66a58dbb01fe043c00f854501fa36e425089eb0a5e05ec4ee40ff802a36ec5f180df01ca15e404b80ff08aa129c250887b1b6a36e42a183ed107210dc10d876e804f00546dd8be302222ce493990f305c2037c01381fd01ca025c3b784550a8e21ec21b8edc822300546dd80a71b3a432490e817f00ea33ec00f8fa70a92112c0ce84730a5e07e2087d2731a9620f46dd8be3098a025c2208cb50a8e36dc3c98db525ae0eba07fcdbb01be363c2bc818e81fb33ec0bf8d9d0a8e151429f8db71b723c8c6dd8cfb03d2107c52b87a10e2611a2079c01506e1037609782e281a7005441f40cd8c22185407940c785720dcc1854071819a01c4298927b00b726dc02d89d480e3033429880c702121bdc038927b01ba034c4028ea71eaa274a06ec18d136d02d600a80b481a73e0c06986cc819b080476440c7802a1bdc24780c713d2287c24e89b309a2015a063c109044102f600a89d88173031c0ab406980d21d4c0eb40a9a4ee05b408684e280e7054c039408b811627e2021c0432595023e4f2805b1371022e01b895e80e719fc090404780b6272401b8958802b005402340519e32010e0448042802b1bcc00a86f51432054437a86f3002a286400f85d900e6014404587a500b62712045c051003e1bd43798015143201cc100842913360d9405d89c51362205c07e87690d1200ba028c6f3002a006e2948a00802b022c18a86f504020054028801b085202f433786f301720cac75d808f10321ea48db869281171bd410080510852006c4cc405180a2006c37a896680370054028801b011645fc40d8fab12c615cc32988730ab2068c1d1831306561b3c4b184030221022e00d8201002a10a42ec80a9041e4144045856b154e127459540a9803619bc0548573019a0d3424e81ad14dd03361008429044102a61008429011706d4110401b8402005400d8acb0bb210a400f80730116084c05490510f4a03fc4df401b80a2258c00d84030199006e00a805112c621cc33782b1039d005602882010db6006c06e878112ae1bd400a810f0036007c06e805122fe20643d4852901ea04244af850b0ad62592087c01b01ba01444ae401b821e006c05cc6f5002a26ba00dc10f0696088432b83150bc245fc0dc816107ca206c40c83e105220a3c2b587d50eb626b405c801a8223258c43986530ae60b448bf9115221a18d41d1881b102e0a4414783151f561da451788810ab207dc39f820d03520654197410f8dae014437a820111920d2c4b38963019b45fc40e870110321ea440d87d51f5619bc32985c10ae64454886863503b62a942ac829107ba114c1308a32817b194c32b8aa880a300dc37a801500a200dc066402380463b1a028c0370dea0144508408f8cde16840d7852914f5014601b866f0dea080437985e700a202f43c085bf1e5a206450491b7011d02f61108571037d014601b86f5050e26645048315211100b60168027017a0142025c6c505720d1c2d585b10b76012c22e41038f2a041c046863f1de60b0403a800b05f902d600f86f88113192c15d8113029501ee07284c5106d005600f8015037900667aa8b62802b007c34386f90032005419580598212062a00ac01f0d0e1be400c832b1332127400a40438d0a03ea01dc3510ca21af42c88edf245d007e3708005003e010c437803a80871b8400289e2803f007c370808880771bbc37686e1042a164a00fc01f06260ccc18b86ef0dd610b4341837504021b04370803b00862ba40ec886f21be044409082330ac24184118888500b2001454c852d1539016618983830ec1010e1ba8683003e0c4c18b83330dd6080401d886f14fe416403d8ea080770ccc18b81030d0204d486f8a5d1ebe29fc52390c302d615842d2887703d6093c0b8401f80760acc1ba8fd9003e15142a3832b0dde080437586ed0dc21a0c216886f1ebe29fc5238233053a16941df834b21d220f496b81d5008604e493b8207000a26e40e48173035d010e41e83c7029e02d4750845500b205bc0d38a6914ce29842428a6c8077007c37786eb0dda21bc7af8a7f148e16940ea905d0daa0dc40b583170666010c0cf401f83ba05dc8e3817706ea043c00f86ef040233dc437822f04261a0c1998f5f0ac2169401d906103d641643408ea0807720f467b810d110a093c43b8681026e4b2c03e83af1ae200ec0df4177821e007c1ba8e031bbe05dc699410f846629fa00fc1dd045e1bb41ba8e9f0b621694377886f14fe0ae43418b5504021b0441e801f0d02014c540881503960bb4151824f013e051a00fc10f16aa47740b69277011a04e412f918d003d08be0ee8a470dd60dc20eec22f03ba08ce437842d1fcd08c6159866083bb08cc11782b306ea1bbc0ee866106ea3f6437786ed0d822a04437817d053a0084774823083bb21bc7ec829d03ba18b2119c37510de15845278f1705aa0cca118c1dd236e3952117c37505660d243dd8045085a))) (q (q (ReplayFast.packedGroup 6 0x4ac0fa805d23720082002c21306c202d40028151006a16dc71c808d04260d8478b82e10d8a02bc01682f9022a002c04e4035800a0d8405a821302a238e406c900f0402041c081814b0f29001605a80d91c721b140708005006a070c10983611e2e38e4362927700d1056e0c281871b1903364418d6c812301040484005819a001202dc60100b5055e30086d481d303a400240c98192001204cc099000900d601a800482ab10ec00240838c02020a000c001000905463ce8004829b22c4002414791520012098c131000904b60968004828307fc002413f8c02460a08dc11b000904e63008ba6826f3c8400240f981f2001209ac79b000904ce945800481af035c002412fa2e60012095d0ed0009044e300906082033efc00240fb9f0a0012078c6f7000903b6309800481c3184400240dd8bea001206cc5d50009033e14c8004818b1874002406f88f2001202ac2b90135013e158804e801314fc004403980723d5a016c36100a90066361802c800b279400c89f30a5e001200cc00500de14a403880390cb6040436688051d4e0062060cdd90a9101860868061060d023e0478140817713a40e240ab8592348a047ccf7058e08b2044c3d3034a0c9a042c133000501ae0fa821c80c7017c017801c80b3016400f896c80b314bc02c807112bd01664b0801f00c5015610986c5025607b40d9806a80730154008835d069600e406d8059010a1de4502408580b200441ae80550072036c286834b0ef227aa02cc5290696004475d81bf00aa0d6c11082b100b227ec500871d097227f201cc059003e0d6c00882210696021471c80390a522f2450781c714d5021602a835d12c2018e294896c8073007c02a803880b30d6c008822105620d2c75d867f06423f6c2f490df0ac20c3202ac01106b6088402a80630a5e0162031c34b1c72059c089868308950166008805506b608841a58e3902ce044c341810902ea27cc070805e80ab0d741ad8011044204244af86310a5e25b2019c2170181006e4438dcd030a3472008c01f003600cc02c801100ce03b402a80891eaa15a440c87a90a16023a02cc01b00ce01c401dc52901d500ce00d86f700de00cc01d801b003e019c05d881b010a3eac0478a5300a900ee37b801b00de02242b380548067006c00f80670dee01bc01b80dd0bb602ec40d87b51f56178410080550b82023c32f8033017a00ec302855708c60e7c26e852501d500ee2b38088806701540478ae7073e156c044401b8066016401d83510036088407182a90cba163433a8a108037006c33f805905c20ac403180fb0315018e02c86e1007600cc0de85290176277c40b86ff03a5016600d86ed089500ee37b801b8066006c031809f0b3619bc01d82a9044214a40558059139d02ae298809e80c7018c04fc01f0895018e00d8063013e083c01983510b362bc4337803b0552088405585d508f204b406282010aca033c07e8f73073e14a439289fa819f018c04f820f00660d4400d8af10b3619bc01d82a9044202ac096873d0bce033a055c6e1037a17f407881091386279400885971411006e019801f1442006c50c80bb102e1bfc0e989e68037007c5108063013e083c055812d003502ae00f814d1441027e00f844b006606fc1a88505026a1724402809f20ce02ac7c78224815706fc0198351013e19bc2ca8163026a201483385090a0a3c6401780110b9214ac4e8409f80660d440df85050b92282a031c01f00c600cc1ab8817089614a42978f55002201c44fe4063889614a44b08071031500ce06c80330272080409b809f00c604bc7639297005e00342ce80ab11a904be01986ed025e26d209cc13700c6008209bc09f0022018c01986ed136a028c29089a91d8e4a5c0178181092e2ac204fc0330dda26d404f86f7135e038c1108109025f14a44d4406380661bb44da8479135e027c23989a100c62692019c033135e04bc4d84033803e26d406c82010a5226a4763879b005e10ac24b80930fde00ca06cc01f01b226d206dc96101b60372088c11113d502d630080b4826b08242f786e281ff03fc4f5412f8c021a1c05a41299b7e19146de403f830e00fa091c219202d044e1598198801b0c840064015802a0d62088c0150455026600a80988137005404d410f802a190207fc015039903f600a845481ef00541b740ed802a287a075c0151405037600a896a81a300544fb409f802a26ca047c01513d1022600a8a14810b00544e3406f802a286a033c0151445015600a8a0c80830054268400d8d4e1a7436180670082003419a80fb02520bdc19b80550a7e0dd4017805e80ab0cdc00982010a0600bc209800701950036361806700821a9c34e81d90246123c09f833b0672034402a86b1064a0c8c0aa800d010a007c00a819b1dfe0dc41a586b100de3be4719871901d6112c37b878b033e2d7c298805a80df0374037822d09421bdc01080ed03c6023a042c96f0e960082033c01506da0102028c86702f203da020c01f002a080403381e70d861a7435386b10082027c042822108960144008836902b6293418789a5054e27a2042c0150d3a1b0c353809f0dee019c02081e70d62008404482010d620c9419180848113080436180890251027e37b8067040200bc78c801108963d34295805a810b078c07683eb061e023a033c20101fa07cc37b86a70d62) (ReplayFast.packedGroup 6 0x57487f81808007002c0038183004a000c2a28201003e151c05a8687001e025c07281c11d5a15e40318191099a051400e807f01fa353c6df8dc111ea36f2007c00b016a000c2a382010a8a001c0c18185004a003c0198cfd19fe0f7400984b3098219f4910808719c9004e00f8026801f002c00f8201001e0884031809f1e3214a407180ea801f000c0128547003e080400d400b804a002c17080f10056080400f82b10026018c084800e8027002c0158201002500ae00f800301ca06440ae81c1004a025c00580070306009c08484cd0402151c02180fd072604a4050844a804f000c29f8062801703c40038183030a000c01381c10015009e00881d520ba0004079801519f243dc69890df036e33ac0558220801f029400740078006075496b8007029e070436c92c90102080400f80270022417c15c8063037e026c78c830103e22d7c89b80fd1a1e377412e8dd0804f007c100800325ae075400386d90382009400dc2e10562018c08480a508b207c2007c01f016a04dc0f84007800614fc00780070006075496b801b01ca007c0318229009d007643d84368037003c009c033003e018c08480fd03e203fc00881010a5238e407a400f8022002c007800120be004c0c3800301e2055c0df82891b15004e00180f102ae06fc1448d06801f03cc00a815b1a11002e00882b920be001c00181d501ca3bdc0618095068e03cc000867f04520c32003c00700aa0042003c00301be3bdc072819102ba05ec1838ead003e00941588831064e0224788819b20be09cc31f80f7000e045c08f80650ec5001e45e807a800700940018189000e05940c9801b003e002c07e8111005e3c644e5852b13b9002e0038165003e0084001801b12a611cc069853101fd001e00185410026011400380110572054c82f800b023a00042788829105602d407983f50536051c1a3400b802213a425f804100ad001e0a982e102fa0c1409040038006002c03680068017000c86f8011000e002c007810b012e00740ac85410a6e10fc435850101f9007634d80d4801738e483a40078006437c0108165014e02e40768f7b0a06011c00190df00420594053886b1ef602e428185db01f9000e008801d000602b478c800710d6029c05c8f7b0b4a00f42a084cd089e03b4413803e800f000c00384e90002009a003c003003a3dec231802b0016001c05c81310b7e02d433e809f0996178431c82f703be159409286048057103c227802b16910076001814900020074010802782fa0ae426180f3000e0d1a00ec0030292000404b80a7016a003c1708109056600840a184e70a6e21ac07e843f043620e40aa80cb003a209c0a6401d83620462007c0f3001d000e04b8027002200d400e80a700a201240cb80b300961224001822701b60804435404b904e09b4073804a8093029c00880f3000208042a4886b01e21ab4276808300ee15e405880fc803b00d401380110092065c00f801c8093004407980010402082c2a44035804e004405683c51ef6140c11080071e7a02e42d28035068e012417b80f3023e090401e80cd11760e0c1024049817216940568f7b0a06004443580f3007b00f407e403585720042013c201002238e401a802701e2011e04f8529044500fe4358489051a036a013c201004e152401f80a7017202d4076403f8402009c2a4801120be02d403787c6804f080401a803f004d010e43d8154804f00d400880971056009c43580fd10f602d40aa4027804e4b2a01fc0111c720b84039886b01e2036c53f803701fd00d60088e39003e254c2818579005e3dec03c8075004213c402380f0804f417c3c640258d8a0042007c0150165002e15c8349000f16c42dd81230432080c22b4005866e000a000c0050002007c0f84005803e00141008f190002017a002c00525ae001c19b80b50002007c1008545252e017406791a7027a017a002c005238e059c003800106e63f9c19b8005044202d4100800b018a00840af800f011d002e003801f0402000419b80b5001616bc0f2400f8082010a000c213006a001c1b982130d8a02d406c80d700de0804000800f004a01e406480c0804b02d403780010042037410986c501ae001c1b9800f02a6080406c8141001604ac81380fd0036384c064400f8402001c007800901fa21aa007c20101fa2222000c00706e602d4362806f01ba036496b81d5001e00042c3812e8003001c1b980b504261b1406b854501ba0364007801f0402000406791a7003a1a1405480fd0065002619b86c5012e0212003c2131d820d2c15c8349003e0014110800902d2009401f81bf013206ac00384ff0a1201245108067142e04e432b8315004e419a024c6b90a5e14c47a7805b012217f44fa80d11096211c02489f0807f095c0658035816a04b2013c67116dd009600f844b016a0024109812d004a49ec0264025803e112c05a80fb037e17bc0048213025a00141108531017a275c4db866f043d002615c821306923d1c00f80050012417401380930382009400e402780120754002905d0572084c1a49277003e1b1405a80d901f6018401f40098572084c1a49277003e3b043628035016a002406c8027021a00fe07c81f0804f00fc01340358572084c1a4801f1d820014049816d021a02d4004844b01b203a42a4829f0d0a005a005c21302a204cc36280d901de)) (q (ReplayFast.packedGroup 3 0x104003848f0209001e003800900fa00c41e4811a801306ec09a809304024a5c0114007826a046c0378003040243fc76491750a91000e001800905c2003c90e84ef081a001c05d86c320b219fc09d82b1064244443ae8019092a0c3401485410302185c13881d080130804009800f09de103400380bb002241640b492971d8e060431f800d01e2002c05f80e71182043c004801503f602da009c541001f001c0b28ec7001a1674010802f252e03c4538801100a604fc23d81e303de01aa005cab3115d001e008800b09d2028c94b80068017000c20685470a7e003494b8ec71d921c9c31f859d11aa031c4b740078a86) (q (ReplayFast.packedGroup 2 0x2804328803913f9002e294809e800b007c0058005001a14bc04f400d93f205d40454005801602d4190809f0cfa004406a8493006e016471c8fd922020d840168831011a049c08980048017088404f80e3001300ec001c003000f01c404f4003803e017c00380030169001e0048031037604d404980030d86) (ReplayFast.packedGroup 1 0x801f0012019a000c09f0002000c00b4001800a03c4008800b013e000402c85d1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29691 : (runProg 6 (evenMask 217) (s29691,get4 s29691 0) p29691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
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
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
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
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h31 h32 h47 h64 h78 h79 h91 h96 h106 h112 h114 h115 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1030 53),(R (R Z4880 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1888 53),Z6266,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2859,Z7434,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z174 68),Z4127,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1184 32),(R (R Z5298 u114 114) u115 115),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2071 112),(R Z6578 u31 31),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3037 121),Z7746,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4575 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1384 91),Z5724,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2344 u111 111),Z6913,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3339⟩,⟨⟨(R u15 Z716 15),(R (R Z4780 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1620 32),Z5982,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2713 u114 114) u115 115),(R Z7137 u31 31),(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3907,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z4902 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1942,Z6342,Z1942,Z1942⟩,⟨(R u57 Z2914 57),Z7466,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4214 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1232 u96 96),(R Z5379 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2149,Z6674,Z2149,Z2149⟩,Z3088⟩,⟨⟨Z464,(R Z4631 u115 115),Z464,Z464⟩,⟨(R u91 Z1424 91),(R Z5758 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2413 47),Z6947,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3413⟩,⟨⟨Z859,(R (R Z4814 u14 14) u78 78),Z859,Z859⟩,⟨Z1718,Z6054,Z1718,Z1718⟩,⟨(R u53 Z2735 53),Z7197,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4008 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,Z5147,Z1117,Z1117⟩,⟨Z1977,Z6418,Z1977,Z1977⟩,⟨(R u121 Z2938 121),Z7641,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z323,Z4410,Z323,Z323⟩,⟨(R u121 Z1280 121),(R Z5663 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z6764,Z2223,Z2223⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z557 4),(R Z4696 u115 115),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R Z5791 u115 115),Z1495,Z1495⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7010,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3498⟩,⟨⟨Z917,(R (R (R Z4844 u14 14) u78 78) u115 115),Z917,Z917⟩,⟨Z1796,Z6118,Z1796,Z1796⟩,⟨(R u53 Z2754 53),Z7283,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4034 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1152,Z5247,Z1152,Z1152⟩,⟨(R Z2029 u111 111),Z6502,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2955 57),Z7678,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4520,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1334,(R Z5697 u114 114),Z1334,Z1334⟩,⟨Z2266,Z6863,Z2266,Z2266⟩,Z3211⟩,⟨⟨Z595,(R (R Z4760 u14 14) u78 78),Z595,Z595⟩,⟨Z1531,(R Z5827 u114 114),Z1531,Z1531⟩,⟨Z2635,Z7083,Z2635,Z2635⟩,Z3581⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z6194,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z7349,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4890 u14 14) u78 78) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z6286,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),Z7440,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4154,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1191 32),(R Z5303 u115 115),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,Z6602,Z2083,Z2083⟩,⟨Z3060,Z7759,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z421 65),(R Z4586 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1389 91),Z5731,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6922,Z2348,Z2348⟩,Z3353⟩,⟨⟨(R (R u15 Z726 15) u31 31),(R (R Z4785 u14 14) u78 78),(R (R u15 Z726 15) u31 31),(R (R u15 Z726 15) u31 31)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5998,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2717 u115 115),Z7173,(R Z2717 u115 115),(R Z2717 u115 115)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3984 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1097,Z5064,Z1097,Z1097⟩,⟨Z1954,Z6362,Z1954,Z1954⟩,⟨(R u57 Z2921 57),Z7502,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z264,Z4242,Z264,Z264⟩,⟨(R u57 Z1242 57),(R Z5404 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,(R Z6722 u31 31),Z2157,Z2157⟩,Z3092⟩,⟨⟨(R Z490 u106 106),Z4642,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1446 u96 96),(R Z5766 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6971,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3420⟩,⟨⟨Z885,(R (R Z4818 u14 14) u78 78),Z885,Z885⟩,⟨Z1735,(R Z6066 u31 31),Z1735,Z1735⟩,⟨(R u117 Z2740 117),Z7228,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4014 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R Z5182 u114 114),Z1122,Z1122⟩,⟨(R u47 Z1995 47),Z6430,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2943 121),Z7646,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4474 u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1302,(R Z5668 u106 106),Z1302,Z1302⟩,⟨Z2235,Z6787,Z2235,Z2235⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z564 4),Z4714,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,Z5795,Z1499,Z1499⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7038,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3506⟩,⟨⟨(R Z942 u27 27),(R (R Z4848 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1815 u115 115),(R Z6134 u31 31),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2758 53),Z7301,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4040 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,(R Z5262 u114 114),Z1160,Z1160⟩,⟨(R Z2051 u48 48),Z6514,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2979 121),Z7693,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4546,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R Z5701 u115 115),Z1338,Z1338⟩,⟨(R u112 Z2274 112),Z6886,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3263 u111 111)⟩,⟨⟨Z645,(R (R Z4765 u14 14) u78 78),Z645,Z645⟩,⟨(R (R Z1547 u78 78) u96 96),Z5834,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2668,(R Z7109 u31 31),Z2668,Z2668⟩,Z3591⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6210,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z7364 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z4894 u14 14) u78 78) u115 115),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6306,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2894 128),Z7448,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4174,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1202 32),Z5309,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),Z6622,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),Z7803,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4604 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R Z5742 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2365,Z6934,Z2365,Z2365⟩,Z3372⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4790 u14 14) u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1680,Z6014,Z1680,Z1680⟩,⟨(R u53 Z2723 53),Z7182,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3993 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,Z5076,Z1102,Z1102⟩,⟨Z1966,Z6377,Z1966,Z1966⟩,⟨(R u57 Z2929 57),Z7546,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4274 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5554 u115 115),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2162,Z6748,Z2162,Z2162⟩,(R u128 Z3097 128)⟩,⟨⟨(R Z517 u27 27),(R (R Z4676 u114 114) u115 115),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1470 u31 31),(R (R Z5777 u106 106) u114 114),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6982,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3427⟩,⟨⟨Z892,(R (R Z4823 u14 14) u78 78),Z892,Z892⟩,⟨(R (R Z1763 u106 106) u114 114),Z6078,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2745 117),Z7252,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4018 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,Z5191,Z1126,Z1126⟩,⟨Z2013,Z6454,Z2013,Z2013⟩,⟨(R u57 Z2947 57),(R Z7655 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4494 u115 115),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R Z5675 u115 115),Z1313,Z1313⟩,⟨Z2239,Z6818,Z2239,Z2239⟩,Z3183⟩,⟨⟨(R u68 Z580 68),Z4730,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1504 32),(R Z5806 u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7053,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3536⟩,⟨⟨(R Z966 u115 115),(R (R (R Z4853 u14 14) u78 78) u114 114),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u4 Z1825 4),Z6146,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),Z7328,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4044 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1172,(R Z5275 u106 106),Z1172,Z1172⟩,⟨(R Z2056 u48 48),Z6542,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3001 57),Z7707,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4556 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1369 91),(R Z5713 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2292 u106 106),Z6901,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 Z3301 128)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4770 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5861 u114 114),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2674,Z7120,Z2674,Z2674⟩,Z3613⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4871 u14 14) u78 78) u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z6234,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),Z7401,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R (R Z4898 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6322,Z1931,Z1931⟩,⟨(R u128 Z2903 128),(R Z7456 u31 31),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z218 65),Z4198,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1224,(R Z5363 u106 106),Z1224,Z1224⟩,⟨(R Z2131 u106 106),Z6646,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z3083 128),Z7819,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z440,(R Z4626 u114 114),Z440,Z440⟩,⟨(R u32 Z1413 32),(R Z5753 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2382,Z6940,Z2382,Z2382⟩,Z3378⟩,⟨⟨(R u1 Z825 1),(R (R Z4795 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z6038,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z7191,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4002 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,Z5107,Z1110,Z1110⟩,⟨Z1973,Z6394,Z1973,Z1973⟩,⟨(R u121 Z2933 121),(R Z7634 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4390,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5654,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,Z6757,Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z546,(R Z4686 u114 114),Z546,Z546⟩,⟨Z1479,(R Z5783 u106 106),Z1479,Z1479⟩,⟨(R u112 Z2493 112),(R Z7004 u31 31),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3489⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4839 u14 14) u78 78) u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1787,Z6102,Z1787,Z1787⟩,⟨(R u117 Z2750 117),(R Z7260 u31 31),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4030 u14 14) u78 78) u115 115),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,Z5207,Z1130,Z1130⟩,⟨(R Z2025 u111 111),Z6474,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2951 57),Z7663,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4506,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,Z5686,Z1328,Z1328⟩,⟨Z2245,Z6825,Z2245,Z2245⟩,(R u128 Z3198 128)⟩,⟨⟨(R u68 Z587 68),(R (R Z4756 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),Z5811,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2582,Z7072,Z2582,Z2582⟩,Z3563⟩,⟨⟨(R u4 Z978 4),(R (R Z4857 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6170,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),Z7337,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4048 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,(R Z5287 u115 115),Z1178,Z1178⟩,⟨(R u112 Z2064 112),Z6554,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3013 57),(R Z7735 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,(R (R Z4570 u106 106) u115 115),Z387,Z387⟩,⟨(R u91 Z1374 91),(R Z5720 u115 115),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2326,Z6907,Z2326,Z2326⟩,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z4775 u14 14) u78 78),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u91 Z1597 91),Z5966,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2681,Z7129,Z2681,Z2681⟩,Z3617⟩,⟨⟨(R u68 Z1015 68),(R (R Z4875 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z6250,Z1871,Z1871⟩,⟨(R u117 Z2846 117),Z7424,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u53 Z1032 53),(R (R Z4881 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z6270,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2878,(R Z7435 u31 31),Z2878,Z2878⟩⟩,⟨⟨Z175,Z4133,Z175,Z175⟩,⟨Z1186,(R Z5299 u114 114),Z1186,Z1186⟩,⟨Z2072,(R Z6582 u31 31),Z2072,Z2072⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7749,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4578 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1385 91),(R Z5727 u115 115),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2345 u111 111),Z6915,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3341⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z4781 u14 14) u78 78),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 Z1623 32),Z5986,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2714 u114 114) u115 115),(R Z7143 u31 31),(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3977 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1081,(R (R Z4903 u14 14) u78 78),Z1081,Z1081⟩,⟨Z1945,Z6350,Z1945,Z1945⟩,⟨(R u57 Z2917 57),Z7475,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4230 u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1233 u96 96),(R Z5381 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2151,Z6682,Z2151,Z2151⟩,(R u128 Z3089 128)⟩,⟨⟨(R Z466 u14 14),Z4636,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1429 91),(R Z5759 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6949,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3415⟩,⟨⟨Z864,(R (R Z4815 u14 14) u78 78),Z864,Z864⟩,⟨Z1720,Z6058,Z1720,Z1720⟩,⟨(R u53 Z2736 53),Z7198,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,Z5164,Z1119,Z1119⟩,⟨(R u47 Z1982 47),Z6422,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2939 121),(R Z7643 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4418,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,(R Z5664 u106 106),Z1288,Z1288⟩,⟨Z2224,Z6783,Z2224,Z2224⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z560 4),(R Z4698 u115 115),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,Z5792,Z1496,Z1496⟩,⟨(R u112 Z2498 112),Z7017,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3500⟩,⟨⟨(R Z938 u27 27),(R (R Z4845 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z6122,Z1802,Z1802⟩,⟨(R u53 Z2755 53),Z7295,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4036 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1153 u31 31),(R Z5252 u114 114),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u57 Z2956 57),Z7683,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4522,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R Z5698 u115 115),Z1335,Z1335⟩,⟨(R Z2267 u48 48),Z6879,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z599,(R (R (R Z4762 u14 14) u78 78) u114 114),Z599,Z599⟩,⟨Z1533,(R Z5828 u115 115),Z1533,Z1533⟩,⟨Z2639,Z7087,Z2639,Z2639⟩,Z3585⟩,⟨⟨(R u4 Z987 4),(R (R (R (R Z4863 u14 14) u78 78) u106 106) u115 115),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z6200 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),(R Z7353 u31 31),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z4891 u14 14) u78 78) u114 114),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1909 117),Z6294,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2885 u64 64),(R Z7444 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4158,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1196 32),(R Z5304 u115 115),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2086 57),Z6606,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3061,Z7764,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z422 65),(R Z4588 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1390 91),(R (R Z5738 u114 114) u115 115),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2353,(R Z6923 u31 31),Z2353,Z2353⟩,Z3355⟩,⟨⟨Z758,(R (R Z4787 u14 14) u78 78),Z758,Z758⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6002,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R Z2718 u114 114),Z7176,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3985 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z5065,Z1098,Z1098⟩,⟨Z1961,(R Z6366 u31 31),Z1961,Z1961⟩,⟨(R u57 Z2922 57),Z7506,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z270,Z4246,Z270,Z270⟩,⟨(R u57 Z1253 57),Z5416,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2159,Z6725,Z2159,Z2159⟩,Z3094⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4646,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1447,(R (R (R Z5774 u106 106) u114 114) u115 115),Z1447,Z1447⟩,⟨(R u47 Z2418 47),Z6972,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3422⟩,⟨⟨Z887,(R (R (R Z4820 u14 14) u78 78) u114 114),Z887,Z887⟩,⟨Z1738,Z6070,Z1738,Z1738⟩,⟨(R u117 Z2741 117),(R Z7229 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4015 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R Z5186 u115 115),Z1123,Z1123⟩,⟨Z2000,Z6434,Z2000,Z2000⟩,⟨(R u121 Z2944 121),Z7647,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4480,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1305,(R Z5669 u106 106),Z1305,Z1305⟩,⟨(R Z2236 u111 111),Z6789,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z566 4),Z4720,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,(R (R Z5802 u114 114) u115 115),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7044 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3527⟩,⟨⟨(R u91 Z945 91),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1817 u115 115),Z6138,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2759 53),Z7302,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4041 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z5263 u115 115),Z1161,Z1161⟩,⟨(R Z2052 u48 48),Z6518,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2998 u106 106) u114 114),Z7695,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z371 68),Z4551,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,Z5702,Z1339,Z1339⟩,⟨Z2276,Z6891,Z2276,Z2276⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4766 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1548 u96 96),Z5836,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2671,Z7112,Z2671,Z2671⟩,Z3593⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z6214,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R Z7365 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z4895 u14 14) u78 78) u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z6310,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 Z2899 128),Z7449,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z212 65),Z4178,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z6630,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),Z7806,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4608,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R Z5743 u115 115),Z1394,Z1394⟩,⟨(R (R Z2370 u14 14) u48 48),Z6935,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3373⟩,⟨⟨(R u1 Z814 1),(R (R Z4791 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6022,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z7184,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3994 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R Z5083 u115 115),Z1105,Z1105⟩,⟨Z1968,Z6378,Z1968,Z1968⟩,⟨(R u121 Z2930 121),Z7568,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4282,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),(R Z5560 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6749,Z2189,Z2189⟩,Z3098⟩,⟨⟨Z523,(R Z4678 u114 114),Z523,Z523⟩,⟨(R Z1471 u31 31),(R (R Z5779 u106 106) u115 115),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R u47 Z2422 47) u48 48),(R Z6983 u31 31),(R (R u47 Z2422 47) u48 48),(R (R u47 Z2422 47) u48 48)⟩,Z3430⟩,⟨⟨Z895,(R (R Z4824 u14 14) u78 78),Z895,Z895⟩,⟨(R (R Z1764 u106 106) u114 114),Z6082,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2747 117),Z7253,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4020 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,Z5194,Z1127,Z1127⟩,⟨Z2016,Z6456,Z2016,Z2016⟩,⟨(R u57 Z2948 57),(R Z7656 u31 31),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4496 u115 115),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,Z5678,Z1316,Z1316⟩,⟨(R Z2240 u111 111),Z6819,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u68 Z581 68),(R (R Z4751 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1505,(R Z5807 u115 115),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7059 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩,⟨⟨Z970,(R (R (R Z4854 u14 14) u78 78) u115 115),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6150,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2782 117),Z7332,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4045 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,(R Z5280 u115 115),Z1174,Z1174⟩,⟨(R u112 Z2058 112),Z6546,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3002 57),Z7708,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4558 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),(R Z5715 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2295,Z6902,Z2295,Z2295⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R Z651 u79 79),(R (R Z4772 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u91 Z1590 91),Z5954,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,Z7123,Z2677,Z2677⟩,Z3614⟩,⟨⟨(R u68 Z1010 68),(R (R Z4872 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z6238,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),(R Z7402 u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R (R Z4899 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z6326,Z1935,Z1935⟩,⟨Z2904,(R Z7457 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z219 65),Z4199,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1229 u96 96),Z5372,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2137,Z6654,Z2137,Z2137⟩,⟨(R u128 Z3084 128),Z7835,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z450,(R Z4628 u114 114),Z450,Z450⟩,⟨(R Z1418 u27 27),(R (R Z5755 u106 106) u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2388 112),Z6941,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3380⟩,⟨⟨(R u65 Z840 65),(R (R Z4796 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z6042,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),Z7192,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4004 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R Z5110 u115 115),Z1113,Z1113⟩,⟨Z1974,Z6402,Z1974,Z1974⟩,⟨(R u121 Z2934 121),Z7635,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z304,(R Z4398 u114 114),Z304,Z304⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5658 u115 115),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2207 47),Z6758,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z548 4),(R Z4688 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R Z5784 u106 106),Z1481,Z1481⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7005 u31 31),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3491⟩,⟨⟨(R Z914 u114 114),(R (R Z4840 u14 14) u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1788,Z6106,Z1788,Z1788⟩,⟨(R u117 Z2751 117),(R Z7261 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4031 u14 14) u78 78) u115 115),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,Z5227,Z1132,Z1132⟩,⟨Z2026,Z6478,Z2026,Z2026⟩,⟨(R u57 Z2952 57),Z7665,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4510,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,(R (R Z5693 u114 114) u115 115),Z1329,Z1329⟩,⟨Z2256,(R Z6839 u31 31),Z2256,Z2256⟩,(R u128 Z3199 128)⟩,⟨⟨(R u68 Z589 68),(R (R Z4757 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1513 32),Z5813,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2585,(R Z7073 u31 31),Z2585,Z2585⟩,Z3566⟩,⟨⟨(R u4 Z980 4),(R (R Z4858 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6174,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),Z7338,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4122,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5288,Z1179,Z1179⟩,⟨(R u112 Z2065 112),Z6562,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3026 121),(R Z7736 u31 31),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4572 u106 106) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),Z5721,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2328,(R Z6908 u31 31),Z2328,Z2328⟩,Z3317⟩,⟨⟨(R u15 Z710 15),(R (R Z4776 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5970,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2683,Z7132,Z2683,Z2683⟩,Z3619⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4877 u14 14) u78 78) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z6254,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),(R Z7425 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1033 53),(R (R Z4882 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1900 117),Z6274,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2880 u64 64),Z7438,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4146,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1187 32),(R Z5300 u114 114),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2076 112),(R Z6586 u31 31),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7755,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4580 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1386 91),Z5729,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2346,Z6917,Z2346,Z2346⟩,Z3351⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z4782 u14 14) u78 78),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5990,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R (R Z2715 u114 114) u115 115),Z7146,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3980 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5059,Z1088,Z1088⟩,⟨Z1948,Z6354,Z1948,Z1948⟩,⟨(R u57 Z2918 57),Z7479,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z251,(R Z4234 u115 115),Z251,Z251⟩,⟨(R Z1234 u96 96),(R Z5392 u115 115),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2153,Z6694,Z2153,Z2153⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z487 u78 78),Z4638,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1430 91),(R (R Z5762 u106 106) u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2415 47),Z6953,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3417⟩,⟨⟨Z879,(R (R (R Z4816 u14 14) u78 78) u106 106),Z879,Z879⟩,⟨Z1729,Z6062,Z1729,Z1729⟩,⟨(R u117 Z2737 117),Z7200,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,(R Z5167 u115 115),Z1120,Z1120⟩,⟨Z1984,Z6425,Z1984,Z1984⟩,⟨(R u121 Z2940 121),Z7644,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4420,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1299,(R (R Z5666 u106 106) u114 114),Z1299,Z1299⟩,⟨Z2225,(R Z6784 u31 31),Z2225,Z2225⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z561 4),(R Z4700 u115 115),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,Z5793,Z1497,Z1497⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7018,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3503⟩,⟨⟨Z940,(R (R Z4846 u14 14) u78 78),Z940,Z940⟩,⟨Z1813,Z6126,Z1813,Z1813⟩,⟨(R u53 Z2756 53),Z7297,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4037 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1154 u31 31),Z5257,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2033,Z6509,Z2033,Z2033⟩,⟨(R u121 Z2973 121),Z7691,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4524,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z5699 u115 115),Z1336,Z1336⟩,⟨(R Z2268 u48 48),Z6884,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4763 u14 14) u78 78) u115 115),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1535,(R Z5829 u115 115),Z1535,Z1535⟩,⟨Z2666,Z7107,Z2666,Z2666⟩,Z3586⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z6202,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),Z7357,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1911 117),Z6298,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u128 Z2890 128),Z7445,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4165 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),(R Z5306 u115 115),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),Z6610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3062,(R Z7770 u31 31),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z424 65),Z4592,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R Z5739 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2354,Z6927,Z2354,Z2354⟩,Z3357⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4788 u14 14) u78 78),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u53 Z2721 53),Z7178,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3986 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,Z5071,Z1100,Z1100⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨(R u57 Z2927 57),Z7508,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4258,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1254 57),(R Z5526 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2160,Z6731,Z2160,Z2160⟩,(R u128 Z3095 128)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4648,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1453,(R (R Z5775 u106 106) u114 114),Z1453,Z1453⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6973 u31 31),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3424⟩,⟨⟨Z888,(R (R (R Z4821 u14 14) u78 78) u115 115),Z888,Z888⟩,⟨(R Z1760 u106 106),Z6074,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2742 117),(R Z7248 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4016 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,Z5188,Z1124,Z1124⟩,⟨Z2007,Z6442,Z2007,Z2007⟩,⟨(R u121 Z2945 121),Z7648,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z334,(R Z4490 u114 114),Z334,Z334⟩,⟨Z1310,(R Z5670 u106 106),Z1310,Z1310⟩,⟨(R Z2237 u111 111),Z6794,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z574 68),Z4722,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1501 32),(R Z5803 u114 114),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7048,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨(R u91 Z948 91),(R (R Z4850 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z7303,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4042 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,Z5266,Z1163,Z1163⟩,⟨(R Z2054 u48 48),Z6526,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2999,(R Z7697 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z372 68),Z4552,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,Z5706,Z1340,Z1340⟩,⟨(R u112 Z2285 112),(R Z6892 u31 31),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4767 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5854 u114 114) u115 115),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2672,Z7114,Z2672,Z2672⟩,Z3594⟩,⟨⟨(R u68 Z1004 68),(R (R Z4868 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z6218,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z7366 u31 31),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z4896 u14 14) u78 78) u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z6314 u31 31),Z1924,Z1924⟩,⟨(R u128 Z2900 128),Z7451,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4182,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1212,Z5311,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3075 u64 64),Z7810,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4612,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1407 32),(R Z5746 u115 115),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2376 112),Z6936,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3375⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),Z7186,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3649⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u14 14) u78 78),Z35,Z35⟩,⟨Z1107,Z5087,Z1107,Z1107⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨(R u121 Z2931 121),(R Z7601 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z281,Z4312,Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z5561 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2194 47),(R Z6755 u31 31),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3102⟩,⟨⟨(R u91 Z535 91),(R Z4680 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1474,(R (R Z5780 u106 106) u115 115),Z1474,Z1474⟩,⟨(R u112 Z2491 112),Z6997,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3460⟩,⟨⟨Z901,(R (R Z4825 u14 14) u78 78),Z901,Z901⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R Z7257 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4025 u14 14) u78 78) u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,Z5199,Z1128,Z1128⟩,⟨Z2022,Z6462,Z2022,Z2022⟩,⟨(R u57 Z2949 57),(R Z7658 u31 31),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4502,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,(R Z5681 u114 114),Z1325,Z1325⟩,⟨(R Z2241 u111 111),Z6821,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u68 Z583 68),(R (R Z4752 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,(R Z5808 u115 115),Z1507,Z1507⟩,⟨Z2576,Z7068,Z2576,Z2576⟩,Z3550⟩,⟨⟨(R u4 Z973 4),(R (R Z4855 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6154,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2783 117),Z7333,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4046 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1175,Z5284,Z1175,Z1175⟩,⟨Z2059,Z6550,Z2059,Z2059⟩,⟨(R u57 Z3010 57),Z7723,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4566 u106 106) u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1372 91),(R Z5716 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2299 47),Z6905,(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u15 Z706 15),(R (R Z4773 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u91 Z1592 91),Z5958,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2678,Z7124,Z2678,Z2678⟩,Z3615⟩,⟨⟨(R u68 Z1012 68),(R (R Z4873 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z6242,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2835 117),Z7406,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R Z4900 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6330,Z1937,Z1937⟩,⟨(R u128 Z2905 128),Z7462,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z225,Z4206,Z225,Z225⟩,⟨(R Z1230 u96 96),(R Z5373 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2140,Z6658,Z2140,Z2140⟩,⟨(R u128 Z3085 128),Z7838,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4629 u115 115),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1422 91),(R (R Z5756 u106 106) u115 115),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6942,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3382⟩,⟨⟨(R u65 Z845 65),(R (R Z4797 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6046,Z1706,Z1706⟩,⟨(R u53 Z2731 53),(R Z7193 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4005 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨(R u121 Z2936 121),Z7637,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z311,(R Z4403 u115 115),Z311,Z311⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5659,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2217,Z6759,Z2217,Z2217⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z551 4),(R Z4690 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R Z5787 u106 106),Z1485,Z1485⟩,⟨(R u112 Z2495 112),(R Z7007 u31 31),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3493⟩,⟨⟨(R Z915 u114 114),(R (R Z4841 u14 14) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1789,Z6110,Z1789,Z1789⟩,⟨(R u117 Z2752 117),Z7268,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4032 u14 14) u78 78) u115 115),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R Z5229 u114 114),Z1135,Z1135⟩,⟨(R Z2027 u111 111),Z6486,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2953 57),Z7674,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4512,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,(R Z5694 u114 114),Z1330,Z1330⟩,⟨Z2258,Z6844,Z2258,Z2258⟩,(R u128 Z3200 128)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1515 32),Z5815,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2623,Z7077,Z2623,Z2623⟩,Z3568⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z6182,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,Z7339,Z2806,Z2806⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4125,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1181,Z5289,Z1181,Z1181⟩,⟨(R u112 Z2067 112),(R Z6570 u31 31),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3028 121),Z7743,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4573 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1376 91),Z5722,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2330,Z6911,Z2330,Z2330⟩,Z3319⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u32 Z1617 32),Z5974,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2689,Z7133,Z2689,Z2689⟩,Z3620⟩,⟨⟨Z1023,(R (R (R Z4878 u14 14) u78 78) u115 115),Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R Z6258 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2848 117),Z7428,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1036 53),(R (R (R (R Z4889 u14 14) u78 78) u114 114) u115 115),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),Z6278,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2881 u64 64),Z7439,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4150 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1190 32),(R Z5302 u114 114),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2079,(R Z6594 u31 31),Z2079,Z2079⟩,⟨Z3052,Z7757,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z418 65),(R Z4582 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1388 91),Z5730,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2347 u111 111),Z6920,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3352⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z4783 u14 14) u78 78),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5994 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R (R Z2716 u114 114) u115 115),Z7152,(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3982 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,(R Z5063 u106 106),Z1090,Z1090⟩,⟨Z1949,Z6358,Z1949,Z1949⟩,⟨(R u57 Z2920 57),Z7501,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4238,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,(R (R Z5403 u114 114) u115 115),Z1235,Z1235⟩,⟨Z2154,Z6716,Z2154,Z2154⟩,(R u128 Z3091 128)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4640,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1436,(R (R Z5763 u106 106) u115 115),Z1436,Z1436⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6965,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3418⟩,⟨⟨Z882,(R (R Z4817 u14 14) u78 78),Z882,Z882⟩,⟨Z1734,(R Z6065 u31 31),Z1734,Z1734⟩,⟨(R u117 Z2738 117),Z7220,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4013 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z5171,Z1121,Z1121⟩,⟨(R u47 Z1986 47),Z6426,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2942 121),Z7645,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z330,Z4472,Z330,Z330⟩,⟨Z1300,(R (R Z5667 u106 106) u115 115),Z1300,Z1300⟩,⟨Z2230,Z6785,Z2230,Z2230⟩,Z3158⟩,⟨⟨(R u4 Z563 4),(R Z4704 u115 115),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,Z5794,Z1498,Z1498⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7023,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3505⟩,⟨⟨(R Z941 u27 27),(R (R Z4847 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1814 u115 115),Z6130,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2757 53),(R Z7298 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4038 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,(R Z5258 u106 106),Z1158,Z1158⟩,⟨Z2046,Z6510,Z2046,Z2046⟩,⟨(R u121 Z2976 121),Z7692,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4530 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z5700 u115 115),Z1337,Z1337⟩,⟨(R u112 Z2273 112),Z6885,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u128 Z3246 128)⟩,⟨⟨Z644,(R (R Z4764 u14 14) u78 78),Z644,Z644⟩,⟨Z1544,(R Z5830 u115 115),Z1544,Z1544⟩,⟨Z2667,Z7108,Z2667,Z2667⟩,Z3589⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z6206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z7362 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),Z6302,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u128 Z2893 128),Z7447,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4166 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1200 32),Z5308,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2121 121),Z6614,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3072,Z7797,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),(R Z4600 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),(R Z5740 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z6928,Z2356,Z2356⟩,Z3359⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R Z7179 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3988 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z5074,Z1101,Z1101⟩,⟨Z1965,Z6374,Z1965,Z1965⟩,⟨(R u57 Z2928 57),Z7540,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4266,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1256 u27 27),(R Z5547 u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2161,Z6742,Z2161,Z2161⟩,(R u128 Z3096 128)⟩,⟨⟨Z493,(R (R Z4674 u114 114) u115 115),Z493,Z493⟩,⟨(R Z1469 u31 31),(R (R Z5776 u106 106) u114 114),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6976,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3425⟩,⟨⟨Z890,(R (R Z4822 u14 14) u78 78),Z890,Z890⟩,⟨(R (R Z1762 u106 106) u114 114),Z6077,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2744 117),Z7250,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4017 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z5189,Z1125,Z1125⟩,⟨Z2010,Z6450,Z2010,Z2010⟩,⟨Z2946,Z7650,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z335 4),(R Z4492 u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z5671 u106 106),Z1311,Z1311⟩,⟨(R Z2238 u111 111),Z6800,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z577 68),Z4728,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1502 32),(R Z5804 u114 114),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7049,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3534⟩,⟨⟨(R u91 Z954 91),(R (R Z4851 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1822 4),Z6145,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z7305,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4043 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,(R (R Z5271 u106 106) u114 114),Z1169,Z1169⟩,⟨(R Z2055 u48 48),Z6538,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3000 57),(R Z7703 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4554 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1368 91),(R Z5708 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2287 112),Z6895,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4768 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5856 u114 114) u115 115),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2673,Z7118,Z2673,Z2673⟩,Z3596⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z6226,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),Z7400,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z4897 u14 14) u78 78) u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z6318,Z1928,Z1928⟩,⟨(R u128 Z2902 128),(R Z7455 u31 31),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4190,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1221,(R Z5335 u115 115),Z1221,Z1221⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3078 u64 64),Z7813,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z436,Z4620,Z436,Z436⟩,⟨(R u32 Z1412 32),Z5751,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2377 112),(R Z6937 u31 31),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3376⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4794 u14 14) u78 78) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6034,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),Z7190,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4001 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,Z5103,Z1108,Z1108⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨(R u121 Z2932 121),Z7633,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4382 u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1271 121),(R (R Z5572 u114 114) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2196 47),Z6756,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z541 u79 79),(R Z4684 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1476,(R (R Z5781 u106 106) u115 115),Z1476,Z1476⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7003 u31 31),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3488⟩,⟨⟨Z911,(R (R Z4838 u14 14) u78 78),Z911,Z911⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u117 Z2749 117),(R Z7259 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z5200,Z1129,Z1129⟩,⟨(R Z2024 u111 111),Z6470,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2950 57),Z7661,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4504,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,(R Z5682 u115 115),Z1326,Z1326⟩,⟨Z2242,Z6823,Z2242,Z2242⟩,(R u128 Z3197 128)⟩,⟨⟨(R u68 Z586 68),(R (R Z4754 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,(R Z5810 u115 115),Z1509,Z1509⟩,⟨Z2581,Z7071,Z2581,Z2581⟩,Z3559⟩,⟨⟨(R u4 Z976 4),(R (R Z4856 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6162,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),(R Z7334 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4047 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,(R Z5286 u114 114),Z1177,Z1177⟩,⟨(R u112 Z2061 112),Z6553,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3011 57),(R Z7733 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z384,(R (R Z4568 u106 106) u114 114),Z384,Z384⟩,⟨(R u91 Z1373 91),(R Z5719 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2320,Z6906,Z2320,Z2320⟩,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1594,Z5962,Z1594,Z1594⟩,⟨Z2680,(R Z7128 u31 31),Z2680,Z2680⟩,Z3616⟩,⟨⟨(R u68 Z1013 68),(R (R Z4874 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z6246,Z1865,Z1865⟩,⟨(R u117 Z2836 117),Z7407,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3894 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R (R Z4901 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6334,Z1939,Z1939⟩,⟨Z2908,Z7464,Z2908,Z2908⟩⟩,⟨⟨Z228,Z4210,Z228,Z228⟩,⟨Z1231,(R Z5378 u106 106),Z1231,Z1231⟩,⟨Z2147,Z6666,Z2147,Z2147⟩,Z3086⟩,⟨⟨(R Z462 u14 14),(R Z4630 u115 115),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1423 91),(R Z5757 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2412 47),Z6944,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3412⟩,⟨⟨(R u65 Z849 65),(R (R Z4798 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R u53 Z2732 53),Z7196,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4006 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,Z5137,Z1116,Z1116⟩,⟨Z1976,(R Z6414 u31 31),Z1976,Z1976⟩,⟨(R u121 Z2937 121),Z7639,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z317,Z4406,Z317,Z317⟩,⟨(R u121 Z1279 121),Z5660,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6760,Z2219,Z2219⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z555 4),(R Z4692 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,(R Z5788 u106 106),Z1487,Z1487⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7009,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3495⟩,⟨⟨(R Z916 u114 114),(R (R (R Z4843 u14 14) u78 78) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1790,Z6114,Z1790,Z1790⟩,⟨Z2753,Z7279,Z2753,Z2753⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4033 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1151 u31 31),(R Z5230 u115 115),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2028 u111 111),Z6494,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2954 57),Z7676,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4514 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1331,(R Z5695 u114 114),Z1331,Z1331⟩,⟨(R Z2264 u48 48),Z6846,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3209⟩,⟨⟨(R u68 Z592 68),(R (R Z4759 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,(R (R Z5823 u114 114) u115 115),Z1518,Z1518⟩,⟨Z2634,Z7078,Z2634,Z2634⟩,Z3570⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z6186,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),(R Z7344 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4126,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨(R u112 Z2070 112),(R Z6577 u31 31),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7744,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4574 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1377 91),Z5723,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2342 u111 111),Z6912,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3331⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R (R Z4779 u14 14) u78 78) u115 115),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u32 Z1618 32),Z5978,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2690,Z7135,Z2690,Z2690⟩,Z3627⟩,⟨⟨(R u53 Z1027 53),(R (R Z4879 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z6262,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2857 u115 115),Z7429,(R Z2857 u115 115),(R Z2857 u115 115)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29691 ok29691)
