import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s16028 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144037459110920246) (lf 155659) (lf 155659)) (lf 1450129) (lf 136904835915977) (lf 123154228576310)) (node (node (lf 42334217805837) (lf 82472767504396) (lf 42334217805837) (lf 42334217805837)) (lf 12416589985) (lf 1666396741098422322) (lf 1134993975837704220)) (node (node (lf 12416393367) (lf 118757591285786) (lf 12416393367) (lf 12416393367)) (lf 14027432133) (lf 3162391) (lf 1144040757645852700)) (node (lf 11342749859) (lf 66526963769431) (lf 3539325) (lf 1117010363385823276))) (node (node (node (lf 1597603) (lf 8486430117691059191866) (lf 1597603) (lf 1597603)) (lf 101167016476820) (lf 1941675) (lf 1035930177802911802)) (node (node (lf 7600770206283894702214) (lf 5903633721598635327502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15369543875) (lf 7986798679) (lf 1008901980485435420)) (node (node (lf 102265185853586) (lf 108863462883376) (lf 102265185853586) (lf 102265185853586)) (lf 1712209) (lf 3350935) (lf 927828389891850270)) (node (lf 11342766245) (lf 136904298930377) (lf 117656804573212) (lf 1135002771930923054))) (node (node (node (lf 1630343) (lf 9150620990736868098106) (lf 1630343) (lf 1630343)) (lf 16711622825) (lf 1957999) (lf 1026933973664432206)) (node (node (lf 11879587985) (lf 87970862596116) (lf 11879587985) (lf 11879587985)) (lf 8486430125394151096454) (lf 136905775456473) (lf 918836583665713180)) (node (node (lf 2214846491) (lf 1769560) (lf 2214846491) (lf 2214846491)) (lf 1761491) (lf 3539291) (lf 9371873817837565493278)) (node (lf 12550791339) (lf 193520556703776) (lf 1144001175697211422) (lf 9150548926545760272430))) (node (node (node (lf 1646745) (lf 9372062995410194464846) (lf 1646745) (lf 1646745)) (lf 1548475) (lf 16040714415) (lf 1135032459349426276)) (node (node (lf 84022336846697872777953286) (lf 91269531746326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 15638143177) (lf 17114775790) (lf 1117005965339246620)) (node (lf 87421510402190) (lf 12618104419557713788950) (lf 3424627) (lf 126450682740780)) (node (lf 131403519221927) (lf 135805324288167) (lf 837765197128482862) (lf 963882476215304246)))) (node (node (node (node (lf 1138821) (lf 1144039658134208566) (lf 1138821) (lf 1138821)) (lf 1466531) (lf 15638241449) (lf 125351036895239)) (node (node (lf 112159649513604) (lf 87970325725196) (lf 112159649513604) (lf 112159649513604)) (lf 12617908384) (lf 16510501042) (lf 102258474057756)) (node (node (lf 14563877013) (lf 1310752) (lf 14563877013) (lf 14563877013)) (lf 8707800064226900869260) (lf 3178785) (lf 783713199668428830)) (node (lf 88858040197222780681601030) (lf 15101272279) (lf 3441023) (lf 1144037459110920236))) (node (node (node (lf 565253) (lf 8265105217603160948794) (lf 565253) (lf 565253)) (lf 3825655847) (lf 130857723052202) (lf 1135009369739460666)) (node (node (lf 3288473615) (lf 84671925010446) (lf 3288473615) (lf 3288473615)) (lf 1630279) (lf 16712130791) (lf 1135002771930857500)) (node (node (lf 18143888236557) (lf 127555160834096) (lf 18143888236557) (lf 18143888236557)) (lf 14027448521) (lf 3211591) (lf 1144001175226859550)) (node (lf 11879653541) (lf 23220338714) (lf 138547391594524) (lf 7896044228741662457902))) (node (node (node (lf 1187975) (lf 9372062984415078187066) (lf 1187975) (lf 1187975)) (lf 11584825526706189451290) (lf 8523735119) (lf 1144027563976278094)) (node (node (lf 1543675923) (lf 101165002326036) (lf 1543675923) (lf 1543675923)) (lf 4899528773) (lf 136905708339384) (lf 1026922976333217820)) (node (lf 17044242358287) (lf 14430134419) (lf 3490145) (lf 95661135872044)) (node (lf 33538393350181) (lf 123709622460577) (lf 9060139052) (lf 9371954891426951331886))) (node (node (node (lf 2885787659) (lf 9371972927815693402198) (lf 2885787659) (lf 2885787659)) (lf 3959873567) (lf 15638077617) (lf 1144050653720461432)) (node (node (lf 711652314142883974) (lf 101165136543766) (lf 711652314142883974) (lf 711652314142883974)) (lf 13893214411) (lf 17114775790) (lf 1026938369496236060)) (node (lf 10805829785) (lf 135804250415303) (lf 3408249) (lf 918836583665713196)) (node (lf 1071953480082866342) (lf 1071984270166769830) (lf 1035923580733145134) (lf 963883575726948406)))) (node (node (node (node (lf 1138823) (lf 7896125300132025040954) (lf 1138823) (lf 1138823)) (lf 12685090995) (lf 909421) (lf 138547525812278)) (node (node (lf 96216999387275) (lf 101164465455116) (lf 96216999387275) (lf 96216999387275)) (lf 13356277955) (lf 2023543) (lf 123151745122332)) (node (node (lf 7969822190145161576596) (lf 96768163708966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12322920481182758551566) (lf 3178801) (lf 1144001175226777630)) (node (lf 8486285992611741450374) (lf 136904298930391) (lf 8925839388) (lf 1144052852273938476))) (node (node (node (lf 1613957) (lf 9371909862027747311674) (lf 1613957) (lf 1613957)) (lf 3691307031) (lf 8389501005) (lf 1008918475643289676)) (node (node (lf 5436219409) (lf 96766553096206) (lf 5436219409) (lf 5436219409)) (lf 118211393167559) (lf 16577781975) (lf 113254932594716)) (node (node (lf 33537051025421) (lf 127555697705016) (lf 33537051025421) (lf 33537051025421)) (lf 15101206733) (lf 3359063) (lf 8264979101420431556638)) (node (lf 15637815465) (lf 2072801) (lf 783713205641134110) (lf 9150422825756193669166))) (node (node (node (lf 1187973) (lf 9371909871923351961676) (lf 1187973) (lf 1187973)) (lf 103366643761306) (lf 2089199) (lf 1135024762768031830)) (node (node (lf 10403111059) (lf 114359142055956) (lf 10403111059) (lf 10403111059)) (lf 14027399367) (lf 208915598835820) (lf 1144016568389681180)) (node (lf 88521357615255) (lf 1777861) (lf 3359079) (lf 1116988373152940076)) (node (lf 1433647) (lf 129757943210180) (lf 117656670355500) (lf 927843783054671926))) (node (node (node (lf 11476770955) (lf 9371972933313251541088) (lf 11476770955) (lf 11476770955)) (lf 8523309087) (lf 130857723101360) (lf 86865042718748)) (node (node (lf 1677910037) (lf 118757322850326) (lf 1677910037) (lf 1677910037)) (lf 13893197963) (lf 3383707) (lf 1144031961552699420)) (node (lf 15100813465) (lf 135804116066455) (lf 3187075) (lf 1026922976333217836)) (node (lf 1071952929991475342) (lf 66527500755045) (lf 1135002772669693998) (lf 1144027563506122806)))) (node (node (node (node (lf 1335435) (lf 9298077849736501100602) (lf 1335435) (lf 1335435)) (lf 12685090965) (lf 614443) (lf 963872583764852794)) (node (node (lf 96217938911371) (lf 1146892) (lf 96217938911371) (lf 96217938911371)) (lf 55530505150531) (lf 8121147447) (lf 95661135872028)) (node (node (lf 3959676955) (lf 108862791794726) (lf 3959676955) (lf 3959676955)) (lf 8781587041621250719886) (lf 3309881) (lf 9150368773764572102686)) (node (lf 3288670247) (lf 16711950553) (lf 112159112134684) (lf 1008901980485500974))) (node (node (node (lf 581639) (lf 9371954898024021098554) (lf 581639) (lf 581639)) (lf 1515689) (lf 2072813) (lf 1144026464464650316)) (node (node (lf 14026940559) (lf 107761669537806) (lf 14026940559) (lf 14026940559)) (lf 127007486173379) (lf 13872496543863466164312) (lf 126450682740764)) (node (node (lf 33537050976269) (lf 114362363281476) (lf 33537050976269) (lf 33537050976269)) (lf 8265082710607389065360) (lf 3391835) (lf 9297996769550045495326)) (node (lf 3020251171) (lf 53332287299617) (lf 1026907585385365534) (lf 9150503890549486485550))) (node (node (node (lf 1253521) (lf 9150548944137946316878) (lf 1253521) (lf 1253521)) (lf 33539064438813) (lf 16040911055) (lf 1035951068658057312)) (node (node (lf 14161240211) (lf 87970996813846) (lf 14161240211) (lf 14161240211)) (lf 14564270277) (lf 1711436585663037500) (lf 1135019264605519900)) (node (lf 720663361889681550) (lf 118761350267028) (lf 3506539) (lf 113254932594732)) (node (lf 3154436111) (lf 57731273252903) (lf 139646903238700) (lf 1035930175722176566))) (node (node (node (lf 13624270987) (lf 9372081021903331885156) (lf 13624270987) (lf 13624270987)) (lf 8523210783) (lf 958547) (lf 963857187447488540)) (node (node (lf 3825475609) (lf 91269800181786) (lf 3825475609) (lf 3825475609)) (lf 12249124497688531386380) (lf 3195149) (lf 1117018059967332380)) (node (lf 11476967587) (lf 9076770979996205891734) (lf 3416479) (lf 1144026463994478636)) (node (lf 11879702673) (lf 128108608659657) (lf 102263641554998) (lf 1144031961552699446))))) (node (node (node (node (node (lf 286731) (lf 1035953265466703926) (lf 286731) (lf 286731)) (lf 1466419) (lf 136904835915945) (lf 123154362794038)) (node (node (lf 80999653353768227677749252) (lf 82472767504396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 103366442483872) (lf 2023635) (lf 1144001175226662940)) (node (node (lf 14563877015) (lf 1261594) (lf 14563877015) (lf 14563877015)) (lf 14027432077) (lf 3227927) (lf 1135043453861691420)) (node (lf 15369314469) (lf 66526426882073) (lf 3359103) (lf 1144031961552699436))) (node (node (node (lf 7158066364012550996100) (lf 9150512904345811009594) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103366039732372) (lf 1958091) (lf 1035930177937129530)) (node (node (lf 7600842263877932630150) (lf 82472901722126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 125907840344261) (lf 7986798647) (lf 1026916379263352860)) (node (node (lf 102265185853578) (lf 114361021104176) (lf 102265185853578) (lf 102265185853578)) (lf 53331750412365) (lf 3547567) (lf 1008893184392478750)) (node (lf 11879653543) (lf 136904298930329) (lf 125353251864604) (lf 1144009971319881774))) (node (node (node (lf 335877) (lf 9298194943326812946490) (lf 335877) (lf 335877)) (lf 16711622809) (lf 8523735143) (lf 1035941172919189582)) (node (node (lf 14027071633) (lf 87970862596116) (lf 14027071633) (lf 14027071633)) (lf 8486466154191170060422) (lf 136905775325369) (lf 927843783054671900)) (node (node (lf 18144022421519) (lf 1900648) (lf 18144022421519) (lf 18144022421519)) (lf 1728707) (lf 3318163) (lf 9371954882630858309662)) (node (lf 11745452171) (lf 15101272273) (lf 1144001175831429150) (lf 9371909855430677545006))) (node (node (node (lf 1646761) (lf 9372081009808703979598) (lf 1646761) (lf 1646761)) (lf 16980091067) (lf 16040927409) (lf 1144039658604183652)) (node (node (lf 84023517546408279848181766) (lf 96767089967126) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 5302231115) (lf 17114775790) (lf 1135020364117164060)) (node (lf 1318945) (lf 103367511405016791359471638) (lf 3506547) (lf 136347495350316)) (node (lf 131403519221903) (lf 128108608413863) (lf 837765197262700590) (lf 1026932871938015286)))) (node (node (node (node (lf 1204357) (lf 1144050653250650166) (lf 1204357) (lf 1204357)) (lf 1466515) (lf 16712016073) (lf 126452763508790)) (node (node (lf 112159850864772) (lf 87970325725196) (lf 112159850864772) (lf 112159850864772)) (lf 12349472928) (lf 8389599349) (lf 112155286667292)) (node (node (lf 12416458905) (lf 8560036937906308562980) (lf 12416458905) (lf 12416458905)) (lf 1695823) (lf 3227943) (lf 86865042833438)) (node (lf 127005338443943) (lf 14564384969) (lf 3473791) (lf 1144039658134208556))) (node (node (node (lf 1155205) (lf 8486466146488078221370) (lf 1155205) (lf 1155205)) (lf 3825655831) (lf 8389501029) (lf 1144016568860000314)) (node (node (lf 2214731789) (lf 87970459942926) (lf 2214731789) (lf 2214731789)) (lf 56630687948871) (lf 16712130775) (lf 1144009971319816220)) (node (node (lf 33537319477275) (lf 108863999754296) (lf 33537319477275) (lf 33537319477275)) (lf 15101206735) (lf 3375437) (lf 7527109338470707314718)) (node (lf 12416524453) (lf 23220273178) (lf 138547525812252) (lf 8264979110216524578862))) (node (node (node (lf 1253511) (lf 9372080998813587701818) (lf 1253511) (lf 1253511)) (lf 103916399648923) (lf 8523735087) (lf 1008923973201428566)) (node (node (lf 1812127763) (lf 103364025614356) (lf 1812127763) (lf 1812127763)) (lf 5436416071) (lf 136905708208312) (lf 1035930175722176540)) (node (lf 2080595991) (lf 1777875) (lf 3514795) (lf 837765192095219756)) (node (lf 26941055082509) (lf 123709555343520) (lf 102263507337260) (lf 9372062977818008420398))) (node (node (node (lf 1812062219) (lf 9298276023513268551766) (lf 1812062219) (lf 1812062219)) (lf 8523309111) (lf 130857723298000) (lf 1144052852743716988)) (node (node (lf 963853893275631750) (lf 103364159832086) (lf 963853893275631750) (lf 963853893275631750)) (lf 13758980291) (lf 3227907) (lf 1035945568885194780)) (node (lf 123705863954585) (lf 119311441649815) (lf 3424633) (lf 927843783054671916)) (node (lf 8781442908838841073806) (lf 1108013067185733798) (lf 1116988374025961518) (lf 1008919572671742006)))) (node (node (node (node (lf 1204359) (lf 8412634134196832010298) (lf 1204359) (lf 1204359)) (lf 12685041829) (lf 893003) (lf 139646903238710)) (node (node (lf 96217938927759) (lf 103363488743436) (lf 96217938927759) (lf 96217938927759)) (lf 13624729795) (lf 8523817079) (lf 136347495268380)) (node (node (lf 1269787) (lf 6936804525309719674918) (lf 1269787) (lf 1269787)) (lf 114912858267791) (lf 3244337) (lf 6862972508620426952734)) (node (lf 1035920284480454790) (lf 123709622509721) (lf 8925921308) (lf 837765192095285294))) (node (node (node (lf 122887) (lf 8486511182484352008250) (lf 122887) (lf 122887)) (lf 1515577) (lf 8389500973) (lf 1026932874152804428)) (node (node (lf 9731956877) (lf 101164599672846) (lf 9731956877) (lf 9731956877)) (lf 127007486189767) (lf 1144050661371723990) (lf 117653515976732)) (node (node (lf 18143888187405) (lf 1507384) (lf 18143888187405) (lf 18143888187405)) (lf 14027432081) (lf 3424599) (lf 8412553054010376405022)) (node (lf 15637881001) (lf 2072781) (lf 86870478733342) (lf 9297996778346138517550))) (node (node (node (lf 1253509) (lf 9150593979034708475980) (lf 1253509) (lf 1253509)) (lf 846779546229620890) (lf 1958095) (lf 1144031962022789206)) (node (node (lf 12013723795) (lf 118757188632596) (lf 12013723795) (lf 12013723795)) (lf 14564270279) (lf 1711436585663037500) (lf 927853678659469340)) (node (lf 88521357615247) (lf 1777813) (lf 3457383) (lf 1144009971319816236)) (node (lf 3288719399) (lf 129757943210148) (lf 125353251864620) (lf 963872580610506806))) (node (node (node (lf 13624254603) (lf 9298276029010826690656) (lf 13624254603) (lf 13624254603)) (lf 3691372575) (lf 130857454665904) (lf 837756396002066460)) (node (node (lf 2214797335) (lf 1228822) (lf 2214797335) (lf 2214797335)) (lf 927853687049044106) (lf 3227913) (lf 1117015860944044060)) (node (lf 15100813457) (lf 1108004270019068102) (lf 3219847) (lf 1035930175722176556)) (node (lf 1369121227842846736) (lf 66527500738601) (lf 1144009971790233646) (lf 1008923970718318646)))) (node (node (node (node (lf 1597579) (lf 9371864826031473524794) (lf 1597579) (lf 1597579)) (lf 12416491669) (lf 1630363545496010794) (lf 1008908580038639674)) (node (node (lf 113810124955787) (lf 127552744914956) (lf 113810124955787) (lf 113810124955787)) (lf 11953832472922519257092) (lf 8523800679) (lf 837765192095219740)) (node (node (lf 102815008776339) (lf 1359910) (lf 102815008776339) (lf 102815008776339)) (lf 1071971074416656526) (lf 3359035) (lf 9297942726354516951070)) (node (lf 3825606697) (lf 15101272217) (lf 113258623778844) (lf 1026916379263418414))) (node (node (node (lf 1171591) (lf 8486529196882861523002) (lf 1171591) (lf 1171591)) (lf 1515673) (lf 1941709) (lf 963883578881130574)) (node (node (lf 10805715085) (lf 1163278) (lf 10805715085) (lf 10805715085)) (lf 127008023044291) (lf 13872496543863466164280) (lf 136347495350300)) (node (node (lf 1302559) (lf 1605700) (lf 1302559) (lf 1302559)) (lf 1728595) (lf 3440987) (lf 9371783745845017919518)) (node (lf 3959791659) (lf 193520556769360) (lf 1035914784640122910) (lf 7896134300734210031662))) (node (node (node (lf 1384593) (lf 9298122896727891165262) (lf 1384593) (lf 1384593)) (lf 68723570860077) (lf 16040911023) (lf 1135030260326170720)) (node (node (lf 7748434236364146507923) (lf 87970996813846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15638012101) (lf 16980476092) (lf 1144026463994478620)) (node (lf 87971601793174) (lf 1761367) (lf 3285391) (lf 117653515976748)) (node (lf 97318524510375) (lf 13208400242012188368966) (lf 139647037456428) (lf 1116994970222805046))) (node (node (node (lf 11476885643) (lf 78074720927756) (lf 11476885643) (lf 11476885643)) (lf 12685090993) (lf 958515) (lf 1026907583170199580)) (node (node (lf 5972959257) (lf 101165404979226) (lf 5972959257) (lf 5972959257)) (lf 12249124496039062568972) (lf 3162383) (lf 1135032458745249820)) (node (lf 11476983971) (lf 1108004270018969750) (lf 3441021) (lf 963883575726948396)) (node (lf 1450159) (lf 16712016103) (lf 112159112134710) (lf 1026943867054456886))))) (node (node (node (node (node (lf 286739) (lf 1117018059967332406) (lf 286739) (lf 286739)) (lf 3959873587) (lf 16712016101) (lf 125351036895237)) (node (node (lf 79174300680324) (lf 84671790792716) (lf 79174300680324) (lf 79174300680324)) (lf 12617973936) (lf 2023603) (lf 95660598984732)) (node (node (lf 10805780629) (lf 103364830920736) (lf 10805780629) (lf 10805780629)) (lf 15906480325) (lf 3277079) (lf 1144050653250650140)) (node (lf 1026913085091496068) (lf 66526963769417) (lf 3383707) (lf 1117015860944044076))) (node (node (node (lf 1089541) (lf 9298086856935755857978) (lf 1089541) (lf 1089541)) (lf 103366442385556) (lf 1958059) (lf 1116994971095728186)) (node (node (lf 7600842271574581174406) (lf 82472901722126) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15369576645) (lf 7986667575) (lf 1035923578652311580)) (node (node (lf 102264984453258) (lf 118759067680816) (lf 102264984453258) (lf 102264984453258)) (lf 14027448525) (lf 3195205) (lf 1026907583170396190)) (node (lf 12416524455) (lf 9150593986187843141784) (lf 126452897726492) (lf 7527109347266800336942))) (node (node (node (lf 335889) (lf 9371981919621785370682) (lf 335889) (lf 335889)) (lf 1531963) (lf 7449927759) (lf 1117005966212005966)) (node (node (lf 14027202705) (lf 91269397528596) (lf 14027202705) (lf 14027202705)) (lf 8486466157489772093574) (lf 136904835801273) (lf 963872580610506780)) (node (lf 2214846487) (lf 1728659) (lf 3375457) (lf 9372062969021915398174)) (node (lf 12550758563) (lf 15101272225) (lf 95666571690028) (lf 9150593962542034059310))) (node (node (node (lf 7379454317793767374980) (lf 9298167937122211463254) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 2072765) (lf 16040730801) (lf 1135033558861054054)) (node (node (lf 118208171548823) (lf 6936804516513626652694) (lf 118208171548823) (lf 118208171548823)) (lf 630859) (lf 2089206) (lf 1144027563506122780)) (node (lf 53328528793629) (lf 12618104419557713690646) (lf 3252619) (lf 138546787041324)) (node (lf 131403384938639) (lf 1108016365787996358) (lf 1008901983103090734) (lf 1117004865827602486)))) (node (node (node (node (lf 1335429) (lf 1144052852273938486) (lf 1335429) (lf 1335429)) (lf 12550824099) (lf 16712016041) (lf 136348368306230)) (node (node (lf 43433863667727) (lf 90169349013516) (lf 43433863667727) (lf 43433863667727)) (lf 103366442483872) (lf 8121131109) (lf 113254932512796)) (node (node (lf 14563942553) (lf 103365099356196) (lf 14563942553) (lf 14563942553)) (lf 44535523106831) (lf 3260711) (lf 837756396002181150)) (node (lf 127005338427555) (lf 16711885015) (lf 3506559) (lf 1135043453861691436))) (node (node (node (lf 1220741) (lf 9150548933142830039098) (lf 1220741) (lf 1220741)) (lf 31339772698647) (lf 7315693645) (lf 1144016568994218042)) (node (node (lf 3288473613) (lf 87970459942926) (lf 3288473613) (lf 3288473613)) (lf 98530627489893313900199942) (lf 17114783975) (lf 102258474139676)) (node (node (lf 15944730714125) (lf 114361557975096) (lf 15944730714125) (lf 15944730714125)) (lf 14027448465) (lf 3457357) (lf 7600896314765679738910)) (node (lf 15637749925) (lf 190221015138330) (lf 139646903238684) (lf 8412553062806469427246))) (node (node (node (lf 1384583) (lf 9371873843126332932172) (lf 1384583) (lf 1384583)) (lf 103366643826858) (lf 7449731119) (lf 1026938371710943318)) (node (node (lf 10134659219) (lf 103364025614356) (lf 10134659219) (lf 10134659219)) (lf 7047094345) (lf 136904768684216) (lf 1116994970222805020)) (node (lf 2080595983) (lf 14564352149) (lf 3424613) (lf 1008901980485435436)) (node (lf 33538393350157) (lf 1876069) (lf 112159112134700) (lf 9372080992216517935150))) (node (node (node (lf 9597722763) (lf 9372062999808240975958) (lf 9597722763) (lf 9597722763)) (lf 3959808031) (lf 130857723297968) (lf 1144052852877934716)) (node (node (lf 963857191877664902) (lf 108861718052886) (lf 963857191877664902) (lf 963857191877664902)) (lf 13758980235) (lf 3416479) (lf 1117010363385823260)) (node (lf 10805829777) (lf 135804250415255) (lf 3449251) (lf 963872580610506796)) (node (lf 1071953480082866318) (lf 1108016365720617126) (lf 1116988374160179246) (lf 1117005965339246646)))) (node (node (node (node (lf 1597575) (lf 8486421110491804434490) (lf 1597575) (lf 1597575)) (lf 12685041813) (lf 892971) (lf 918836587491065914)) (node (node (lf 113810124972175) (lf 114358605185036) (lf 113810124972175) (lf 113810124972175)) (lf 945866985711370435) (lf 8121147495) (lf 138546786959388)) (node (node (lf 2080612379) (lf 101166210285606) (lf 2080612379) (lf 2080612379)) (lf 1071971074416656582) (lf 3309873) (lf 7600842271570151194654)) (node (lf 1035923583082487942) (lf 136903762043033) (lf 9060139036) (lf 927837185984872494))) (node (node (node (lf 188423) (lf 9150593969139103825978) (lf 188423) (lf 188423)) (lf 1405154423445192728) (lf 7315497005) (lf 1117004866700378188)) (node (node (lf 10805715087) (lf 101164599672846) (lf 10805715087) (lf 10805715087)) (lf 127008023060679) (lf 2039929) (lf 123151745204252)) (node (node (lf 33537319477269) (lf 1540156) (lf 33537319477269) (lf 33537319477269)) (lf 15101206729) (lf 3490135) (lf 8486340030305348829214)) (node (lf 1400875) (lf 16913268940) (lf 837756401169678366) (lf 9371783754641110941742))) (node (node (node (lf 1384581) (lf 9371954907919625748556) (lf 1384581) (lf 1384581)) (lf 102816283967642) (lf 1958063) (lf 1026943869269082208)) (node (node (lf 14161207443) (lf 1212436) (lf 14161207443) (lf 14161207443)) (lf 15638012103) (lf 208915598835772) (lf 963882476215304220)) (node (lf 88521357582479) (lf 14564237461) (lf 3359083) (lf 102258474139692)) (node (lf 26941189316623) (lf 127558718357668) (lf 126452897726508) (lf 1008908577555300406))) (node (node (node (lf 10403045515) (lf 9372063005305799114848) (lf 10403045515) (lf 10403045515)) (lf 8523276335) (lf 129757943038128) (lf 918821190502694940)) (node (node (lf 3825410071) (lf 87971265249306) (lf 3825410071) (lf 3825410071)) (lf 1679437) (lf 3293449) (lf 1135030259721961500)) (node (lf 1008894837821472912) (lf 972895731106496662) (lf 3375485) (lf 1116994970222805036)) (node (lf 11879702697) (lf 15638257893) (lf 1144009971924451374) (lf 1026938369496236086)))) (node (node (node (node (lf 1335443) (lf 7896134307331279798330) (lf 1335443) (lf 1335443)) (lf 103366442500260) (lf 1958125) (lf 1008908580172857402)) (node (node (lf 113811198828687) (lf 81373390077966) (lf 113811198828687) (lf 113811198828687)) (lf 112713432342723) (lf 8523800663) (lf 918829986595848220)) (node (node (lf 102815008776331) (lf 103365904662576) (lf 102815008776331) (lf 102815008776331)) (lf 1071971074416623758) (lf 3506491) (lf 9371729702649489375262)) (node (lf 7046832169) (lf 16711885001) (lf 113258757996572) (lf 1035923578652377134))) (node (node (node (lf 1237127) (lf 9150611983537613340730) (lf 1237127) (lf 1237127)) (lf 2039993) (lf 16980484325) (lf 963883579015348302)) (node (node (lf 11879456909) (lf 82473304375316) (lf 11879456909) (lf 11879456909)) (lf 127008023109831) (lf 13872496543863466033208) (lf 138546787041308)) (node (node (lf 18144022454295) (lf 1622086) (lf 18144022454295) (lf 18144022454295)) (lf 712787) (lf 3473755) (lf 7896125284738862252062)) (node (lf 3959808043) (lf 1585320401054597152) (lf 1134993976442454046) (lf 9150512897748741242926))) (node (node (node (lf 1646737) (lf 9371909873022863589454) (lf 1646737) (lf 1646737)) (lf 68723570860061) (lf 17114718415) (lf 1144037459715145824)) (node (node (lf 1220755) (lf 6936723451720333836310) (lf 1220755) (lf 1220755)) (lf 14564335817) (lf 2089087) (lf 963883575726948380)) (node (lf 87971601793166) (lf 48934106488855) (lf 3482023) (lf 123151745204268)) (node (lf 97318524510351) (lf 13208400242012188368934) (lf 95666437537838) (lf 1135009369000722486))) (node (node (node (lf 13624369291) (lf 78074720927756) (lf 13624369291) (lf 13624369291)) (lf 12685090977) (lf 974931) (lf 1035914782559158300)) (node (node (lf 10268893333) (lf 103364428267546) (lf 10268893333) (lf 10268893333)) (lf 14027432139) (lf 3211535) (lf 1144039658134208540)) (node (lf 12013854883) (lf 1108003719927611542) (lf 3473789) (lf 1135020364117164076)) (node (lf 11879702673) (lf 15638257865) (lf 113258623778870) (lf 1117015860944044086))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135032458745249846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1532083) (lf 15638241481) (lf 125353251864630)) (node (node (lf 918813498284261508) (lf 84671790792716) (lf 918813498284261508) (lf 918813498284261508)) (lf 12617973920) (lf 1728691) (lf 3624239132)) (node (node (lf 12416393365) (lf 103364830920736) (lf 12416393365) (lf 12416393365)) (lf 15906480269) (lf 3293463) (lf 1144052852273938460)) (node (lf 56628540203047) (lf 66526963769369) (lf 3408255) (lf 1135030259721961516))) (node (node (node (lf 106501) (lf 9371873833230728282170) (lf 106501) (lf 106501)) (lf 31339772796951) (lf 1663147) (lf 1135009369605242938)) (node (node (lf 1187857) (lf 84671925010446) (lf 1187857) (lf 1187857)) (lf 15369609413) (lf 17114800375) (lf 1116988373152940060)) (node (node (lf 18143888236565) (lf 1441840) (lf 18143888236565) (lf 18143888236565)) (lf 114912858316945) (lf 3342661) (lf 1116979577059983390)) (node (lf 15637749927) (lf 23220338762) (lf 136348502523932) (lf 7600896323561772761134))) (node (node (node (lf 79791760605869320014184452) (lf 9298276008120105762874) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 4094124059) (lf 7449927727) (lf 1135020364721520718)) (node (node (lf 7674638256168252850316) (lf 101165002326036) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1646665) (lf 136905708339416) (lf 1008908577555300380)) (node (lf 2214846479) (lf 14430134467) (lf 3408225) (lf 9372080983420424912926)) (node (lf 12550758539) (lf 15101206689) (lf 8925921324) (lf 9298167915131978907694))) (node (node (node (lf 1812045835) (lf 9371954913417183887446) (lf 1812045835) (lf 1812045835)) (lf 3959873583) (lf 15906513073) (lf 1135043454465704056)) (node (node (lf 118208171532435) (lf 101165136543766) (lf 118208171532435) (lf 118208171532435)) (lf 647243) (lf 2089198) (lf 1008923970718318620)) (node (lf 10625473221738958618640) (lf 119311441748167) (lf 3375481) (lf 139646432886828)) (node (lf 792729753094504590) (lf 1108016365787996326) (lf 1026916381478387758) (lf 1135019264605519926)))) (node (node (node (node (lf 1597573) (lf 7600977394952135344186) (lf 1597573) (lf 1597573)) (lf 12550824083) (lf 9150634525732254580904) (lf 138547391594550)) (node (node (lf 81604190059559036492267526) (lf 8560036924712169029644) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 4765294659) (lf 8389566565) (lf 117653515894812)) (node (node (lf 14564139161) (lf 8560081975002093977638) (lf 14564139161) (lf 14564139161)) (lf 12322920481182758551622) (lf 3457325) (lf 1134993975837818910)) (node (lf 783718705347707014) (lf 123709622509769) (lf 86870478536732) (lf 1144050653250650156))) (node (node (node (lf 1351813) (lf 9298122885732774887482) (lf 1351813) (lf 1351813)) (lf 3691405335) (lf 7315693613) (lf 963882479369502796)) (node (node (lf 5436088337) (lf 91268994875406) (lf 5436088337) (lf 5436088337)) (lf 118210990497987) (lf 17114783959) (lf 112155286749212)) (node (node (lf 33537051025429) (lf 118759604551736) (lf 33537051025429) (lf 33537051025429)) (lf 14027432137) (lf 3457359) (lf 7896044219945569435678)) (node (lf 12416589993) (lf 1843405) (lf 139647037456412) (lf 8486340039101441851438))) (node (node (node (lf 1646727) (lf 9298122895628379537484) (lf 1646727) (lf 1646727)) (lf 103366643826842) (lf 1958119) (lf 1117010364258517078)) (node (node (lf 10403094675) (lf 108861583835156) (lf 10403094675) (lf 10403094675)) (lf 13490512069) (lf 2072701) (lf 1135009369000722460)) (node (lf 2080563215) (lf 1728661) (lf 3457381) (lf 1026916379263352876)) (node (lf 90673421238057828838834188) (lf 13134604257418583777348) (lf 113258623778860) (lf 918836583665713206))) (node (node (node (lf 10403029131) (lf 9372081014206750490710) (lf 10403029131) (lf 10403029131)) (lf 8523309103) (lf 1071986469257216176) (lf 783713199668314140)) (node (node (lf 963857191810515078) (lf 114359276273686) (lf 963857191810515078) (lf 963857191810515078)) (lf 13893198019) (lf 3514795) (lf 1135024762163740700)) (node (lf 15100813471) (lf 118211661586583) (lf 3506553) (lf 1008908577555300396)) (node (lf 1071953480082833550) (lf 1908841) (lf 1135002772535476270) (lf 1135020364117164086)))) (node (node (node (node (lf 1204363) (lf 9150503897146556252218) (lf 1204363) (lf 1204363)) (lf 12685090981) (lf 909387) (lf 927843786745823290)) (node (node (lf 113811198713999) (lf 118756651761676) (lf 113811198713999) (lf 113811198713999)) (lf 1613893) (lf 8121147479) (lf 139646432804892)) (node (node (lf 3959660571) (lf 103365233573926) (lf 3959660571) (lf 3959660571)) (lf 936862535504150670) (lf 3227961) (lf 8264925058224903012382)) (node (lf 1035923583015338118) (lf 15101272265) (lf 102263641554972) (lf 963865983540707374))) (node (node (node (lf 319495) (lf 9298167921729048674362) (lf 319495) (lf 319495)) (lf 11511308765289750265880) (lf 1941733) (lf 1135019265209892940)) (node (node (lf 11879456911) (lf 103363622961166) (lf 11879456911) (lf 11879456911)) (lf 118211393151171) (lf 66527500640313) (lf 125351036895260)) (node (node (lf 33537319477261) (lf 108864805060676) (lf 33537319477261) (lf 33537319477261)) (lf 15101206673) (lf 3359067) (lf 9150422816960100646942)) (node (lf 3154485291) (lf 1843297) (lf 963857190602063902) (lf 7896125293534955274286))) (node (node (node (lf 1646725) (lf 9372081008709192351820) (lf 1646725) (lf 1646725)) (lf 1548349) (lf 17114718439) (lf 1035951068523839584)) (node (node (lf 12013756563) (lf 84672461881366) (lf 12013756563) (lf 12013756563)) (lf 14027399365) (lf 208915598770236) (lf 1117004865827602460)) (node (lf 87421577519247) (lf 1613973) (lf 3457387) (lf 112155286749228)) (node (lf 3288719375) (lf 129757741613220) (lf 138547391594540) (lf 1026922976333217846))) (node (node (node (lf 11476787339) (lf 9372081019704308629600) (lf 11476787339) (lf 11476787339)) (lf 8523276319) (lf 974965) (lf 927828389891653660)) (node (node (lf 3825410069) (lf 87971265249306) (lf 3825410069) (lf 3825410069)) (lf 12249124497688531386436) (lf 3326217) (lf 1144037459110920220)) (node (lf 11208532131) (lf 1108004270019068054) (lf 3391869) (lf 1144016568389681196)) (node (lf 11879702697) (lf 136904835916005) (lf 102263507337270) (lf 1117010363385823286)))) (node (node (node (node (lf 1597587) (lf 8265069188806141919290) (lf 1597587) (lf 1597587)) (lf 103366442500244) (lf 1941707) (lf 1026922978548154426)) (node (node (lf 6420178585566483398790) (lf 5682272792713718054926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 13758931139) (lf 8523800631) (lf 963865983540641820)) (node (node (lf 86871821664394) (lf 108863462883376) (lf 86871821664394) (lf 86871821664394)) (lf 1071970524325265550) (lf 3522875) (lf 837756396002263070)) (node (lf 7046897705) (lf 16711884953) (lf 117656670355484) (lf 1116988373153005614))) (node (node (node (lf 1368199) (lf 9371972912422530613306) (lf 1368199) (lf 1368199)) (lf 16711622809) (lf 15906676941) (lf 1008919575154917454)) (node (node (lf 14026940557) (lf 84672327663636) (lf 14026940557) (lf 14026940557)) (lf 7896134315035445444742) (lf 113643491687329514818043960) (lf 139646432886812)) (node (node (lf 18144022454287) (lf 1704016) (lf 18144022454287) (lf 18144022454287)) (lf 679955) (lf 3490139) (lf 9298077834343338311710)) (node (lf 11745452195) (lf 193520556769312) (lf 1134993976576671774) (lf 9371873826633658515502))) (node (node (node (lf 1384601) (lf 9371954909019137376334) (lf 1384601) (lf 1384601)) (lf 68723570745373) (lf 17114718383) (lf 1117018060839911524)) (node (node (lf 1253525) (lf 91269531746326) (lf 1253525) (lf 1253525)) (lf 15638077641) (lf 210015244697710) (lf 1026933971449659420)) (node (lf 87971601760398) (lf 12618104419557713788998) (lf 3359091) (lf 125351036895276)) (node (lf 97318524477583) (lf 131407277777063) (lf 95666571755566) (lf 1144016568389681206))) (node (node (node (lf 7453250302387237781643) (lf 81373255860236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685025441) (lf 679987) (lf 1116979577059786780)) (node (node (lf 10805780631) (lf 103364428267546) (lf 10805780631) (lf 10805780631)) (lf 13758980237) (lf 3244303) (lf 1135033558256893980)) (node (lf 1351717) (lf 1777753) (lf 3506557) (lf 1144027563506122796)) (node (lf 1450153) (lf 15638257833) (lf 117656670355510) (lf 1135030259721961526))))))
set_option maxRecDepth 524288 in
private def p16028 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10cc269453782ca045429b4a4780ea0282522c1f903ea019229bc3a90a6e0efa521c43109a1157621f855c947f12bc4b94a09810613524eec48b0b0b10c42b5808309a115ce22e85828adb030c0ba456b867a136617283a6837b06f412e84d88acb240c09e88f28ac70b9c1d3455f81a603a22aec2a707a1156e1c084b88287050c48444e9894e117427440a5816e02922acc1b70a4d0c5e21183168aaf24cc25b89408a970a441614543807628fa291c335141112861728522810b00ac042429b894227720c4c0290535038e01a80e281c300d4070408f8066023a01bc03703110ab601c82ac89eb161427a45318b0a14c2286c55b0a19001e2b280068a17159428545038aca140a29ac54b0a69149e2ae85568a4b15b42b545218a42149a28ac5430a2913de2b985248903158c24044f58abe120220dc5590835011e27b804689d713d4023400789d6001a28bc03d0a2d233e19288ce945f10ec517445f88be139a022c03f0089266e230899a948311244d3498b8342262a4c2c1a71309283e0378980831f00fc0c74191807e06420c9c03f0325065e01f81968587010416142c180820b0215fc041057d0b1602082c4832b00fc0ca4185805e0612044c02b0111028e01d80a281d700f407540ef807a03ba076c03d01d9029601d80a4813f00ec04f40a180760282043c02b010d022e015808a81d300f4074488d886e283a0e4c1cd03922232271c4a709c514ce2b68533067a0d7a51fc09f00ee01e603c8428947b12e42bcc5690aef15e42bb84d09477071c0e2848906930d1c1a4802287bb110c1ee4a39807600fc0f54a37880a131a51ac4ab08a60fec4f24a3389560e342654a3186820d62505c2d305b20a52468c3a11415233e22982e906352276468889d061a233a517c453064a11c2516c39d098d28ae229832d08e1289e11e822492ef09bc13386128947111c2518a268aa3061c22384a307ba25dc2a84a2982de0a2a513c18707b92896247842b09a5143e2ae850e9447114c195831c942b0fec2548a149117230c445812d11ed2886229832b08e1287e1fd8a1d889e11b250dc33d075114be2ae852e8a3725dc28d436786ce1222506c02d005e283250cc42508e1285e229832b08d5285622783e69427129c2704a1188aa07ec2364a0f880a0f42506c23d0441153e2ae854e8ae30e641ac44f38aca13cc023454d8a9a15b42bd45018ae21402505c3a300c9145e08180e88a27145c2894a098746281e19b8064940b09d43d949fb8fba27ec40645618ada158424044fb8ae213ea501c24313dd2806133880c89f315cc27c49ff821a030403249fd84d627ee13787a093f310144fbc23d099127d6061806493e70e7c26549f181720192091c10f00c904860918017024127be10081ff00c927b622a81ec93d7104c26849e9841e08344d54963895a115c271453792c614da4f3c56d0a6525c606280648a47045c4b8451f8a46147a2a9c55d0aa5279615e83e493c725942ba49e182320eaa4efc49b0886137a4eec2ab07b511f62a4847c93b710e426d49d9886a02044af42db85b601924ebc2e713ab0cf41d345178aca145a28cc5430a310d8619e836093a710ec23549d189e2137a4e7c45508e1155e2ab841a89c3114427049cd810222622c1c4af09c114e6155893c89db13b42bb44f18b06161c27884ed0aea14e44cac9951397104c26b49a185ca10c44d049c9838209424e3c1c1085127162a4857f0a7e11f24dcc54908fa14dc26f84f108ee26e24e1c5850a6d11f61d583a9082e11f24e0c05d00c205d22a4c5830b0e13c427685750a722702277c4ef0a9127061d583a9082611e4268499f88a2139a272c433133d0d0e1a1834500450dee25784e486eb0dec2418374937f0bc41778022937b116415e84b107d915560d381a107a5136626c841b0aea16142aa49bb83f60a2229fc4ef0a7d26e62ba84d0936f10c44dac9b109a226ce2ba84f10a6e160c4ab49b185ce112423b847909be26be4b083a6935b15e429c49ab85da0bac011496192c214e24d4c01f023d11f623e84de934f127426f452d8aba14b24d2c48f09a5268e24784d09343161c27685390b0613c42ba84d108f20e9a4cfc4d7133b15d4278858309bd266e04e8999838207b2033c0670b05265e20d853d0aba155a4cac3a708f213524c9c3a705f214ae29b85850a5526462c384de810714dc033c5850ae901160c7845b0325010e022804300ce020a4c7c2070499021622a808b010a10ec03981c308512636016810700c926161f182d51309262e0bb81848527010414982e9057d261601f8984931300fc0d28064930f066c11a498583260084161498380820b540324981805602124bec03f12f925fe0d0803f02ee064a4bec193001a01924bdc03f034606524bcc4a712e525de278857509b125d628d851d09e213bc2ba853f07520eac23c841309b125ce22f84e292e3092423f83ac92df10f426d496d8482090c032496b85be01924b4c1cf08320bea4b3c461063d25962c2851a92c716142a2496189da161a4afc32305c60be24aec2b70045256e19183c0839f10d40e74959840e088a4abc44905ce137c23e83a692ab08f410f4953928a15124a8c2a707ad073e04081ce929f0c8c1dd494d8a6e14e427884ed0aea161c4a5c4d11293104426f4947840a09224a2c5850b05) (q (ReplayFast.packedGroup 6 0x2f404549a9803626a215dc0410576008a4cbc99707592cde01e803b02bd26be4d3833d135d2cd60e0898e9667025418b4b1f822a11f2576c3f109452b7e00c801d023d293e1728a4e940f0cd450342c982de0a22156c2c90559264e172899295a710fc5764a9d89262b4a066c0cd153929660d98ade85ef00f417b4191834e064234dc49514b10b0616a82c08a23043458f43df81ba0f7a27bc3c909ed0a76175829c8537111414d449b835206121eec49b07b913ee05481f309f61442059c3f70d3500ce01988ba80db02cc036498b805e262a0f8c461013a07c2568c20b15a10a8e20382a29663045c1d54aed87ea2bb418083d0824706bc0914b2f817e022a58dc0b701462c6c03c41e58386079403c42c187c60b02596c45308de107c18d4b2b88c20c62594c0bd141d2c9e05b8a5c96331094213831e810f02fc181808692d704fc58c407d836225aa03dc07d00f610a2568c209004527d60bb8ad08d3b114c174843b0851150e218869c85ef03fc4fa41dd88760ba446781dd016e150a171c2e305ed2b7624184ca83df017456e41e783de10940f34b2584b61b1a4f6c1fb13d92c8e05d8a0e95a7122c5344951886e0f4a06cc0d915a5153621f89508a530b4c0324501816a14a21efc0170026002c00e854c83230f7c22a819082cf14040b345198366019211bc0e1046e141e28c85069643101421b846c8b870b4c15f45c181a203aa273c5c30b82019222ec45d09cd2c7e16e83c9074914a6005801300c913de16e80c306710ab601c828f008d01c603880730851078e1a0837c83130b2414782ad031213dc29441dd83ba078c21444eb89d6146411a4b1d86820e341ac4b1b80ee0774051496b818a25aa58cc06b011d1426341867304de19ba036c06d014513ee27d808e8a03142428080e0962f025418d4b15822e286a589c2e707550dc620e842103d90dbe1b7837109112c460d28192961f033407e80ea86bf0cf41af4b0d841a07141264a5f87da297c1f2491d87ae06b41e8490d912624340e5891c951f030c547429d88760cbc14e830895ef02d452e46a988ce1194214469f807a00ec0b043f7933e1aac1fb8af70d3d1a96239828109991a164b68065081a13321fbc20706f61aac58186a907ee1a142c389df16121a92552c38d15492c2e22783fb08d51a162768ab10d092c262588b0786821222582c49d067a0e9a525ca4b0ad529a653484de95ff0cf457f4af787ee2bdc19e83a70d522c0e13189da88eb27bc239c475083a11ca580c49d074d2bfe26880830ac52bf624b838114792bee52d84b895f30af44f28af506fa0fb428b81a7003a063a57bc4a50d312bd615e84b106e52bb61fa844f08d505ae0b586a787260f2a351c56309c714fc2bf84d687ef138c354848f0d460fdc355848b0d4e155625389f889c70fdc35584db083a10f4351848d09c61a9a1fbc3f70d5210e42aa469d85ca0bda2aac3f709b61aa21fbc69d0916123c21886a70d460fdc2c384ed09ae095c446840515da081c11e84cd06aa087a1fbc48f0d46122c35389df0d4a0fdc21b855514291a7634e8af507661aa257ac48b091e1a9c3518ae3854e223253cc48715c629e41294af3853e0a52578c48504392bbe12f874a95db1a6c12d868495d713042444ae981d6035606a80d309112b9e03680b313012b9622d81e8860f1074211830885ff0c1c17f842895c708340e2825295c3007400c812495bf1314170840f07ae131418ec437081d0c5e18b831c87730ee44a04add80b20e92002c0e1000a00da56dc2d505892b6608683a495af034428b4ad584720a0a125c3130145035e06b806f04960492569c0d709112b460d0818e810f01bc0434acf80f6047a4aec0e712b90b6e01882da86bf125c1c0835e8a9b0d0c1ac454b8a9a0f3a167c2cf0a952b3612f8acb8866135a564c0bb01152b1e07f80ec958b02cc0454ac3890a0952560c48b09a92afe0e08254957b0b9417d4abb8862135a4f2c4590962279255cc0c102e9136e13284da956f04641244a3b840e28ec4c74ab592c20eaa2afc9bf08510dde1c68341095628cc1bb84890486157a559c39115492ac621984d0955f139c212898e955b12a45504aab84c20a1a554c261154f08f41434aa589562a82551c4a71541292e2188a4a954308f42654a9f929a11f254ec0fd01d12a6e103824e8ab311342ac4a99838e094254bc1c114e12a562458a4295270b9c046844d06212a4608180ec951f02ec1844a8d834a065202fc05b00be05d2545c08307552a26103821e950f0c841e04a8581fe03a2541c46108512a06103848894ff06ec1244a6d892629b22bbc5770b0d268e21589a294fb092c0904a7b838a29e60e3834294ef01c44c04a7589620af41a0838906e529ce53583be94e309844c74a6f867a1274536c48b074f25341d38413082e26742684a6b8a8e15142768945129529964a283a7082e137a2aac55514ca063a534c06709a5299e22d83e494cb05dc1e94a63885626d2048c1c3012207b2530c0e906f1297e0d3818e8a4305f40c740478312148402342a3887e0a8c1e844818a7e120252ec075013d296e276856894b312341f884ba94af149429d4a558732131a529c1ed03de06fc0c94a5186be279c29d4a4f94960eaa526c909028a23ca28ac4eb0a2a07ca2abc5571285292e04184d29493) (ReplayFast.packedGroup 6 0x299637987c5106a1e1412c8a7f0a3a1f14532883494ff1f1441a82050ff929b612d8433037614742bf811709a611ec1244a658f0a045c53f49a5885a269220dc1bb0835297e1308a9a93c727d40c781a5043906b60d68184934f08340e2825490eb25144e1833d170e269a3e2ca970f8a1ff413a899f10e9276619e856093a707ec4cd485387560b941d98852932700bc01682209323278c124496188a2274a23fc119156e11fc1d4495d84ba134a2adc4970ab5111e2278a5e87b7111c1ed48458856152c4d1484384d61fa238dc26f0e350f762be857b0aa614941ee82290d3521064e18a64907725845af47ef904a09ac3f747e784d61f9a419c27704f21e82415c42f0ab1208613c881584ea19c23ecc44908961e9a1e0c1fb07811ebe12c87648ee709ac35e4735952e0fda365c739152e1c6a311c11708f9160e24e86ec8ae71e7c13587b08a6f09ac3fb451984ea1fda220c45915f10f06195847283ef0efc1dd80f9015e13aa0b2c3c1102a110441981f70e6a1b2c090877302ca045404088f71592221a1e0c1f70e6a1b2c08a851910820f0442284930766210c295c48b153d0f0628c884103ee1cd43658115078214fc2bf852b0766210a1e0c3ab07820ea228cc1f70e6a1b2c08a83b310861464422847d0a7e15fc58c4519847a110441981f70e6a2a8c519837f10560cf429b43c185ce0cf41e044418762210c0fb8735075e1b2c40a811508620b941d5853f0afe135c12f8772882f0b7c28c43c1905615cc41042fb85ca26ba0fbc2fb03ee2572183c4350102264a0fbc1f71042114c17d843907820bd43b983070d9507de0fb882b07820c8c2b589c30a8a0eec29f858d148221141c08a6c878320541d982fb90860bec41981f71056160c1bf83811082105c4ec884305f620cc4c8884503ee20ac24e86210c4611041e081630fb2280c41d89a30aea09d44a287af148211540fd8b7310420a2c194896c9407101411e84cc882f210442186210c46105c2ba89a3107622342028473099a0a9450149d990860bec41984170aea268c4ec883a8b07210c17d8833132221140fb882b093a11041dd84170aea268c41d858313b310dc190840508d6114c410832315c6205220bc991108a07dc415849d1386251426f841713a911062a28a6b128a122c24784df108220ec220844b164207ec3d74991908626445098841091613442ba89c313b2117441049d983ee275c41542fb85f621144ec8a6d942621024ecc1f71056122c1d7858510290bee0fb882b067a0bec41d848f16010bee0fb882b075e2054365833d05ca10c42b58a6d0a7a2104296888d052e0bec04087728a070b9c22489ae83ef140c0fb883306f621144ec8843136e0ebc40a4a378926137a4ecc1f712bb0ec441941f78a062574421837b108a07dc3ec849f09be162c29683b3102a1b2c4ec877292bb07dc4ae881506f6211451b8841163215d44a284df093e1f6258cc9a315c620ea51bc37b108a07dc24984df0b0e13b4295499188661dca4aec95d06f621124aec9b70a07208428185731089140e3ec849f03ee2644281884309da268c41d850b0b072104295c48b15621dca285c4ab071a28da281c82108a610e41d986cb102a1dcc183cb5d13990be61a8830683ef11040fb87af0896160c42241f78a062b842818a3f108a1124410809d119e205417c81f7032628fc422844910420274220831b084e07c20fbc503147e21142248821013a233c40a844103ee0be61908113082e10443b986cb01020eac29582f883ef07dc04e831b165a109c0d38b848a0728fc4228449104211043108623013a07ec0f681e702c205ec0e1895d1631076e0d1817b03b6063a002c5030a1600125cec20f04a9223e1f88187111d2e6e21d8abf13d22d32541c1c115052e660898abe866310ec1984b4b886e2d2a5a4c43b16912e5e21c84da972b260c032803b062d2e4e21d846c969f2d3c05b815e8e3b09a438e4b9183761e4219cc2dd06710f9625683e486630cc42384b8f935a27521b1c039006a0d8a4b3c09d12cd10f621e84da82d705ac2394b8189622e025c6c09d02b12d2e2278b4a8abf114c2af4b3185ce2cc25c2c46117092e2e1c083ba971307ec5144b87882e0eb25bec33116f92e1604e81ea9707045c59d4b81857a0df25b8c45316e12dfe21c8a1096fb10ec4e74b7b866211ca0b5c16b07960e3c4f742c983f60b225bcc72d13ca1cd20eec45303b92d8e2278b6296ef06bc4c642b7856e0a525bac03d007605625b7c09d16dd2dce02d809314a52dc619289d296df118415e8b1903f607b25b6ca1116d7079c0d38a5296c710dc5b14b698ac215ea5b3c44b143625844d3441b885e106a5b2c1fb145d273e0fd89ce96c70fd4236450d85ce14325b0c1fb03cd2a76219844b15390f4621b83d096bf112426f43dd87e20f725aecb2f167211c25adc02f005a088a5acc2bd0962116452f4b5787ea27925aac09d03cd2d4e229832508dd2d4604e88ce969f057c0ad807501452d3622a89c683bb07745174b4b87ea11ba5a4c32508af0ba418443e588ae0f92222c44505ce149a5a3c207157d2d1625483e48a1b11342934505807e01041f64037806e143428242f985ca0be2063c093018d2d0e2228526968301bc09243e788ae12b41f34b3f95ce057259ec2e707592cee17283ac9673))) (q (q (ReplayFast.packedGroup 6 0xc402b800f000e00b458e84550f3e0afc5a48039000e00c40168b1d0c9612842bf84ef0aea270c13b83bf15fa16dc0b18113171900e600384550f3e0aa4250849f0a6615ea012c007006200b458e8575128a270c250802b0bfe29042fe8b490ad617ea004ca970c3d001e034800700121282003c007007200942bc84a0800f001c0218025007202ac1f784a1136e29bc1e0863a81570fbc0038043015601a4012865103f60cf42398321060e16a2021c02d0062010a055c4a1007201a42eb81fb000e2574012805500ae26dc2e78a6f065617442398a75081d01a61d880068073001c250802d00620ec433380390c9e010e1a0838906b100e624e833d074e123c2d14025800e00941d78634804b001c01283af12ba18ca012c007075e12342508493004a0dfc1c480390aea0ec42e68637085e134201cc62f0a620cf41b084f5045e17ea012c02d00620ec431b8a6f146218ba003c167000e12842fd826b152e1852004c60f04d62a5c313400784c610b42d684a102ce002400782e5000e0094179863f089220d44db858b0cb6115421c8527036a10a2012c05300ae098c2d68007004a0e941a0837f091a128424980390972159c4a280430cae12c4300826b1502186a021c9df094100e61f783f113ca195a012c4a1004a18fc016803106b2121c300826b0ba6186a012c02d00620b9422489af1462192a003c2e504c610b42d684a103a200940fb835f06fe0e041c2838706c6112419188350b16161c2c6852d0a5e149c4d684ef12be0b8c187831100d213641d5895b025202ac14c803912d60cfc27f84fd000e13cc27c81b900850d8e01680310bb10d7e0048167001e07dc17984a10b5a16e4015800b06be191c2e7859b06c6049404089390c2d0d8e21c8b4c86bf253c4a9883483ef16e417282630b5a12342508493079a00b4018805500ae19040fb83ef081e0d7c1b184b906fe0d6425083410c310d8e25085ad0926014c016803100ae15a42b3856f135a210427783ab06760d641bf83a5077e05045cb8b6f0b790d7e2b58a570ab507de25082630b5a16e42468493004a193426c88410a7614fc2a2856713ce15842c689df0c7219141c0836106be156c25e83bb06c608bc16583f303ed18e613183cd0c71193625085ad0926098c1e6833b067a1914329864d13be18e2326c5890a4a1932329c5ad04c60f341f886388c9b12340168031097219261bf83588c8b12844f286198c3209ac2ff4641840e174e0e0800b0012174c12a463980aa015c2078b7f0cc9174e4e9811e8b73133c0b383b48b5b098c2508b970cce268c2ba89c308fa044c306826b168e1892131c2630b47257432f426384c6257432a426392ba098a2bcc493005a00c42458a950af615d429289c309720dfc1ac833b09b1098e2d6816700aa015c3198579081e174c015800b001216e433089db0b46098c040861f024a24e22dcc4a10926014c005848b152a15ec2ba8525128a12e42ad883506fe1934320834109620af45b78a608b5b0fbc2bcc031005e0f5432f81670c6615e45bf86608af32a542ba894503f6128441a86410942181c13582770c3e266c2dc416782ce0fbc21d8a1082cf12841d9802f0a9a00ac0188b4902ce197c3338a630c89059e015803116920ecc017854d0b5a059c2bc89b50c7d15e6017854d076600ac0188b490b5a059c24584930af212e41bf86388af3122c2bc4639805e15340b3848b005a00c4268857b0aea14944a2855b106a1766518863a8b5b124c01680310cb61984323848d106a162429284b90ab60dfc51886508943117c329866912ba198c24685d9005600c425086391692192417383b30cd616b4558857513860eac5988113168e18aa250c45f09422e5c33544a188be257433185d9085e194c334848d152e18ac12d8b3d037615d44e18965094216b24aec02f00621a8e21b83d68ca7117c30986a30c72117c017854d0cc600c40168b1d0ca6129419e83b30cd6123c21585ad141a2a5c101862b16d22572351c02d0d460bd401783b504ca289a351c45f006200b458e8653067a15c41d783b1090e16b431c866b0d4614fc2bf8b5b04ae2aea351c45f17062cec5cc862a88ff0cf4351441993c2106423f48d98862293a0a4c14911b12bf61d483ab067a0b943174939822e221a0b3c42b0866174a09ec48b15f903ce09e80f302cd0d361a68488926f24e41868936973f04140ba4037806e03825c3c1b305b52e16359826b0d892d762cb826b0b292cf612d84d2908b123c4224a5d818604340ba430385ba0e9205fc0bf0606022a0abc15714b92cb636881150e752c6608c81170d052c0624d821c95f3296c34b4ab794b61e4434b825d0eed296e52d884b04be1b4252dc25b04b21c1a34dc4d314b61a6a551c7050dfa0fc4380446d884210942364a3b96b628ea4f8c2dd13e129fe2a489de818f05b40634a6588161034032488581022212439c93f127a0c3445d485393be059241ac449146d1ff617389ae8f8b0b4c16e83148f3f0fec5a2435d86ba23ca294c0410a510ade174829f056d1c663cf827704ea1c623cfc79f04f21c9a3c2c43304be134a0e7c1b7039d1bce19e8b3c85e31f1441a878510e61bcc08b8a650a7e214a04dc2f101360c7a3c2c7850ffa1bca28dc51b04911ff63fe87c5106a045c219825b0376251c28f858109ad) (ReplayFast.packedGroup 6 0x4460b481108adf1a7c0b0815b016a01922b3c03f034e01922afc8d5024e24222a8c09d14a504de09c8137118115160a9828887730ee449f4533920624d4098c131113114c613a80b28a0f224c4658133120900ae01582710a0d14a648681c9124d148e04e83708a43049434f451d8fd609ac42f4507900209a441c44ff8e9609d43aa447588ea124227ec4fd1072200413387c889fb13d43d584f984ea1f5227ac26f09e709ac3cc44e389421f7c13c871e897f1ed438982770f2512de135871c894309bc133826d0e5112463b382670ea511d6137826b0e9111060b4816d078110be1048184882f1d7c20b875f133e1e2c13a8a970e9d0f3624583c9929a0f3423e43a182e605c421783c107420f241c3443584ae2a9a217c17302e20d1c1e083350d4910b619b833502521334234828a882f1dc44cf826b0f1507f61f78b708333083c08d824e81f704a4519408f865a07f404b803781f611c2002c43109c615aa001c521043900060cc800509fe023c0008003006d101614281a904390fce254840114590f9e1968b1687bb05b40b4806487af10d4287852d010225a21e9c2eb05290e8e01082e305290a8e202846a848710145bd82a3060e0e8c1214057886e0cac50b8a21080e015c3538306879b044c52f424384861332070c14b01ea08ac0708507130d001e00389f08783001c53243ad800e14a20b5c00702d50e1e0038474870b001c5cd437d800e2e521b1c0070abd0aee00382ba86bf001c50342f7800e0bda1a4c00715a1048e003812280fb001c03e4347800e1a121a1c00714f50cfe0038a788647001c1a44319800e2912189c00711a10c3e0038522860f001c4f742f3800e26aa171c00706850afe0038988856f001c4c14023800e008a032c00700c90ab63b5877d04ba1a3214cc57304ea09bc3ed429387ba268a131c00705ba25c2070c0f501c1038e08680e281e7032c07941f988662cf2063c1f9018d092e1a382b6806b00d4479423382a62bda117c4b1088107de01482ac8363001c17081b113fd07c648481471175072e258850481f7107420f831881f303ec07c84bc837323b418688ee828722ec0a188f2801710ec01c8a15143e2c2c00581db05261aa20b3c3ff143904a6003896c81cf001c20b40e393820e9205cc891113612dc44b409b840e2c2202bc00702e227ba02ac00708c212c415e83ed12ce026c0c689bf0692039c1be40318a0e038a017c00713d2271a00fc01b003e0492016c0b9049500ae3a1872304d61cc2012c51d0a3e14fc2c089cb0759003e0038065024606c4264400d886e10141e9400b8876113c19783fd08d5001e012800f005a001c0dc862a800f00b4101899316b609ec02a8007001a063c0fb81f1079a003c015802f00ae258c2078031040a1784312800b02ca0fc40c3888f1216072c487403183e207dc306802d0406264c5ad89630c1608cc12b8167091e10ac34d402d82ce07c4247842b004a00c4309802d09a615ec270837b092227642ff402d806200b40b3825b0b8d00c601681670252096c0184129806200b41178166806300b40f88167144a00c42bd852504c608cc02a8007001a063c2478267093204a425d403183ee001c2f582670c1900b60168167134607c2016c00f0bee07dc3128499000e1784012862b04c608cc02a800d031e059c0f8848f005a00c42be857b0aa614942b08aed067605941f383ef0c9212fa131c00f004a264c242826309c218aa131c993090a001c012826309c217ca131c993090a13844bb41f7804a001c0fb8a130be507de0fb8a1312ed07de02a8007001a063c0b381f1091e10ac0078025005a00bc31585e10bee129c11e84c9044a0fbc12b8a150aa205920f8c00f005e00c40f886a30c3d07c60f8802f006207dc1eb82670c0d08be12e859083ef07c413384370c0d07c6003802f00621a8c2f341b9840a184a0b3c00f172e001c2f7862704ce183a0acc427061104a601280070be60fbc1f883e70bd101a649b88b880a726745214025800e003c012800f04de09d42fb4043893a29a201cc44f0f3d00962f0826b0bb9003e016802f04c22562005c2610b9500262478a4a800f002c004800700622234303400980161284135800700622234004400b804a002c00384a1005a00c458e8571075e0ec424189a30ca218dc17289af088619941fd8a548017009400584a10062001c0168b1d0bfe268c30783b30bf6164c172833d135e110c30584390b8e2c2c1908306801700c4003802d163a1284005864b1346196c1d9863105ca26bc22180390cad002e029800b0062001c0168b1d01d6003c2c3858d135a13bc4d18043000e0ecc018802d163a01a42cc856b0b3d01a60188007005a2c7457e81130056045c034835906fe0efc055c129024e21fa034c33b090e136455f8614808700c4003802d163a19444d6833d13ae0ea42d486470226045c08a86270b7a07044cd8251013a09fc0ac400f8086116c0038031005a2c7400780570f3e0fec0fd8a11057e11cc189837080730fec5bf40258aea001c250802d0062009424f80390ae20cec4204051908215d201cc0250aea251401c804380a6014402a805712fa128424f84df13be010c224864280871284135827713be16ec31081c103e100e60128053001600c4003802d163a03ac25483fb00720dfc26340398056)) (q (ReplayFast.packedGroup 6 0x1872315c10d0846180c0a985ff0c4218ca30ec2d90aa1180e086869f0c0611041e74603821a11cc20f838704fe0a7c315824e8847180c56c85d904fe24d44ed860c883f107c211846a8c0718d40a986370882180c32e826b0c3918de02384fc8c6b05b4086869f078218ce1ce83868c63087c317c485099118ae2438a0a8c4f123c582462586e2273a310c6030cba09d42f2461f8556052230dc34304a90ee61dc89088c331024203806482f305e424d446f883e108c23744e384e6138a0a0c141028e229a30bc8f7029a22b230ac75d04ea1d32309c6f50dee29bc373460d8c1a184c12f825d0edd184e3c38259106d183e3ff82750f8d183637a8b250d2100ae01588390e6209dc3ea460b800a087a303ca6f170903ce05780f28c0309dc13886ac816710b405988210c0112fe12d868e835306a403243d587aa12fa300c68304e61afa2ffc1c113d91426284827104f202ca2fecaa1090a25522e5c4330b9506360c681ea82f706940bd45fb84b616b22f0c5e10d9d17de2fb873904f21eca2fbc2710e3517ce24e849f0fe50cce199832f00c917be4d88b048bd7175c41b43f18cf619fc1f8867c8a37107c211847084131f34500884a80e72b9c0448b2f00e60c6a0eac789107221dc40081bb0866045c24582050a3506de0ea81b6830308240c045e986a602aa2f3c903113204b446a45e18ee61c1a2ebc5d710ed111e25884468a9b1bdc35a826b0d8d036e06d89a70a9a09522eec45516d906760ce819b1261176617082dd08e5175e13587fe8ba700ec02083168ba328d40b245cf88762d4a1f3c3e7083e28aa2e6c9b1136613522e5c42b082d04ce0998908801f00ec00742ed85da028a2e3c22b119104ce46a8133113112de25b8275097d170649381d383a6075c45745bd8b7a052c0a688a48b7b22a40a788d68b771b94361826b0d6116e65738a0f02c1168e54685a2820310ac08044b784ce12da1f3c45307cd023e22a808e8b6f09e413884be8b5b1a2413586868b530db40af400191e6235449988bb124e246c078822b00010a6614c85a91092099c40545a985321f2a20ecb5d0b5d07a620e842103d1168e4fa8197041208722cfc0cf040e04922cdc0191301094653b82508b2708f414640ab911602ac2c988be826b04d443f4599972e0ed20bdc17b031d165e093813511fd165607880f711d10f661ec89288b2704cc44343d992220f644904581884610742c04001815200022c6c8e1045223a22c0c351151d15c611e821c8acb159447b814b11b5153e027804b0749003e05b800e8807100c03242ff94ee0bfa2a5c0f50a950566210815880ff0bb403f442f92fe160411042f3885e087a0dbc2f3036e154214fcb0d03320a7a2a6c1c7004510be21782248a9708b4000452783461602269c2d30589132e2e0815e880b23941188912828b040c2e0413f828a04fa177c31b062e0bbc1614349807e068c03241d58692036a0a2c1d5028e051444f43d5896e1e8a0d7c1a9035e08920c0c18104410f3e17083a482032894247854a80f3070c03c81ea81c304042e040cb81960382023ca1103f60dc2014c029008d0de611c840486cb14a423a40719672260421f8070864b1dcc367430f875a0b8453342bb8346063a14fca9900450a46258837884cb2ad451b421381022af20eac14d0282052c450400183aa000209fc8f5027e22aa101cb970d9d06de14f8022830f061c48d4055886606dc173844d0a4e14f42be856308f22ac2002c207000a1ab42cb830f090a13843688275016607ec02a86cd047a1324220828a80ab00141038485061e1ab427086d104ea02cc3448b970d9e29bc3628055091e122c364850b0d9901562cb8433156226d42ba86c3128a0154429408580ce2ac2002c48509c20c3c101800504ce09ac35583250b1a095c10a821304ca1a5c38381bb0866021426587050932122c269851b0afa15ec089854f13ce14940ae809905220fbc2a642918b5e082410580230e0a1264243848507aa0a441ac837f097a12e41158aa314ce0aa415d83650de10a4637e8297052215c41e743d585420f522a6c7070916121c25c837f06b20a5c1da83cf0a9a1bf2265c085000a09ac2c6821104ce1aac2d784850516132426582e1073e0c62042c00504d6163434b82110b5e0c3c242816902da02141e084c88b1b1634002826b04ce1aac0fd8697010a164611e8284810b00141358705172e1c1c24583250dee099c355830f02da058c1038a5b08660214269857f09de0ed422a85af0412082c179843b0852070c011829f150e0c222c6c00504d6099c4dd86aa8ae3299c55145518746008a192c00504d60c3c13386ab171208441644005972e1af435f826f0d320c3c19286af086226d44d089df0d621ae45b786870d66096c00243258d7e09bc34c8b970d7a11542ca830f0412082c179843b08521a1c0e1825b0866008c26b8575128a26d44ef86b10d720c9404e82b916550c3e18785510ae209c42c5c2690d7d15c6341826b0ce11546187842d090a25ca216c42d04da09a434c442d8cde099c338430f840e121433986ad04e609dc05989730da1052619e8a5113ad042e2168335066e0c3c09481ff0515039e08580c301cd001e01d8006827f04fc0a4446188c2154223ac4750ae116060be81928af32c6439d457395ba0d622b8c4ff0eed) (ReplayFast.packedGroup 6 0x5bc538826115560a24210842506f21e4411d882b060e0d7c43c840708d5084e103816f14e2098455582890842109421381c7038a0de40cc823b0402084c1af846b170e0adc2a842138be206fe13a8610836b007c54b801f001606d40b7826114be2a9c089821310ba1f0c3c182e7151606fa109c33d075214fc2bf824304c61d4c10987ca84c706fc3c7848b0b0a0ebc3bc42438efe2184109c48b0f0906fe17384330f0a156423c853d0ac506d60b78a7104c2297c55381b50226090c0df821310762c4a109c7bb0ef6084c54e885884870cf45378a1b0a7a098c173844904861d442198996848709d4121876284c71ef413a87ec848710cc2ac421390b6097c3bd41e988b607b20e7c2e705ca203a00fc00b0762007a0dfc493093e1fda0c6c1bf031906f64fe820882ff11641598401168904de24584b8803f04dc005816f06560f2c22985d3075e0e5c1cd835300e60c1c1c383e70a360df418a83ff0586007c0554137933e002c0de813702fe21bc431884b0816045c2a0851f101a0b2412b8b91128d05fe0bf882f104a0cf431481fb17122df411d823910320d7c26c89cf08e6189429e81e907de024c2a9856705360ff40b2417f859207ec5c48b7d0476085c3f387ef039e0b942248b310a7e09ac3b2841b100d04de09b82131062209c4eb853f0afe14f4164817f04ae0d0c4244213859207ec5c48b7d04ae08f411d8217039e084c2e6881c842729bc27c8009107904de08b821304ba0b240fd8b8916fa08f411d8217039e04dc3fc88510f0621a410289a50376264209bc11704ba0cf41318481109a1dfc09b8b3a8427084c12e8b89047a210c27a85368427045c5378a1b04d614fc5368b89047a1d8a0e7c455086e2d8c4a88b730bba00ec30c41bd837a073c42587b304ea1f720e7c1bd13fa28043e641bd839e06f41098831104e21244eb848b0a7e15fc3c287768427084c40e87a900aa1db2109c7d914de1ff441141bd8426090c3e1885d10da1134173848b037a10cc3c142438486275c29f8a6d09961e3a121c8610916090c0fc877e848712943f8421384ba1734109826f0f75084e537826f0f79073e0058491039e20c441389d70a7a14fc2bf817f82fe097c3bb417f8c5a289441f888d001a090c3bb829702fe0f5c40d41cf8922073c3d482750fa5073e248816f0a46275c29e853f0a5a143c2bf81cf04261eb4247878509fd084e2f1888d04861d2c14b87a50866084a0e7c275086a17e451287d7001a090c3aa817f039e1f3a291c7a704ea1f42248c523092214ae3e182670ff11246295840b0a7e29b4248452b8f7e099c3f845238a4609bc13587968a470e64556852304de08f426683ef081614f4135855305361e72291c26f04d61e52283c26b0f4113e640b880f09eb20d40338ac089970974205853f0afe2b02252c205094a107a240c25d040a129419e811713ae25d44a384810376122c3c7441f93b215ea1a1c48b1412275a131c7f11012098c4eb400b933e002a007ca7106862a02005c00b001e1bdc3738a9714be1a840898b66801f1534005c00f1606003c52f800b001e107c4338113067a1e2443b826114e2132c1d482f10a7e122c2bf8784870b070422a81fb14720e12265caa1140608f42c8817915e1107e5cb85f3001e2a5c52f8113083e185412f860e883f132c27a841f10c913d64e28aca89971e1c3a6844b13a1107e43a85751596183a205c1170de5003e5cb800e83ab027429185dc801f107c0ea88390016003c556840a883f07543d584f9107107560ea85d6881b11540fd8b2083ab103412e841f03aa0bc220fc40d04ba107c2be84cb001a2234571817f052e21541eb87888997200420f857b10ce12941028871091e276220fca2510e22b8c55d8854881b107c27a800b001e102e0fd8455047a1334145840b081a2dac0b4815502a615ba20fc00b155a003e20f82f08017267c005800f16061532007c00b001e184c178400b8016132c59f85e889ef122c57d8ac08997003c0f78a0f0016046a20fc4cb04d6107c2f544cb905229bc41b4423892614aa20fca6f0fe50fae25282050ac1098e29f857f1449049e4668907024e23fa0c5c48515d105160c58ae4826f14fc53641358822135a08dc353026503862af89028147141c09b81351111003e1cf80a30016038417084c1001e02de265815c814703840058b3701460e7c0ff8263070d028e070800b166e05140ad815d020603ac05b80170236028a0a2c0e1001605140fd8b4e82370e7c1ce831881c3002c07084c505150386005811b021e0904070800708e503860ae80e102bd046e145800b821a002c08d8511079e0a0423943d9890e186a08dc10d02da002c12083ad05021314261839d057e04a41f5803b0cb2079c1ec81d30bc9002e086811b0a22030c16e8a130016107c0a985ff08461884183442384c20a1220fc69f060e0f042368ac30991002e08d85111426002c0fd84fc8017043408d80c30a220b7420f81531426002c27b84fd008e159c5aa400b8876002c2ee84fc883f046c28882dd172e284c061810d0d3e0c1c1e083b51726115427e40a98152152a048c0450121046e4cf811a870f114c2e9841f0f8a0e1a08dc16d021a108c30181530bfe046c1e786210781046e0b684230c06046c08e810d08e6107c13f81ff161a0eb43158ad90a9e)))) (q (q (ReplayFast.packedGroup 6 0xf41aec94106ba24f2186c03f00762d82132c30d123d02360468b970b55072e2248264811b023434f81cb0b4a267c2d7811314fd0236046804b009200ec01e858f02ea050a046c08d02de2cdc046c58f008200ec511859d133e00ec20e85ff1176023419b41cb933e16bc0208039089e169c0e5848b160a16821ccc03b073108be13783368207279417089bd034e12c422c850506822e040818065080a0c5c5998097045d10161a08b810206279425884590a0a0b844de81a7065a0192186c8b1061a248a1fbc005160d016e2698adb098d00de05a80c1065a114c02d805d063a0af401b42b3856604421dfc0b5173d0d8e21c836281ab12bc06a439387260db454843ab8756267c3a143ab87561cc41df8a970e2d0f561a08a80879709841038570877f09d439143ab84d61c8a105c20b043d085610a848887532b9c0b043a385be159a068c0d102a22a1206cc0d916810e6e2d68696837322cc496830d125505ce0dc88a282e305cc0b88064873300f409f439792fe05dc0228b44872b0e6c1cb83068727035428b40038346000a0c1c37b001500360c1800c871f2e5c2f543698b320da41d8884e86d30e3c40883690fc209a439e438f86d21f8439e8a9704e61eda1b4c4cf0b320edc4cf80950da90d1e2558b0681e714fc277853514360efc1dd80f306c10cde19b899f0d550cde1fb8128866b102c21a400393ea000a192c4ab047a2a84264839507810c461c78393060d0c3e2458a3c839f2c6459641a9832e07aa0a3c48b07de28f2094c4df0d5a09bc34c411187aa1284091873a81f70e6403e40e584b61c4203ec3b100f9028e1b4812680fb267c03e40a184f6093203ec0a100fa1c1c1e583af01460d040d4832481470cac3718449074501f61d783cb014601f419a80e506be0c1c11c828a80fb01f405083cb01f60cac207801b061d03ee19086db0de20cdc19a856b0a7a14b42a18297094a0d1c09480df0ae5028e03e80a1079604440518337066a0cac07d84708223028c195840f00361242051c1210d061b4408c890280fb02841e5848100fa0cac00d840f152e138a03ec07d094902861d783cb076e044405080a30242240c08ac115022e1ce2050c0a30796073c0a3832b01421cfc05f89cd0e1d02861e58337090220cc2ff8a470141073e1db84810129051e051885707960c843a38115066e0cac4318b130a7a14bc54987cd0bfe02fc3c88a471109028e1d783cb076e028c088c09501ca0cd41af8307047228a2072c0e501be08ec08840a387960c84051812109fe0a3420281470752240c08b89b70e55051e08a846f11ea09c40e788230756112429e852f028e0c42202c0a3080a048448144ff80360f2a051c0a3079512061a081a995020cdc19a81a9067f08e411d835e8147098419f8a81066e0cd40d480bf04722634051407d847a01f4266428d86560f2a0d4c26109320a3457880df03510cfe1a78369067d01f624082610b26037c03e44f98a061bba271c6bb09bf09ac29844d98926127c35d44cb8a92137a252c6f10e0e1b6c4ee870481df1084212846a814305042b280ef01da005c02c80a089330984544448184c217f2226c25f089911c62408491091613442ba8945106a16ea207c48b08e220d42c384ed1486103a248c67f04e21b32240c43308621a2a238c6dd13ba1b4a08ecb0d023911be249848b129a2c7a226c25d0e1910d642382590f19106e12f871088271e1420b440f8db629bc36a440b84be09743ba440793ba19e2202c1150af10e8e36c82fb0ddd0c3e366826b0d7502ce26e8601152e02ca159c4dd0b6d02260458b3900b60222048c4930b05022656280890116079c00c809082cf162c368410b8576059a00dc3a10215005600d8014824704ec271406180c2048a0c6c45b0319005600a83a282d705bc0b5412380c60c3a062c0c505ba048a0dec9fb037a281205ec0bd0566022a1d4c3a90e41100e0908acf131d100612c825f0e710fb60338aca87d30dc42ee40cb920223c449780cb12490f9e0ff833287af1634115837c87531cb416bc26b0e8108d6100842508420c1c30c846b05ae0f420f9c19b03e6144c11a40318062261a0a0c1410c2d04b644188d7025a22f21b3c3670932127c3a243678e4e124c394412b84be105a093c12706ce04ac461431d88e60c74238438788e211cc227840e853f0ed41ab8b48823b0a7c08e802286fb08c448a4369810e028a1b3c597025e23da095c12b117d0d0e4808897025a234a168c7630eea099c3a842b7808205b40b482b707ba0b44239431f95ce179a0b3c167031d065e2108a1880db01b42f3416782ce065a18ac405045608a446e426384c61f3217fc43b08de0c22176c36906cd0b9622b82ed06110b26200840285872c3457042b991fa232c0968892856702f417f42a3919223ec0968890852b156c09e856908262e3a141c43308fd09961738264826b04d4028c33d00a1098e28387b28487268c20b4213886e0a8a09ac13513a102a648d8933117602a447941b5876206d422e80958016007c0da816f166e09840cc8a71038e07140118aa7084e10941038a9713c60254259800e812b2cdc15c83ed07d20c7c18a8483012a11a414a8ad5050608ec16d407388a62b9c4678072836b267c00f8a97036a007c005821310de218c4eb88630f9a0b9c29e866d040e) (q (ReplayFast.packedGroup 6 0x2c345388207043a08d424d417f82fe066613f893500061afc152818b00061a1c35e843314be2a5c0898337089626e20c5c6ad0d7a096c34340b9835e02e20bfc27f126a000c098c13104ba1eba098c75504be1f7208ec131120501c618a825d04c5000e0fd8002800b0d041c582b50521000e08e800500e209fc1408003054a24d41eb8b0f06f60c9c135827500a10476581811c81cb0a54266400580e2041406e827f01820a040728175126a0a940bf815107ae076c1a48a71000a08744bf83f302f905fe152827f126a037407280c100e204140ba828114be2be40028379043a0b6c135893502fa2be434486cf086626d4361817f031625fc1eb417d95f217841ca85ad0d9a10cc4da8a6f0b760c9409c809d056205f20c5c93515f22c3c0aa85e10b5a001421989b506f216ec16d836f02fb0ca418b411d80e2041401f80c101ba05d413f8199023a0944097c29d076903964b1807104fe0a041bd8b0f07ae149c4bf821c817325bc1794071831609fc140893500e20f5c06880b9025e23e411488fa81730a0413f860a80e309fc072818b03b601c405c824d041607ec09cc33709be0e8205cc17d03f60aea038c0c102d20d240d1827f126a0a0409c8003043e089454481d9085e0784242898b00c225bc1fc807101720cd2105c1a30502258c21741f581a209ca0ecc27f050218c408f85fc81cb09fc0608281073203940fa893504160344542801701a6027c127891511f622d412381d900a1082e140827f073203940fa837d11d107d615d897b161a258c0efc4b70221039613f893503ea07441cc827f0502082c10f8a8905e6121421e897301ca23a4118891503be22d40a786cb089a00121ccc1fb07310396134826b01ca1d1a1ccc22b04fe0a04001820b0b19062e0c58281045223220c5c8c5073209fc14080c101fe0d240d18003043e10bc242848703160ad403083728743099c3684399917a0a042e342a584fe276a128cb2304a109ce127820f1509082e066820b150903760b783a1050209fc152839901ba07ec201816f14be0cdc02d842d04e61ab21d0c28104fe0a941cc80dd076207ec0b7840314be24d44cf8111056617dc25b825d0e3d0e6610f8487078a0d62152c35705490e562f085fb15f10a9613f8281035e0bcc152817086db1004387432794b61ddc12e879081ab03a406a80ec80e70b842b3405980e601641538b4914ee1a7216fc5c1066d01ce153843f0aba247403982df064e00e2039c43f00e6115a1b1c36d160d0d8602f89c101fe1404542407f82b201fa1afc6b5133e1bdc26f8a97133e15321a2c4a907f6132219fc16f00f90cce5b786b8865b1b44512857b091e0cf41f586be844f122c199855b07de0cb424b8381097a13442bd857f083e279c11380f28667122c2b489ad09da27ac4ea432d886210ac36d855d0df90c963628b850de22e5c37783330dda122c196868f086606ec524857d08ba138436e84ad06490cce5c28a130de10cb65cb86ef097e1b12192c4450dd50c8e0cc811c859f0f1c03e41a9868a083c244409785d22a0a047c08d065a025c04789850351089e113836080a30b3c028848b062a1ea44cf8b050f690c56167831506f61ed218ac0510926122c1d3833b062a1eb421589a3136a15d43d3894513be0c660b2810382062bd218ac337062a2bbc278431580a220d44ef87a716ae0592028c7b100a21ea419187b3063215d44a289c314261ed44ab83148647276c1a3821114650c6602887a90f62268c28587ac862b277c2e887a680a30b3c19b87b114261ed424e8051159a1d2a167cb970f65039e0cb80e708d90aae25484c882070af408142958402023202dc05b0d060a5440a8336852b016c341867104d62a5c33941dd89160a5202dc9630cfa0dec33c81dd094e13a402d85390ced07761bd867912c619f40ee867705560c5449e8943059e0c620eecb970d02077433a867f06f6101a18cc3d107e10c5633c867d0cee2b6c29c401180220e520b8c01102e10c4e008836286230044192430d80220cfa183c011062101f6008807c81f7004407d411d80220472062c011018908d6008823485c700441f340e78022039a164c01105910b6e00883dc801f004400741d380220f620dfc01116ed06de00881b68363004419940db8022036a0c3c0110aa1006e008801a82d700441d0413f8022110202bc01100ad00be008802e823f00440d8408d80220f0203dc01102d50196008835e809f004416d404d802228ea025c01106450126008831880830044189403f80220c1a01ec01105c500ee008898c80470044011403980220192009c07b023d0046008804d078e004402683c50022010401d8a23008200f41ba803b10e6101431e40118096012402681750026004401c82610a4100e60df804b009201340ba899f007e00ec01c804f0502079c493869f03a6044c2fa84230bd9013e0df808d061a013c12f899f0b92176c13a85c4809f00f401f803b062a177c45d81d9122d00e604681bf008200e4186804f04be24d2027c03f0b9217540c385c4809b01340088013166e047a026c03b007a2dd4025804d0092013c4cf8399027e139a1cccb75073216cc01d826b04ea16d42ff85b084db095c2e641bf972e267c01d826d0bfe17c40df866c84db004c0088125172e1a7c18685f10c5209b42df44058082) (ReplayFast.packedGroup 6 0xd5400a802d05da0314260888d08da130c00c40c58a2202da026c98f084a2c3416e8207043e088c08780c5035600e40328007030a030c59083a50b520132059cb97047203f4059805a81fb12d413e89350006137416d80fd02fa04c207eca5f152e29c4119833702f6170207bc60102cd03ce0f382de81bf023423940bf84be016a052c57b0b12252a040c003124d01e60e1807903ca07b2022c18f008a266203bc14300b500fe21d830880330b0c2cf8b00802700640098003026500660018b2901c2004e0018b970032004c00883530756037c1da82e30771004e009800314be00fc1db807d060e007a01fcb970026000c0fd803f017e119c232815d053e2c6a01fc013000607ec100803f02ba0d5c1da843b05c900fe0018b3e8027000c1a9807d165207ec100801302ae2c9c5a7803b972e0a7a009c00306a601f400c81fb00260eac4cf8b97007e09ec01d84fc807f000c1a9807d002607ec4cf80dd04c213f201dc00306a601f4594815f01fa00fc09783228027000c1a9807d03fe08041dc801300762e5c19783b48027000c1a983b908ce119423480cf1652004c0af8aab01fa0b8c44c855703f601040404019803204ec0fd8b27000607c200cc0030282004409d81fb0402027c0528019002e01dc189869d07690046001801100f9020616880810fca1ee41338816809f07fc100823b009e11aa056c0410515026e05880ad1129025e366825b0e05021607b8514805f00bc4cf8085012e1a5c04d80e5952e003419b409b875e0d7c382848b156215f42a98a97066e1afc11386f101361c0425183ef0aba2a8a04bc3b3005e267c3834085805e0ebc1af83b3010a1c1c04b832501ca1c0c24b838108ba1b8c4eb861f029214ec37f82a90a4a2b4c1f286fb07de12342ad40e5805e0ecc0428707094e025c192869508ba1b8c17389d70a7a2b8c37d897310560cda04bc3b3010a00bc1bd8706810b00bc1d7835f0766021404b80e501e62adc34b87050dca10cc0dd8ac105ce04642be8b430de21c0425883f681e7039404b8085075e0d7c091843304b604d4192833d02c6122c5608497070215fc5b4820501e5058e192847f0dc104d60dd825b086628fc19b813500aa1b8209aca3f066e2b04133857d0a1a1ac2091c0e5010a0ebc1af86930d1a04641bd868e8233122c0ee8aff07de15742e540e5954a021401783b3064a284c55b869705061b9204bc085005e1a2436886c3012e284c36640978866122c57f837b06490216042802f08ba1b42042c3af005e021404b830b06be0bd412d80e500b611743828ac1044e15f437885530682040c3808059092a2a8c37e884503120f6c5a8833681cb06ec12d811912ea1064124853f08f615fc0fc409788ba1a5a042c02f010a117435f408580b200bc042845d0df9021601783b3010a0cdc13384e90da102164bc8ab7154a0cb4378402f81ca048c042802f0d1210cc4da86c316ca137a017c085005e048c09a81630d1a016404b841682c726d457185ca826b00bc5718123010a10cc04b89b5005e1b7c09a86e90222095c1e58b0d035a126c2e741358956092c1a381a9041a008c0e3869c812f127c2478a9f02c6137a042c02f0246021419b80970d0e015435880590d6e123c4d18b050aea1acc4a2834713be08345ac86b8812f0394356408581ca1ab409181c10d0e10cc4da8096805f048c072802f0d0e021419b8433136a1ab40e080978d3a1ac2042c44b0d76122c0428a36805f048c24f81350b5a1a4c245894d08fa044c21d84df0382115404b802f0d1a09b4129413589be0394091843304ee016c09a81c1136a05fc34e86e082ff127c091848b153e058e0898384826b26d45a886c282470ecc09a83b302461c0c07286cf038210ec22a869d005e1b8c12a81130395048e1d980e50d9e0ecc091813589be1af2091c43b0766025c22a802f0dc60d1c27c40e587661dcc13580e5048a0ecc138805b0d621a1c098822f159604442ba8325128a2dbc4ef86b88223127409a40e5876609ac12281310b9902f6571824280870e4419f400d847a037402080bd08e605fc11e8041051608f41308041017a11cc2668111154a17641bf832104ae284c5cb82db001a039412b8275089609bc3ee87d30fae172c247804281cb039435f87df0ff2062c2ba89c3162903960b1800b01ca151c1de411180820a2c00d8a5c817b098450981d1024602f4088418b901a289440440bd84c2048c13780bd04ea1c7a091c041047a04fc14540e589da099c4258a25107d02f65098122817306f410440418172000c10081ff0082166205cc23d0876039405c846508d20c0417e84c9111a10a42428179044102e60ff823d01ca126405c8003040201040c58463017a030409083b901560d7a0c5c0c10999039611e81ff0402037c06080e4817308040ff80c1000608040ff823d008202e400584cd08d20ee2098c131031506be00182b6834704ec159419983420e5a030c2eb15e5017602e806082ff0f0c16740dd81ba0a1201ec03d036d0376001828681830e741cf80388083010403e40b984020c42001c0b9018209fc557893500060a9409840c184fe02e4557893500062e5c0c540b9833209fc49a8003017204c4140817f018203745cf827f151102e6140827f02fe030406e8b9f017105fe0b481a3172e05fa0d1c27f0502))) (q (q (ReplayFast.packedGroup 6 0x11e520826f0d620cdc138804700b5014603d835f00a203ec028807b02d60d7a079c4a905921322028c07b06be01440b7899f0da2080c366807d0712181a028c99f00a2080c366848b00f60d7c36883af0d8216144d0832513be1424079816480a3080c03d835f0d86267c36889b7075e0142079cb6f01ee016a03dc3b70095015602a845f01e501563e080f300f611743c0805510b103ce43680f30a6e20b2079c86d0a322a5c3e040ef935a13b44ca404980920a2a075c0190241008e243820f07a6008a02bc013051501463e7805106d2267c40d805701de189c409405180a2205c077881301d6267c40d8057091e127c1d3829306760c62028c0eb133e206c13a805101e6011e020809d03aa0fec02340ef81de205c075845300822c82077c99f103603ac07783f5081209d402881fb08c203ce13b872a81df015c3b48433133e206c24580ef02ca110c2bb8a3681df03ac02b848b133e206c4f28b0506d103ae40786c1133e206c02b85cd00ae097c3b440dd80b2089c3824007961a063c06e80eb11d6238c46f88e7039a08a400340eb829e22c445988b7039a08ac00340dd9102053c43d40af889a02ba067c2e1021e00e2062cb97156d02f65cb839481732e5c09840b3972e0452057cb9706d902965cb85e081472e5c19a40a1972e02e204bcb970c1902565cb82ac811b2e5c412407b972e21aa03ccb970d7901665cb870680af2e5c40c4053871201f200cc2610031001e5cb80070eba267c3b3805308921d6419584430ec2104402b876503f611cc1f783fb07fa0ffc3b18171092601f41bf830e80a7015c003875d00a62df43ab405380a61d6c4cf82fb0ecd014e5cb899f0ece001c3ae876515661d8c245849300b2014c3ab4059800e1d745be8057933e1d9c3a4805704f21c2a02bcb97000e1d744cf87670eca05bc02c875906560a341bf80fb0ec6124c537875b00ae01ec2e5814680b32e5c4cf8767000e1d743b289b7075e1d5a003c00706f601e2003cb970ece1d94003875b011a1d8c2458493153e044c02c87590b9a297c0984059972e0d043b281030ec2277c2c389a109da1d5c4d18059082d02365cb87670eca001c3ad808d0eb228d43b089df0b0e268427680bd0ead02365cb8765136a26dc04685ca800f1d9c003870b172e1d945378b0502221d8c2478257082e223415083230261001e5cb87670eca17bc1388a6f160a04443ac87550ec6123c12b8453082e001c1094079972e1d6c3b280970eae02543ac811900f1025e5cb876513ba16143b1848f0aaa105a04ac75b00f22e5c3b281fd03b9023657187568117001402f402f805e1a2a03cca130ec500a61478028804311cc16a83e3034e0b0418e8021032101c60688ad700f9009626a84d708f211ec20a8025049101ae08784c5079d012e5cb8078803f007c002c06b01ba0254035805d000605a40b6804b047200b40458065126a01c400285c0811701ac02e83d50646263c24182af084e282c1ba407186f62e5c038404b812a022c035893500060dec02e816902da03cc04682bf124e073407985b910fa07240eb8177066e012c5884095811601ac49a8003124e0dec02e816d0a8a297c2dc8533011a073444382470d9a02cc368408d8d2e02cc349408b80d608f406e4079805e0ed2002c005032901ae001827d00ba249c1ad813b11e624cc018c22b01ea00c2032c1e700ca011a02ec07902aa000c02e81e702a205b42e0833714be014403580dd06f602341d9847501160964294821b05710236038893480f30554001805d03ce05440b4816d0b820cdc0758017161e26042f3405d80ba01ae0a8827d02aa000c09d89271176240c49981d700d6066c27d40658746189202ec05d00ca01740a8800302da01e40c781a501b901e64fa859b134e0d92032c9630b45017603280dc80970dc422d818d09620ad403c805d00960dca032c155000605440b68065011a07a449a8a7702390236588859b0a6501de02884f30f91019606e815502a2000c22f89c906e2136c11e839b126a025c0598ab6809f0194027880900ee2014249848b0d6e2a7c089811714be1f5a03bc04d154a1fd2027c04d06f61fd2026cb97100e01340278809093a18143048077100a122c1c080a514d60eec539852501f202bc25c84bd059a067c2754077972e201c02788090d6e127403b87d704ba09c4392823d082e13940568443027e0aac4014077972e201c35b812b04c224d2027cb97100e284c402848b011a0fbc027832100ee151c27684130d6d02365cb88070b9604f40264077809a284c5c58804809f284c4028b97100e25844ee87e2809b1fec0268725133e0d6c1d880950d6d013602683b1100d01360278809009a284c402404d8916013c404804d0b0a1f8a026c451009a0cc2032cb97100d013e13c879b152e09c43eb404d80261ada00cc019002a065c4c7401981ba08040268015040e06fc0508421084a03bc54d804f05aa033c00c404d840e087c11180a1047608d40bc401593b6081c06e837904760c3400a402d847608e401c401583620ed2003c007047e2a240828aa8800f08f400a8007011a133200ac0c31551001e103835312aa0b741038353043e043c11181ab0072030c0038065002a0e941b180a300ed006621381c7038a061a00ac207166a263c54d8323084e071c0268109069a) (ReplayFast.packedGroup 6 0x5c23681448067009c0b6805d0b7100b609f84cc80570edc0da4023809200b404980c702ba16a406c400d8b3200340c18022801b0bc41c7802b107211bc00687d50066207c04b85cc80672d4413a8076805700ac178838f04ba2b042ba89c309fa2d44598851c80530d4c1dc4025842e2962010c009012a097c12c808c803714ac4184015903a1fa4135885c801f00340388a4c801300cc00480190149002600d800900520084048800f079a0152007c02900422c14008801b0012008426e848f09161be400a8025001d00a600d80e50011006e010803500a209ac01a802100360144138800d006e136426e802916be277c19985ba8053008426e80510b0e00a407740378252008201ac0350e6a008413c800c806b008401a84d9152e297c19b81130896132a010c021006700641bd80088043012c00c8051006610b401b87050916008454b8051018a00cc58c88d8806f039400d40358086012a012cb4b0965008e0908002802f0ffc1fe80388007008c0668003063e240c012800c8007267c00180231206003401a8017004900d6006803500a1008e48180230019005e00b81c1006d00d613881ce800700342b28003072601f200ec59906820d6418083b88007012c01a8003019a00340a08ae70155000e01a801d03ea007401a800704fa00f41bb81d31382017c17b8003019a0d642cc8305054e0e1a00ec03501fe0d8402f80d50006003407680e9003a034c584819303ce068a01ac035001a16f41df8ae70bce012a01ecac7004d00de0688b9d150900d62b2815b001900be0088288804b053445d402196fa1b6a00dc00909560132006c00d133e006c39d8261001a011c49a841b00b5006e122800d133e1ca4023805b04ba1c440dd8acd0aea25940e78946801b006c00680470222173407780210082161c2ba89df138611f40898a5f0e3e1cbc0b2849f06822de415e8b5707f60fbc3998737020213dc14b837f14620334148401b801a006c023400d805e011c54b800d017e1c22006c00d005e2a5c02384dd06ce00942458718804b0f24023402181de161c012401b8036016a00fc01f004100561308014806705bc0298008802706c42cc40118022004a014c2450179009e009828a80430014004401780ba02d45428017013d004e009804a800f001c00283c50006013c086838d0ada05d402f80b5006e009c0408625004222ec479814f01510086239819500420f840f14027800e0dac0868005078a15b40ba80b5009e02ec053808100662264499893f127a22ec066802703360b2c0eb808511a9008e0a588f2800f00041e2804a8003008c1e2800115b20b4c0278353000e0b64163810d079e0c0c17a805d0006249c46a8595127e24ec49e8035033a02c4014400180020164003805d06a605b4011804f021a0584036809901e6134c1a580c100c2060401e400186a6001c0b6805d008a013c09d81530006000202cc003145e008a022c04f021a01cc022819903420eb2022c62f0441008e1e28598800f0f140868175016a15b4003802308b20c6c1748598804704342b68175016a270417785810b31001e00383c501c60164548804f06a612d41a583510b32008c1a284d280470bd4020810d078a05d405d80b5014e017c2b68003009e0f4c03381b902e622740118069033601ac0648adf03ee08dc022822d1231001e1a5800300b20f140718a91021a05d405a805f06a615b405d80790b86008c56f8045009e0d442cc82f902b207ac03d8a7d000d01ee0018aeb05fd008e1e283510b3201fc06d820d004501e61e2810d02ea02ec1a989a90bcd0166090805880d703d407888c680cf000c47188b104ca053c0204059878a04340ba80bb06a6179a027c3c5021a013c06182dd0072090402782dd15b2030c086808b0071013e086804f15720164239404f800a019c0b6804e80cf2b6400185d880b306cc06782e100d6047c1bd80e7016a189416d827d126a29c40ef80b8809f090406040478032016c09080b31205010600c872d0e420b5c22f87150e42099c396402f815e016a012c4d509ae11dc4a4401b822e188c041802480130c94028804f0036096c1f680470012267c52085ba8037267c1cd4009809e006c004802f13ba1a4a004c041075e0cac0278047093a0144137825b066e07ec004892708e609ac24583ef149215ec292813709760dfc1c1807d03e62b2404d404f933e029200dc01b0081011e4cf86bf00820144134807b00b501060208089133e0144033804f008e123c02c40678d7609ac382404f801a103419b40478dfa09ac02740418112267c0288041066e019c03c8047001a1c1203cc99f017a0142033c089001a1a4a020c99f0736267c02880bd00a202244cf80470e0a1afc02684a9047a0102023c26b0d7601e40238067149102264cf84b5014a29bc06e835e80f705bc4cf813903f62df45c4808904720c3403e8473018e033a020c455008209a405683e900b605a40b6809d027e037c2668b930671006e00d804100f611ca004c05116ca0cac0fd89cf08e610dc03d86930dae1be412d800880f701340b584c100f9013602680511426016602c826b00f101360268aa506490136509804d13f21bf40068337047a27dc4d18a1307f61c041f7845506b601042be8553053627cc04786e4809b014413580470b0e13b44d189f90099)) (q (ReplayFast.packedGroup 4 0x11cc2cc8351069600fc03780d713022bac0f7400d8016000400180870235002e00080070006002c03a8125001a166418083de80170004005800f000e001400982190476007405b40138002015a006c0010772002e000800f000e0034552800a800b00bc000c0030242000c0688011027605b40b48153002a10ec000827d010201940018ae1021602a2000c00302a6005446780050002004c4cf8113126a031405181cb004100560b78598802708f4016400f81d6000a003c0030052003a001c0030036004c11e80ad04fa001c0164013803e006c00b801304fa001c5388027002a0034001808105460d0c09d816900ba00d41c080310259009e013801e8053014c015401b8026179c00d8027800601741d44017803e005c00985e6803f004c070401b8026049a00bc0bb14ed004e009800306a60cfa00ac16f0005004e0018353002a086410d80130502297c11c899f00ba05b400281af124e24d41ae85b90392031405c826b0ed9004e00a8a5f047a003401480150472041c0094015802a00cc299401586a6009c0828033006a297c016801f000a05b402e899f0022095c0658381002e028400d84f50076005200bc10508aa00dc00b84b3069e085201bcb930b3100d652f802d000a05b402e899f002201540b0835d053206bc04e8063058a) (ReplayFast.packedGroup 1 0x90032002c000800f000a00440018ae1001a001c009823b042211cc2ec82ed00460d442238024800f00340058001000e001400880030a36)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16028 : (runProg 6 (evenMask 217) (s16028,get4 s16028 0) p16028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h86 h90 h91 h95 h96 h106 h109 h111 h120 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u31 := (R (R (R (R (R Z7795 u47 47) u64 64) u95 95) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s16028 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5493 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u120 (R u96 Z1228 96) 120),Z2700,(R Z4342 u91 91)⟩,⟨⟨Z248,(R (R Z6761 u47 47) u111 111),Z248,Z248⟩,(R u96 Z1649 96),(R (R u57 (R Z2929 u49 49) 57) u61 61),(R Z4749 u78 78)⟩,⟨⟨(R u68 Z580 68),(R (R Z7391 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u110 Z1961 110),Z3422,(R Z4897 u78 78)⟩,⟨(R u90 Z892 90),Z2248,Z3879,(R Z5162 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5537,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u90 Z1338 90) u122 122),(R u117 Z2741 117),Z4402⟩,⟨⟨Z329,Z6902,Z329,Z329⟩,(R u106 Z1746 106),(R u57 Z3013 57),(R Z4777 u78 78)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z7672 u64 64) u128 128),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z2030,Z3613,(R Z4955 u91 91)⟩,⟨(R u68 Z999 68),Z2285,(R Z4016 u78 78),(R Z5220 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5578,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u96 Z1438 96),Z2806,Z4530⟩,⟨⟨(R u68 Z377 68),(R (R Z7079 u47 47) u111 111),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1814,Z3086,(R Z4814 u78 78)⟩,⟨⟨(R u31 Z708 31),(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),(R u31 Z708 31),(R u31 Z708 31)⟩,(R u121 (R u106 Z2112 106) 121),Z3741,Z5011⟩,⟨(R u117 Z1064 117),(R (R (R Z2478 u46 46) u47 47) u64 64),Z4118,Z5282⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5751,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u96 (R u90 Z1527 90) 96),(R u117 Z2848 117),Z4686⟩,⟨⟨Z514,(R (R Z7226 u64 64) u128 128),Z514,Z514⟩,(R u68 Z1864 68),(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z4856 u78 78)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z2212 u47 47),Z3837,(R (R Z5097 u86 86) u91 91)⟩,⟨Z1162,Z2648,Z4198,(R Z5445 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5498 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u121 (R u90 Z1270 90) 121),(R u120 Z2705 120),(R Z4347 u91 91)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z6790 u47 47) u111 111),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1973,Z3469,(R Z4904 u86 86)⟩,⟨Z938,(R u106 Z2269 106),Z3883,(R Z5177 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5552,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u31 Z1346 31),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4416⟩,⟨⟨(R u4 Z340 4),(R (R Z6931 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1765,(R u121 Z3027 121),(R Z4782 u78 78)⟩,⟨⟨Z654,(R (R Z7687 u64 64) u128 128),Z654,Z654⟩,(R u120 Z2062 120),Z3644,(R Z4965 u91 91)⟩,⟨(R u68 Z1008 68),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z4042 u78 78),Z5226⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5585,(R u68 Z160 68),(R u68 Z160 68)⟩,(R Z1472 u61 61),(R u53 Z2820 53),Z4550⟩,⟨⟨(R u1 Z389 1),(R (R Z7127 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u4 Z1822 4),(R (R Z3100 u122 122) u128 128),(R Z4820 u78 78)⟩,⟨Z716,(R u121 Z2125 121),Z3762,(R (R Z5058 u86 86) u91 91)⟩,⟨Z1087,Z2498,(R (R Z4132 u86 86) u91 91),Z5297⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5806,(R u1 Z181 1),(R u1 Z181 1)⟩,(R u31 Z1565 31),(R u120 Z2904 120),Z4726⟩,⟨⟨(R Z540 u91 91),(R (R Z7247 u64 64) u128 128),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u117 Z1900 117),(R (R (R Z3263 u95 95) u111 111) u125 125),(R Z4870 u78 78)⟩,⟨(R u96 Z790 96),Z2223,Z3859,(R Z5103 u86 86)⟩,⟨(R Z1177 u95 95),(R Z2662 u113 113),Z4234,(R Z5455 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5523,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1315 90),(R u53 Z2721 53),(R Z4364 u91 91)⟩,⟨⟨Z310,(R (R Z6838 u64 64) u128 128),Z310,Z310⟩,(R u65 Z1689 65),Z2999,(R (R Z4761 u78 78) u86 86)⟩,⟨⟨Z595,(R (R Z7577 u64 64) u128 128),Z595,Z595⟩,(R Z2001 u47 47),Z3545,(R Z4920 u86 86)⟩,⟨Z966,Z2274,(R (R Z3978 u78 78) u86 86),(R Z5192 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5558,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u31 Z1358 31),(R u53 Z2761 53),Z4486⟩,⟨⟨(R u4 Z353 4),(R (R Z6979 u47 47) u111 111),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1796,(R u121 Z3039 121),(R (R Z4802 u78 78) u91 91)⟩,⟨⟨Z660,(R (R Z7730 u47 47) u111 111),Z660,Z660⟩,(R u120 Z2070 120),Z3716,Z4972⟩,⟨(R u68 Z1015 68),(R u110 (R u106 Z2386 106) 110),Z4056,Z5232⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5679,(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1497 u95 95) u125 125),(R u120 (R u117 Z2834 117) 120),Z4614⟩,⟨⟨(R u65 Z424 65),(R (R Z7160 u47 47) u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u68 Z1851 68),(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z4825 u78 78)⟩,⟨Z732,(R u110 (R u106 Z2173 106) 110),Z3784,(R Z5070 u86 86)⟩,⟨Z1129,(R (R Z2607 u113 113) u122 122),(R Z4154 u86 86),(R Z5420 u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5842,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u31 Z1569 31),(R (R u120 Z2909 120) u128 128),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u4 Z548 4),(R (R Z7286 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u117 Z1913 117),Z3341,(R Z4875 u78 78)⟩,⟨(R u96 Z803 96),Z2235,Z3866,(R Z5109 u86 86)⟩,⟨(R Z1181 u95 95),Z2668,Z4248,(R Z5463 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5530,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u90 Z1326 90),(R u53 Z2735 53),Z4386⟩,⟨⟨Z321,(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),Z321,Z321⟩,Z1718,(R u57 Z3003 57),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u45 Z615 45),(R (R Z7615 u47 47) u111 111),(R u45 Z615 45),(R u45 Z615 45)⟩,Z2026,Z3586,Z4934⟩,⟨(R u4 Z976 4),(R u106 Z2280 106),(R Z4002 u78 78),(R Z5215 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5571,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u96 (R u90 Z1431 90) 96),(R u120 (R u117 Z2781 117) 120),Z4510⟩,⟨⟨(R u68 Z367 68),(R (R Z7013 u47 47) u111 111),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1803,(R Z3073 u64 64),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨Z669,(R (R Z7805 u47 47) u111 111),Z669,Z669⟩,Z2078,Z3735,Z4977⟩,⟨(R u53 Z1030 53),Z2472,Z4098,Z5255⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5722,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1508,(R u117 Z2844 117),Z4656⟩,⟨⟨(R u65 Z431 65),(R (R Z7199 u47 47) u111 111),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u68 Z1859 68),(R (R Z3183 u46 46) u61 61),(R Z4847 u78 78)⟩,⟨(R Z752 u95 95),(R (R u106 Z2186 106) u122 122),Z3808,(R (R Z5091 u86 86) u91 91)⟩,⟨(R u31 Z1146 31),Z2623,(R Z4186 u86 86),(R Z5426 u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5862,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u31 Z1573 31),(R u57 Z2917 57),(R Z4742 u78 78)⟩,⟨⟨(R u4 Z563 4),(R (R Z7331 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1948 u46 46),Z3373,(R Z4891 u78 78)⟩,⟨(R u65 Z843 65),Z2239,Z3875,(R Z5137 u86 86)⟩,⟨(R u96 Z1216 96),Z2695,(R Z4316 u91 91),(R Z5480 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5494 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1235,Z2701,(R Z4344 u91 91)⟩,⟨⟨Z249,(R (R Z6763 u64 64) u128 128),Z249,Z249⟩,(R u96 (R Z1653 u95 95) 96),(R u121 Z2937 121),(R Z4750 u78 78)⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u110 Z1965 110),Z3425,(R Z4901 u78 78)⟩,⟨(R u90 Z905 90),Z2252,Z3880,(R Z5164 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5539,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u90 Z1339 90) u122 122),(R u117 Z2744 117),Z4404⟩,⟨⟨Z330,(R (R Z6914 u47 47) u111 111),Z330,Z330⟩,Z1750,(R u57 Z3014 57),(R Z4778 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z7675 u47 47) u111 111),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z2032,Z3620,(R Z4959 u91 91)⟩,⟨(R u68 Z1002 68),Z2287,(R Z4026 u78 78),(R Z5221 u91 91)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z5579,(R u4 Z150 4),(R u4 Z150 4)⟩,(R u96 Z1439 96),(R u53 Z2817 53),Z4534⟩,⟨⟨(R u68 Z378 68),(R (R Z7081 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1815,Z3088,(R Z4815 u78 78)⟩,⟨⟨Z710,(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),Z710,Z710⟩,(R u121 (R u106 Z2117 106) 121),Z3756,Z5041⟩,⟨(R u117 Z1065 117),(R u110 Z2491 110),Z4120,Z5284⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5752,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u96 Z1530 96),(R u120 Z2892 120),Z4690⟩,⟨⟨Z518,(R (R Z7235 u47 47) u111 111),Z518,Z518⟩,(R u53 Z1874 53),(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4857 u78 78)⟩,⟨Z758,Z2213,Z3840,(R (R Z5099 u86 86) u91 91)⟩,⟨Z1165,Z2649,Z4200,(R Z5448 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5507 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 (R u90 Z1271 90) 121),(R u120 Z2709 120),(R Z4350 u91 91)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z6792 u64 64) u128 128),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u57 Z2947 57),(R (R Z4756 u78 78) u86 86)⟩,⟨⟨(R u68 Z589 68),Z7499,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1977,Z3501,(R (R Z4906 u86 86) u91 91)⟩,⟨Z950,(R u106 Z2270 106),Z3884,(R Z5182 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5554,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u31 Z1347 31),(R u53 Z2758 53),Z4418⟩,⟨⟨(R u4 Z345 4),(R (R Z6943 u47 47) u111 111),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1782,(R u121 Z3028 121),(R Z4783 u78 78)⟩,⟨⟨Z655,(R (R Z7715 u47 47) u111 111),Z655,Z655⟩,(R u120 Z2064 120),Z3671,Z4967⟩,⟨(R u68 Z1010 68),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z4044 u78 78),Z5228⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5586,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1479,(R u53 Z2821 53),Z4594⟩,⟨⟨(R u1 Z398 1),(R (R Z7134 u47 47) u111 111),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u4 Z1825 4),(R (R Z3101 u122 122) u128 128),(R Z4821 u78 78)⟩,⟨(R u31 Z717 31),(R u110 (R u106 Z2163 106) 110),Z3763,(R Z5059 u86 86)⟩,⟨Z1088,(R (R Z2505 u111 111) u128 128),(R Z4134 u86 86),Z5311⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5814,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u31 Z1566 31),(R (R u120 Z2906 120) u128 128),Z4730⟩,⟨⟨(R Z543 u91 91),(R (R Z7254 u47 47) u111 111),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u117 Z1903 117),Z3321,(R Z4871 u78 78)⟩,⟨Z791,Z2224,Z3860,(R Z5104 u86 86)⟩,⟨Z1178,(R Z2663 u113 113),Z4242,(R Z5457 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5526,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z1319 90),(R u53 Z2724 53),(R Z4366 u91 91)⟩,⟨⟨Z315,(R (R Z6845 u47 47) u111 111),Z315,Z315⟩,(R u65 Z1698 65),(R u57 Z3000 57),(R (R Z4765 u78 78) u86 86)⟩,⟨⟨Z599,Z7578,Z599,Z599⟩,Z2010,Z3547,Z4923⟩,⟨(R Z967 u91 91),Z2275,(R (R Z3990 u78 78) u91 91),(R Z5208 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5567,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1394,(R u53 Z2762 53),Z4490⟩,⟨⟨(R u68 Z361 68),(R (R Z6989 u47 47) u111 111),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1797,(R Z3050 u91 91),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z663,(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),Z663,Z663⟩,(R u120 Z2072 120),Z3719,Z4973⟩,⟨(R u68 Z1016 68),(R u110 (R u106 Z2391 106) 110),(R Z4064 u91 91),Z5233⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5690,(R u68 Z165 68),(R u68 Z165 68)⟩,(R Z1498 u125 125),(R u120 (R u117 Z2835 117) 120),Z4618⟩,⟨⟨(R u65 Z427 65),(R (R Z7166 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u68 Z1853 68),(R (R Z3180 u61 61) u64 64),(R Z4838 u78 78)⟩,⟨Z733,(R u110 (R u106 Z2175 106) 110),Z3789,(R Z5072 u86 86)⟩,⟨(R u31 Z1134 31),(R (R Z2608 u113 113) u122 122),(R Z4166 u86 86),(R Z5422 u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5850,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u31 Z1570 31),(R (R u120 Z2910 120) u128 128),(R Z4737 u78 78)⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1919 u109 109),Z3353,(R Z4886 u78 78)⟩,⟨(R u96 Z804 96),(R Z2236 u111 111),Z3868,(R Z5110 u86 86)⟩,⟨(R (R Z1207 u32 32) u56 56),Z2681,Z4250,(R Z5474 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5531,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u90 Z1328 90),(R (R u53 (R Z2736 u49 49) 53) u61 61),Z4394⟩,⟨⟨Z322,(R (R Z6883 u64 64) u128 128),Z322,Z322⟩,(R Z1734 u42 42),(R u57 Z3010 57),(R Z4770 u78 78)⟩,⟨⟨Z637,(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),Z637,Z637⟩,(R Z2027 u111 111),Z3589,Z4935⟩,⟨(R u4 Z987 4),(R u106 Z2281 106),(R Z4006 u78 78),(R Z5216 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5572,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u96 (R u90 Z1432 90) 96),(R u120 (R u117 Z2782 117) 120),Z4518⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1805,(R Z3074 u64 64),(R (R Z4810 u78 78) u91 91)⟩,⟨⟨Z705,(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),Z705,Z705⟩,Z2083,Z3737,Z4978⟩,⟨(R u53 Z1032 53),(R (R (R Z2475 u46 46) u47 47) u64 64),Z4102,Z5259⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5723,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1509,(R u117 Z2845 117),Z4666⟩,⟨⟨Z436,(R (R Z7201 u64 64) u128 128),Z436,Z436⟩,(R u68 Z1860 68),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4848 u78 78)⟩,⟨(R (R Z754 u95 95) u111 111),Z2189,Z3823,(R (R Z5093 u86 86) u91 91)⟩,⟨Z1156,(R Z2634 u49 49),(R Z4188 u86 86),(R Z5428 u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z6728 u47 47) u111 111),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u96 Z1643 96),(R u57 Z2918 57),(R Z4745 u78 78)⟩,⟨⟨(R u4 Z564 4),(R (R Z7352 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1949 u46 46),Z3382,(R Z4892 u78 78)⟩,⟨(R u65 Z849 65),(R Z2240 u111 111),Z3876,(R Z5139 u86 86)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R u120 Z2697 120),(R Z4322 u91 91),(R Z5488 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5496 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1248 57),(R u120 Z2703 120),(R Z4345 u91 91)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z6776 u47 47) u111 111),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u121 Z2938 121),(R (R Z4751 u78 78) u86 86)⟩,⟨⟨(R u68 Z583 68),(R (R Z7450 u47 47) u111 111),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u110 Z1967 110),Z3427,(R Z4902 u78 78)⟩,⟨(R Z913 u86 86),Z2259,Z3881,(R Z5175 u86 86)⟩⟩,⟨⟨⟨Z35,Z5540,Z35,Z35⟩,(R (R u90 Z1340 90) u122 122),(R u117 Z2745 117),Z4410⟩,⟨⟨Z332,(R (R Z6916 u64 64) u128 128),Z332,Z332⟩,(R u106 Z1752 106),(R u57 Z3015 57),(R Z4779 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z7681 u64 64) u128 128),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u120 Z2059 120),Z3633,(R Z4960 u91 91)⟩,⟨(R u68 Z1004 68),Z2293,(R Z4032 u78 78),Z5223⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5580,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1447,(R u53 Z2818 53),Z4542⟩,⟨⟨(R u68 Z379 68),(R (R Z7106 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1816,Z3098,(R Z4817 u78 78)⟩,⟨(R u31 Z711 31),(R u121 (R u106 Z2119 106) 121),Z3758,Z5055⟩,⟨(R u117 Z1067 117),(R u110 Z2493 110),(R Z4124 u86 86),Z5295⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5800,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u96 (R u90 Z1539 90) 96),(R u120 Z2895 120),Z4702⟩,⟨⟨Z526,Z7238,Z526,Z526⟩,(R u53 (R u45 Z1879 45) 53),(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128),(R Z4858 u78 78)⟩,⟨Z762,(R Z2214 u47 47),Z3854,(R (R Z5100 u86 86) u91 91)⟩,⟨Z1174,(R Z2660 u113 113),Z4228,(R Z5451 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5508 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1279 121),(R u120 Z2710 120),(R Z4358 u91 91)⟩,⟨⟨Z301,(R (R Z6805 u64 64) u128 128),Z301,Z301⟩,(R (R u96 Z1658 96) u128 128),(R u57 Z2948 57),(R (R Z4757 u78 78) u86 86)⟩,⟨⟨(R u68 Z590 68),(R (R Z7528 u47 47) u111 111),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1984,Z3503,(R Z4907 u86 86)⟩,⟨Z956,(R u106 Z2271 106),Z3885,(R Z5190 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5556,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1349,(R u53 Z2759 53),Z4420⟩,⟨⟨(R u4 Z346 4),(R (R Z6945 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1787,(R u121 Z3036 121),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z657,(R (R Z7720 u47 47) u111 111),Z657,Z657⟩,(R u120 Z2066 120),Z3675,Z4968⟩,⟨(R u68 Z1012 68),(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z4046 u78 78),Z5229⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5662,(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R Z1495 u95 95) u125 125),(R u53 Z2822 53),Z4598⟩,⟨⟨(R u65 Z415 65),(R (R Z7136 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u4 Z1837 4),(R (R Z3104 u122 122) u128 128),(R Z4823 u78 78)⟩,⟨(R u31 Z719 31),(R u106 Z2166 106),Z3778,(R Z5066 u86 86)⟩,⟨Z1090,Z2560,(R Z4142 u86 86),Z5312⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5815,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u31 Z1567 31),(R (R u120 Z2907 120) u128 128),Z4732⟩,⟨⟨(R Z544 u91 91),(R (R Z7275 u47 47) u111 111),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u117 Z1907 117),Z3331,(R Z4873 u78 78)⟩,⟨(R u96 Z792 96),Z2225,Z3861,(R Z5106 u86 86)⟩,⟨(R Z1179 u95 95),(R Z2665 u113 113),Z4244,(R Z5461 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5527,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u90 Z1320 90),(R u53 Z2725 53),Z4374⟩,⟨⟨Z316,(R (R Z6873 u64 64) u128 128),Z316,Z316⟩,(R Z1706 u113 113),(R u57 Z3001 57),(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R u45 Z603 45),(R (R Z7587 u64 64) u128 128),(R u45 Z603 45),(R u45 Z603 45)⟩,(R Z2024 u111 111),Z3550,Z4926⟩,⟨(R Z968 u91 91),Z2278,(R (R Z3992 u78 78) u91 91),(R Z5211 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5569,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R Z1415 u26 26) u32 32),(R u53 Z2763 53),Z4502⟩,⟨⟨(R u68 Z365 68),(R (R Z6991 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1799,Z3052,(R (R Z4806 u78 78) u91 91)⟩,⟨⟨Z664,(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),Z664,Z664⟩,(R u120 Z2073 120),Z3722,Z4974⟩,⟨Z1023,(R u110 (R (R Z2398 u78 78) u109 109) 110),Z4068,Z5234⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5692,(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R Z1499 u95 95) u125 125),(R u120 (R u117 Z2836 117) 120),Z4650⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u68 Z1854 68),(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z4840 u78 78)⟩,⟨Z736,(R u106 Z2177 106),Z3801,(R (R Z5088 u86 86) u91 91)⟩,⟨Z1135,(R (R Z2610 u113 113) u122 122),(R Z4172 u86 86),(R Z5424 u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5851,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u31 Z1571 31),(R (R u120 Z2911 120) u128 128),(R Z4739 u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R Z7304 u47 47) u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1924,Z3357,(R Z4887 u78 78)⟩,⟨(R Z806 u78 78),(R Z2237 u111 111),Z3873,(R Z5112 u86 86)⟩,⟨(R u96 Z1213 96),(R u120 Z2693 120),Z4252,(R Z5475 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5533,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u90 Z1336 90) u122 122),(R u117 Z2737 117),Z4396⟩,⟨⟨Z327,(R (R Z6898 u47 47) u111 111),Z327,Z327⟩,Z1739,(R u57 Z3011 57),(R Z4772 u78 78)⟩,⟨⟨Z639,(R (R Z7649 u47 47) u111 111),Z639,Z639⟩,(R Z2028 u111 111),Z3595,Z4936⟩,⟨(R u4 Z989 4),(R u106 Z2282 106),(R Z4008 u78 78),(R Z5217 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5574,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u96 (R u90 Z1433 90) 96),(R u117 Z2784 117),Z4520⟩,⟨⟨(R u68 Z372 68),(R (R Z7052 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1808,(R Z3075 u64 64),(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z706,(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),Z706,Z706⟩,(R u57 (R u45 Z2095 45) 57),Z3738,Z4993⟩,⟨(R u53 Z1038 53),(R (R Z2476 u46 46) u47 47),Z4114,Z5265⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5724,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1510,(R u117 Z2846 117),Z4672⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z7217,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,(R u68 Z1862 68),Z3211,(R Z4850 u78 78)⟩,⟨(R (R Z755 u95 95) u111 111),Z2198,Z3830,(R (R Z5095 u86 86) u91 91)⟩,⟨Z1158,(R Z2635 u49 49),(R Z4194 u91 91),(R Z5429 u91 91)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z6730 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u96 Z1644 96),(R u57 Z2921 57),(R Z4746 u78 78)⟩,⟨⟨(R u68 Z574 68),(R (R Z7359 u47 47) u111 111),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u110 Z1952 110),Z3384,(R Z4893 u78 78)⟩,⟨(R u65 Z851 65),(R Z2241 u111 111),Z3877,(R Z5146 u86 86)⟩,⟨(R u120 Z1218 120),(R u120 Z2698 120),(R Z4326 u91 91),(R Z5491 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5497 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 (R u90 Z1268 90) 121),(R u120 Z2704 120),(R Z4346 u91 91)⟩,⟨⟨(R Z277 u86 86),(R (R Z6778 u64 64) u128 128),(R Z277 u86 86),(R Z277 u86 86)⟩,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u121 Z2944 121),(R (R (R Z4753 u78 78) u86 86) u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R Z7452 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u110 Z1970 110),Z3428,(R Z4903 u78 78)⟩,⟨Z935,Z2261,Z3882,(R Z5176 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5541,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1344,(R u117 Z2751 117),Z4414⟩,⟨⟨Z334,(R (R Z6929 u47 47) u111 111),Z334,Z334⟩,(R u106 Z1755 106),(R u121 Z3026 121),(R Z4781 u78 78)⟩,⟨⟨Z653,(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),Z653,Z653⟩,Z2060,Z3641,(R Z4963 u91 91)⟩,⟨(R u68 Z1006 68),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z4040 u78 78),Z5224⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5584,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u31 Z1450 31),(R u53 Z2819 53),Z4546⟩,⟨⟨Z384,(R (R Z7125 u47 47) u111 111),Z384,Z384⟩,Z1818,(R (R Z3099 u122 122) u128 128),(R Z4819 u78 78)⟩,⟨(R u31 Z713 31),(R u121 Z2123 121),Z3759,Z5056⟩,⟨(R u117 Z1069 117),(R u110 Z2495 110),(R (R Z4130 u86 86) u91 91),Z5296⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5801,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u31 Z1564 31),(R u120 Z2901 120),Z4722⟩,⟨⟨Z532,(R (R Z7245 u47 47) u111 111),Z532,Z532⟩,(R u53 (R u45 Z1885 45) 53),(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128),(R Z4869 u78 78)⟩,⟨(R Z779 u32 32),Z2217,Z3858,(R (R Z5101 u86 86) u91 91)⟩,⟨(R Z1176 u95 95),(R Z2661 u113 113),Z4230,(R Z5452 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5521,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1280 121),Z2716,(R Z4362 u91 91)⟩,⟨⟨Z302,Z6816,Z302,Z302⟩,(R u1 Z1663 1),(R u57 Z2951 57),(R (R Z4759 u78 78) u86 86)⟩,⟨⟨(R u68 Z592 68),Z7576,(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1998 u47 47),Z3531,(R Z4919 u86 86)⟩,⟨(R Z964 u91 91),Z2273,(R Z3976 u78 78),(R Z5191 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5557,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u31 Z1353 31),(R u53 Z2760 53),Z4478⟩,⟨⟨(R u4 Z352 4),(R (R Z6970 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1793,(R u121 Z3037 121),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z658,(R (R Z7726 u64 64) u128 128),Z658,Z658⟩,(R u120 Z2068 120),Z3684,Z4970⟩,⟨(R u68 Z1013 68),(R u110 (R u106 Z2385 106) 110),(R Z4048 u78 78),Z5230⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5678,(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1496 u95 95) u125 125),(R u120 (R u117 Z2833 117) 120),Z4610⟩,⟨⟨(R u65 Z418 65),(R (R Z7155 u47 47) u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u68 Z1848 68),Z3158,(R Z4824 u78 78)⟩,⟨(R u31 Z722 31),(R u110 (R u106 Z2169 106) 110),Z3780,(R Z5067 u86 86)⟩,⟨Z1101,(R Z2581 u49 49),(R Z4146 u86 86),(R Z5419 u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5816,(R u65 Z206 65),(R u65 Z206 65)⟩,(R u31 Z1568 31),(R u120 Z2908 120),(R Z4734 u78 78)⟩,⟨⟨(R Z545 u91 91),(R (R Z7280 u47 47) u111 111),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u117 Z1909 117),Z3337,(R Z4874 u78 78)⟩,⟨(R u96 Z794 96),Z2230,Z3863,(R Z5108 u86 86)⟩,⟨(R Z1180 u95 95),Z2666,Z4246,(R Z5462 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5529,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 Z1325 90),(R u53 Z2728 53),Z4378⟩,⟨⟨Z317,(R (R Z6877 u64 64) u128 128),Z317,Z317⟩,Z1712,(R u57 Z3002 57),(R (R Z4767 u78 78) u86 86)⟩,⟨⟨(R u45 Z609 45),(R (R Z7596 u64 64) u128 128),(R u45 Z609 45),(R u45 Z609 45)⟩,(R Z2025 u111 111),Z3583,Z4930⟩,⟨(R Z969 u91 91),(R u106 Z2279 106),(R Z3996 u78 78),(R Z5213 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5570,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1419 u32 32),(R u120 (R u117 Z2780 117) 120),Z4506⟩,⟨⟨(R u68 Z366 68),(R (R Z6998 u47 47) u111 111),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1802,Z3072,(R (R Z4807 u78 78) u91 91)⟩,⟨⟨Z666,(R (R Z7800 u47 47) u111 111),Z666,Z666⟩,(R u120 Z2076 120),Z3733,Z4976⟩,⟨(R u53 Z1027 53),Z2454,Z4086,Z5249⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5707,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1500,(R u117 Z2843 117),Z4654⟩,⟨⟨(R u65 Z430 65),(R (R Z7187 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u68 Z1857 68),(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4846 u78 78)⟩,⟨Z742,(R u110 (R u106 Z2180 106) 110),Z3806,(R (R Z5090 u86 86) u91 91)⟩,⟨(R u31 Z1137 31),(R (R Z2611 u113 113) u122 122),(R Z4182 u86 86),(R Z5425 u91 91)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5852,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u31 Z1572 31),(R u57 Z2914 57),(R Z4740 u78 78)⟩,⟨⟨(R u4 Z560 4),(R (R Z7306 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1945 u46 46),Z3359,(R Z4888 u78 78)⟩,⟨(R u65 Z840 65),(R Z2238 u111 111),Z3874,(R Z5114 u86 86)⟩,⟨(R u120 Z1215 120),Z2694,(R Z4314 u91 91),(R Z5478 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5535,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u90 Z1337 90) u122 122),(R u117 Z2740 117),Z4398⟩,⟨⟨Z328,Z6901,Z328,Z328⟩,(R u106 Z1743 106),(R u57 Z3012 57),(R Z4775 u78 78)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z7670 u47 47) u111 111),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R Z2029 u111 111),Z3596,(R Z4952 u91 91)⟩,⟨(R u4 Z990 4),(R u106 Z2284 106),(R Z4014 u78 78),(R Z5219 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5576,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u90 Z1436 90),(R u117 Z2785 117),Z4526⟩,⟨⟨(R u68 Z373 68),(R (R Z7067 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1813,Z3076,(R (R Z4812 u78 78) u91 91)⟩,⟨⟨Z707,(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),Z707,Z707⟩,(R u57 (R u45 Z2102 45) 57),Z3739,Z5000⟩,⟨(R u117 Z1062 117),(R (R (R Z2477 u46 46) u47 47) u64 64),Z4116,Z5267⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5737,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1520,(R u117 Z2847 117),Z4682⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z7224 u47 47) u111 111),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,(R u68 Z1863 68),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4853 u78 78)⟩,⟨(R (R Z756 u95 95) u111 111),(R Z2210 u47 47),Z3833,(R (R Z5096 u86 86) u91 91)⟩,⟨Z1161,Z2646,(R Z4196 u91 91),(R Z5430 u91 91)⟩⟩,⟨⟨⟨Z225,(R (R Z6747 u64 64) u128 128),Z225,Z225⟩,(R u96 Z1646 96),(R u57 Z2928 57),(R Z4748 u78 78)⟩,⟨⟨(R u68 Z577 68),(R (R Z7361 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u110 Z1959 110),Z3385,(R Z4896 u78 78)⟩,⟨Z864,Z2242,Z3878,(R Z5147 u86 86)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R u120 Z2699 120),(R Z4334 u91 91),(R Z5492 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16028 ok16028)
