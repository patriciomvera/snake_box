import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38995 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244303) (lf 6789140497428692369440) (lf 90119)) (node (lf 12013854883) (lf 15301640199) (lf 12013854883) (lf 12013854883)) (node (lf 175925618933792) (lf 124804502028300) (lf 175925618933792) (lf 175925618933792)) (node (lf 136904835915945) (lf 1044942872669356044) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812045835) (lf 3227975) (lf 140752387833888) (lf 1812045835)) (node (lf 1400971) (lf 1080950779504345118) (lf 1400971) (lf 1400971)) (node (lf 51132727140365) (lf 140754333909014) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 7674638246268285353998) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243022085866012676) (lf 3408249) (lf 1044938479454978096) (lf 1243022085866012676)) (node (lf 1080961229026295952) (lf 9150503893848021368884) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 134154915709076) (lf 1022435875017654328) (lf 134154915709076) (lf 134154915709076)) (node (lf 7852564533) (lf 7231916391796985692180) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073901723) (lf 12080701492) (lf 1044942878306795588) (lf 120409073901723)) (node (lf 66524279119913) (lf 9372026965513663807564) (lf 66524279119913) (lf 66524279119913)) (node (lf 139652943757470) (lf 1044916484389896204) (lf 139652943757470) (lf 139652943757470)) (node (lf 2056411) (lf 8560081966206000955414) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335431) (lf 3244315) (lf 7231916398394055458848) (lf 1335431)) (node (lf 8412526037914533249156) (lf 17046757502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 17181925388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909355) (lf 7674512145478718750734) (lf 909355) (lf 909355))) (node (node (lf 43433863667727) (lf 3490135) (lf 8560172045895129923620) (lf 43433863667727)) (node (lf 129754989985962) (lf 9372062969021915398174) (lf 129754989985962) (lf 129754989985962)) (node (lf 43435743043599) (lf 1130507970812559392) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419363537) (lf 8560145012202737745934) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118207768879251) (lf 3473791) (lf 999907980739133488) (lf 118207768879251)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 140754334236734) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 140750106034196) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 1035930177802911802) (lf 1153029269497610302) (lf 18144022421519)) (node (lf 94905178124557991190806554) (lf 125358687682646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130307766132901) (lf 84668569567244) (lf 130307766132901) (lf 130307766132901)) (node (lf 1720444884832141422) (lf 999903580947726358) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1613957) (lf 3309863) (lf 891816091050360864) (lf 1613957)) (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457193447558) (lf 1044959917650018318) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056395) (lf 8559964868217642598414) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3318163) (lf 1153018272770555942) (lf 5435957263)) (node (lf 91277957943850287122137102) (lf 1035923578652573742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226405969936) (lf 936838889090973732) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958563) (lf 1153049057485979662) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 1080950781048127518) (lf 7674701319752812838968) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 1135009369000886330) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549304248486395928) (lf 1130531063778312272) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 13872496543863466033208) (lf 7010456384819777716246) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 1080976069681348684) (lf 999913479639531588) (lf 105014166282383)) (node (lf 16980091061) (lf 9298194960918998990938) (lf 16980091061) (lf 16980091061)) (node (lf 135805324288199) (lf 936838887815544844) (lf 135805324288199) (lf 135805324288199)) (node (lf 141304359002361) (lf 122055857766422) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 335897) (lf 3440955) (lf 7674728328156437577760) (lf 335897)) (node (lf 11879653541) (lf 8855220868584682405918) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 124809469132820) (lf 5167996995) (lf 5167996995)) (node (lf 15906676941) (lf 7305631307199385174030) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3506539) (lf 140752387883046) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 9298194936729743179822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 140754334040102) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 7674566191972782178324) (lf 2023651) (lf 2023651))) (node (node (lf 32437673615371) (lf 1035923580733145134) (lf 999913478834225208) (lf 32437673615371)) (node (lf 12819259543) (lf 9372080998813587701818) (lf 12819259543) (lf 12819259543)) (node (lf 1126021967331868874) (lf 666610811518697484) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141303956185273) (lf 8560009908611962896406) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843104910) (lf 1035945570965700694) (lf 140752388145222) (lf 8191210140627843104910)) (node (lf 105015911243935) (lf 139654620758136) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243881) (lf 882806686598234124) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 1153018271965249562) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 7674584212968361459744) (lf 155659)) (node (lf 10773132748219717271556) (lf 16107217008) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13356277955) (lf 124805575901196) (lf 13356277955) (lf 13356277955)) (node (lf 1117024664621465828) (lf 122059749982220) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 3457357) (lf 6789194542823244169252) (lf 11476787339)) (node (lf 12550758563) (lf 126454441230366) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 1022424877887946778) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 7231952417295469838350) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 3219847) (lf 7674701315354766327856) (lf 12147957909)) (node (lf 3959840803) (lf 1135006070466002996) (lf 3959840803) (lf 3959840803)) (node (lf 65426780905495) (lf 140754334187576) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114357) (lf 8560081965106489327636) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684845205) (lf 1080962875541815348) (lf 114361826508880) (lf 12684845205)) (node (lf 12416622745) (lf 1135026961187029070) (lf 12416622745) (lf 12416622745)) (node (lf 1876195) (lf 792716001010696204) (lf 1876195) (lf 1876195)) (node (lf 14020088513050675347548) (lf 828744800982728726) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597579) (lf 3178785) (lf 1153018272367902752) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1117018060839911524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 1022405085873045518) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133264657432618) (lf 1153002877996924942) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 96216999387275) (lf 3277145) (lf 936838888621211684) (lf 96216999387275)) (node (lf 26941189349415) (lf 8043591159733843034158) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758518798) (lf 1022435873407041568) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419347153) (lf 7674737325460087685134) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118208171532435) (lf 117656670355463) (lf 999913478297354288) (lf 118208171532435)) (node (lf 11363716796102272647188) (lf 9371972909123995729972) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122609976533143) (lf 1044959921273897028) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 999906879348441108) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696870935) (lf 1135009369605242938) (lf 1153030369009254462) (lf 34636696870935)) (node (lf 105015911276699) (lf 138552827412566) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 828750296124751884) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 14093884496544902529086) (lf 882787996511272982) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 319495) (lf 3457327) (lf 122058408460320) (lf 319495)) (node (lf 3825541159) (lf 1144046255204073479) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1022399588717477908) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 7010456380421731205134) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3424613) (lf 855787294433984550) (lf 3288604689)) (node (lf 105015240155303) (lf 8855401021365870575662) (lf 105015240155303) (lf 105015240155303)) (node (lf 131955422757008) (lf 1044959919126413348) (lf 131955422757008) (lf 131955422757008)) (node (lf 974931) (lf 7010438369321756573716) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 1144001175697211422) (lf 1153025970560024632) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 9298140900131284402234) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711884953) (lf 124809066020952) (lf 16711884953) (lf 16711884953)) (node (lf 141303956299993) (lf 1153006177068728342) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 105014032031895) (lf 638981) (lf 122058944774212) (lf 105014032031895)) (node (lf 4228341791) (lf 131956697071716) (lf 4228341791) (lf 4228341791)) (node (lf 135805189808295) (lf 936839987327189004) (lf 135805189808295) (lf 135805189808295)) (node (lf 1157564759124410608) (lf 140752387751958) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1187975) (lf 3350935) (lf 7674737335355692335136) (lf 1187975)) (node (lf 15637815465) (lf 98966650126366) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 1022401787874983958) (lf 5302214667) (lf 5302214667)) (node (lf 1941709) (lf 8560009904213916385294) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 3441009) (lf 7674674293757002055728) (lf 12013707411)) (node (lf 1450033) (lf 9372080992216517935150) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 1022425978875985968) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 8560009907512451268628) (lf 2056403) (lf 2056403))) (node (node (lf 10404368998033136959498) (lf 1116988373152940039) (lf 140749837140024) (lf 10404368998033136959498)) (node (lf 16577454231) (lf 125358016593996) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956382669815962) (lf 792711602964119564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 738672808435154966) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214846489) (lf 1135024762902249558) (lf 1044949469739319376) (lf 2214846489)) (node (lf 17114325167) (lf 9371981942711529554020) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227529) (lf 1044936275599491084) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227913) (lf 999903581216161818) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 846768000148488224) (lf 548883)) (node (lf 10773348927599102173188) (lf 16644104312) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14161633475) (lf 124807723646988) (lf 14161633475) (lf 14161633475)) (node (lf 1117024664621449384) (lf 14898921484) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 909820593553129611) (lf 3457359) (lf 7231952429390097743908) (lf 909820593553129611)) (node (lf 12684976293) (lf 139648580960286) (lf 12684976293) (lf 12684976293)) (node (lf 130306155323589) (lf 1044959918455324698) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 1153022669206519822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 3441021) (lf 1153025970023153712) (lf 1237015)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 127558584074344) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 7674674278363839266836) (lf 2007269) (lf 2007269))) (node (node (lf 103364831690900) (lf 1144013270325116980) (lf 122060287737944) (lf 103364831690900)) (node (lf 1116994424494424216) (lf 16643981390) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1876069) (lf 891795194289242124) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675347548) (lf 855787293360242710) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7305739403486046912544) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 1135032459483644004) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 124807187382286) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 6789077437138304417806) (lf 1941707) (lf 1941707))) (node (node (lf 711647915559436422) (lf 3391835) (lf 1044925280483508260) (lf 711647915559436422)) (node (lf 34637904994319) (lf 9297969756748374245422) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 140752723378208) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419117745) (lf 999913476015652878) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253401) (lf 810734803405406238) (lf 140749300269104) (lf 1253401)) (node (lf 103915996995749) (lf 9372062981116543303732) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 1022435875957178438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089207) (lf 7969930269934786052116) (lf 2089207) (lf 2089207))) (node (node (lf 10551816850382935736334) (lf 1144016568994218042) (lf 1153040264614051902) (lf 10551816850382935736334)) (node (lf 9224218816401005428890) (lf 9298194958719975735382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074083391570215076) (lf 891800691847462924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358887615) (lf 999907978994302998) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1368199) (lf 3424565) (lf 7305766425083811184672) (lf 1368199)) (node (lf 7046766629) (lf 1144050653250650119) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 1153006176531857422) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 3457383) (lf 7674701309857208188966) (lf 11879456911)) (node (lf 131403519221903) (lf 125356003328046) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 1022418281623388198) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 999881590580625428) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 837765197262700590) (lf 999906881764360248) (lf 12416393365)) (node (lf 12416606359) (lf 136351925076026) (lf 12416606359) (lf 12416606359)) (node (lf 51133398212635) (lf 127558583386204) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 846764700942467094) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122608365592731) (lf 126452897726542) (lf 1153049061109858372) (lf 122608365592731)) (node (lf 8523341855) (lf 131956831289446) (lf 8523341855) (lf 8523341855)) (node (lf 9076843046387410583718) (lf 882802288551657484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304291852528) (lf 7231844337501482516506) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1253509) (lf 3522881) (lf 936836689597956128) (lf 1253509)) (node (lf 3154468899) (lf 8855274911780210950174) (lf 3154468899) (lf 3154468899)) (node (lf 14698504387) (lf 1022421579084578838) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 8560027918612425900046) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3539313) (lf 1153022671488221232) (lf 14161207443)) (node (lf 7583703057) (lf 102266661453876) (lf 7583703057) (lf 7583703057)) (node (lf 14564237461) (lf 1044959919931719728) (lf 14564237461) (lf 14564237461)) (node (lf 1728691) (lf 7674584206371291693076) (lf 1728691) (lf 1728691))) (node (node (lf 14698143899) (lf 1144009971790233646) (lf 882809993186279486) (lf 14698143899)) (node (lf 1107989974287270038) (lf 138552156323916) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140202699612375) (lf 122055320256524) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445854496202495295672) (lf 7674593214670058078230) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805829777) (lf 14630821978) (lf 1153049062452035672) (lf 10805829777)) (node (lf 4228325425) (lf 9372063007504822370404) (lf 4228325425) (lf 4228325425)) (node (lf 66528037642313) (lf 17181409292) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 891797394789285914) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 8560036935707285307424) (lf 1335429)) (node (lf 125906229436579) (lf 16912539772) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 15234465804) (lf 55530505150531) (lf 55530505150531)) (node (lf 893003) (lf 5534689832924518449166) (lf 893003) (lf 893003))) (node (node (lf 1207006482650996740) (lf 3260753) (lf 140750106165284) (lf 1207006482650996740)) (node (lf 15906349221) (lf 8855473070163815612446) (lf 15906349221) (lf 15906349221)) (node (lf 129756131049668) (lf 1022418281220735008) (lf 129756131049668) (lf 129756131049668)) (node (lf 13577312605488242360368) (lf 140750105985038) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 8560172052492199690288) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 936853182742134846) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 1153022669609173012) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 12482723845) (lf 127558248530024) (lf 1302559)) (node (lf 11585104751532957909034) (lf 1135043453861691470) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280612) (lf 140747554865164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1153060609606975676) (lf 122058408378390) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 303109) (lf 3309861) (lf 8560118000500578123808) (lf 303109)) (node (lf 11745419427) (lf 1117019160485757030) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 1022431474152505358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 7305586271203111387150) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3539291) (lf 846773498109362214) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 112161863598126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418129) (lf 1022418281489170468) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107209818288) (lf 122055320895502) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972893719) (lf 10603446279) (lf 936852088934760504) (lf 5972893719)) (node (lf 101716973625493) (lf 8855355991966666555450) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 140752723689542) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1153035863748902932) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326811) (lf 13690830855) (lf 7674737355146901635140) (lf 122606352326811)) (node (lf 1548475) (lf 131956025983066) (lf 1548475) (lf 1548475)) (node (lf 108203214782563847118798886) (lf 1044923081459761164) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445881521099734106302) (lf 999913476552523798) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598023) (lf 3277113) (lf 999903581618815008) (lf 598023)) (node (lf 11342766245) (lf 6862972508620426952734) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022425976996937748) (lf 7047094345) (lf 7047094345)) (node (lf 16980517101) (lf 6789122473134578204686) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 3309929) (lf 999913477626265638) (lf 14027202705)) (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794259) (lf 1022435873809694758) (lf 1794259) (lf 1794259)) (node (lf 2007267) (lf 6493974571253223391252) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 999907981276004408) (lf 14564139161)) (node (lf 12416508055) (lf 9298185936127558189114) (lf 12416508055) (lf 12416508055)) (node (lf 104576584816600607743361050) (lf 17181728990) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641238745) (lf 7674566193072293806102) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122608365592719) (lf 139647037456462) (lf 8560226107782356140102) (lf 122608365592719)) (node (lf 69823216607263) (lf 136355548954736) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500755045) (lf 122057602236428) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227907) (lf 846773497304055834) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384601) (lf 3260741) (lf 122056528855072) (lf 1384601)) (node (lf 10994520702000933650442) (lf 8855355976573503766558) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 124804636835862) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 7674593210272011567118) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 3473779) (lf 936852088397889584) (lf 1220629)) (node (lf 16174686383) (lf 112162266251316) (lf 16174686383) (lf 16174686383)) (node (lf 118761350267028) (lf 124807187726392) (lf 118761350267028) (lf 118761350267028)) (node (lf 8121131109) (lf 7674593213570546450452) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111115) (lf 963869285364187188) (lf 122058542907454) (lf 14698111115)) (node (lf 1515577) (lf 9150611993433217990732) (lf 1515577) (lf 1515577)) (node (lf 139652943790294) (lf 738671705165299724) (lf 139652943790294) (lf 139652943790294)) (node (lf 1007707) (lf 7231916392896497319958) (lf 1007707) (lf 1007707))) (node (node (lf 2886000675) (lf 1135026961925505114) (lf 140753059430504) (lf 2886000675)) (node (lf 175926021652528) (lf 9372063008604333998182) (lf 175926021652528) (lf 175926021652528)) (node (lf 132506789404901) (lf 936856480001851404) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293453) (lf 1153035864151556122) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 846766900636844064) (lf 155655)) (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 124804636262412) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 140750642249740) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812062219) (lf 3260743) (lf 1153049058693939232) (lf 1812062219)) (node (lf 11745452195) (lf 117658348077086) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 1022405086678351898) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 792711605917188110) (lf 17114734831) (lf 17114734831))) (node (node (lf 1243022086067363844) (lf 3424633) (lf 140750106263600) (lf 1243022086067363844)) (node (lf 1466419) (lf 9298077846437966217268) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 124806918537272) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 7674638249566820237332) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539877081226) (lf 1026919680013271092) (lf 140750643232836) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 14362001486) (lf 8120639513) (lf 8120639513)) (node (lf 827491) (lf 140747420631052) (lf 827491) (lf 827491)) (node (lf 2056379) (lf 1153018271696814102) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3277083) (lf 7674638256163890004000) (lf 1597575)) (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 1022398488803180558) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 811083) (lf 666610816350584846) (lf 811083) (lf 811083))) (node (node (lf 81604190059559036492267526) (lf 3178841) (lf 1153029267752779812) (lf 81604190059559036492267526)) (node (lf 129754989936804) (lf 7527082325669036064814) (lf 129754989936804) (lf 129754989936804)) (node (lf 12322920481182758551622) (lf 1022424878290599968) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419363505) (lf 1153025967741452302) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671562903) (lf 3506559) (lf 8560181059691454447664) (lf 10671562903)) (node (lf 64325255864357) (lf 139650057355316) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609976631447) (lf 1022425980218163268) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 7674701299961603538964) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636831121431) (lf 1035930177937129530) (lf 7674737351848366751806) (lf 34636831121431)) (node (lf 105016045559987) (lf 126458199326806) (lf 105016045559987) (lf 105016045559987)) (node (lf 134705812644037) (lf 738678302235164684) (lf 134705812644037) (lf 134705812644037)) (node (lf 14093884496544902529086) (lf 8560145016600784257046) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3244331) (lf 936852087324147744) (lf 1105927)) (node (lf 1384489) (lf 1135039056419192944) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 140747018625038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056363) (lf 1153003977508569102) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3514795) (lf 828753597075750950) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 1135002771931119662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579089) (lf 1022431475628900388) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 5903633724897170210836) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 1116979578067157022) (lf 855785090444673080) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 117660227125306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885015) (lf 140751447810128) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543862660726840) (lf 7231817313704694988822) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122606352326799) (lf 1117004866834595916) (lf 8560226106682844512324) (lf 122606352326799)) (node (lf 2072765) (lf 9298276025712291807322) (lf 2072765) (lf 2072765)) (node (lf 135805324288167) (lf 1044925280483049484) (lf 135805324288167) (lf 135805324288167)) (node (lf 141304359002353) (lf 1044917583902113814) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 598041) (lf 3473723) (lf 882793494069411872) (lf 598041)) (node (lf 12416524453) (lf 9297942726354516951070) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1044959918052671508) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 7674566188674247294990) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 3285391) (lf 846777896827027504) (lf 1812127763)) (node (lf 8781505959783715651726) (lf 9372026949020989390894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1022418282294476848) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 7969714097152671875092) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 1035923580867362862) (lf 8560226100085774745656) (lf 50031738740763)) (node (lf 12013854871) (lf 13690847308) (lf 12013854871) (lf 12013854871)) (node (lf 1126021967331868826) (lf 675618010907656204) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141303956054201) (lf 1153009475603660822) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8191210140627843072142) (lf 1035945571099918422) (lf 1153049061244076102) (lf 8191210140627843072142)) (node (lf 140200551866543) (lf 139654889193596) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755017) (lf 891813885987192844) (lf 66527500755017) (lf 66527500755017)) (node (lf 3383707) (lf 855787293628678170) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3227925) (lf 8560027928508030550048) (lf 286731)) (node (lf 10773348921001831055364) (lf 16107233392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624713411) (lf 124806381305868) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110461608) (lf 1044949469739221004) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3359055) (lf 846773497975144484) (lf 13624270987)) (node (lf 12550758539) (lf 131951999451166) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 1022425977399590938) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 7674674275065304383502) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253525) (lf 3375485) (lf 855780692398161968) (lf 1253525)) (node (lf 1482931) (lf 8043744285419708792884) (lf 1482931) (lf 1482931)) (node (lf 12618104419557713788998) (lf 138001461510206) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 1153018271562596372) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894357) (lf 1116991671687872519) (lf 122059750867024) (lf 12684894357)) (node (lf 16711622837) (lf 15301640270) (lf 16711622837) (lf 16711622837)) (node (lf 1892579) (lf 828744798566531084) (lf 1892579) (lf 1892579)) (node (lf 1711436586065756268) (lf 999900282412793878) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335443) (lf 3211553) (lf 846777895753285664) (lf 1335443)) (node (lf 10847144904496058220550) (lf 1117018059967332359) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369543875) (lf 1022407284896333838) (lf 15369543875) (lf 15369543875)) (node (lf 1958125) (lf 5682272792713718054926) (lf 1958125) (lf 1958125))) (node (node (lf 96217938927759) (lf 3293529) (lf 999913477492047908) (lf 96217938927759)) (node (lf 26941189349391) (lf 98967723868206) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 124805307924512) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419314385) (lf 891790797719519246) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429642899) (lf 1089543) (lf 8560226095687728234544) (lf 14429642899)) (node (lf 11363716797751741415444) (lf 9298194940028278063156) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804116066455) (lf 140752723673156) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040055) (lf 1153029266679037972) (lf 2040055) (lf 2040055))) (node (node (lf 34636696870927) (lf 1135009369000722439) (lf 936853182272372798) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 139652339056726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074085041039229092) (lf 103364830691340) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358953183) (lf 8560172038198548529174) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 581639) (lf 3260721) (lf 1044938478381236256) (lf 581639)) (node (lf 7046766631) (lf 1135043454465704056) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1022405086275698708) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 7231817309306648477710) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3457381) (lf 1044938478783889446) (lf 5436088337)) (node (lf 97318524477583) (lf 9298122879135705120814) (lf 97318524477583) (lf 97318524477583)) (node (lf 16107839632) (lf 140752723410980) (lf 16107839632) (lf 16107839632)) (node (lf 974899) (lf 7674521155976508391444) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1144001175831429150) (lf 7305793459875714990136) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 125356808634426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354006220952) (lf 1044959922616074328) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956299961) (lf 6051252714582900473878) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 122606218076311) (lf 1089614) (lf 1044942872669552708) (lf 122606218076311)) (node (lf 8523341883) (lf 136354743648356) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 828759092217905164) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124410608) (lf 1153049058022850582) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1253511) (lf 3375425) (lf 999907979665391648) (lf 1253511)) (node (lf 15637881001) (lf 8855247890182446678046) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1022405086409916438) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1153009475066789902) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3457393) (lf 828759094633889840) (lf 14161191059)) (node (lf 3288719377) (lf 837768491972378676) (lf 3288719377) (lf 3288719377)) (node (lf 14564352149) (lf 1022431476434206768) (lf 14564352149) (lf 14564352149)) (node (lf 2056371) (lf 1153009475469443092) (lf 2056371) (lf 2056371))) (node (node (lf 10671579283) (lf 1116988374160179246) (lf 1044957171689521208) (lf 10671579283)) (node (lf 16577257623) (lf 126457528238156) (lf 16577257623) (lf 16577257623)) (node (lf 68725718605901) (lf 855761998686830604) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812229816) (lf 8560027923010472411158) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214846481) (lf 1144031962022789206) (lf 140751447752784) (lf 2214846481)) (node (lf 17114325151) (lf 9298240002412830916708) (lf 17114325151) (lf 17114325151)) (node (lf 62129454227497) (lf 140749836845068) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260681) (lf 1153025968546758682) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 7010510433512864399392) (lf 77978150488493595035746308)) (node (lf 11342749859) (lf 16912449541) (lf 11342749859) (lf 11342749859)) (node (lf 8338874188302428700867) (lf 124807857881100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 17180622860) (lf 909421) (lf 909421))) (node (node (lf 1206973497100812292) (lf 3490127) (lf 7674674287159932289060) (lf 1206973497100812292)) (node (lf 12685025445) (lf 8486529181489698734110) (lf 12685025445) (lf 12685025445)) (node (lf 1062963875027697860) (lf 1022407286104293408) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510992464) (lf 855787292823371790) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830836387863) (lf 3473789) (lf 7305793455477668479024) (lf 47830836387863)) (node (lf 1532083) (lf 8412697181293080428596) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 17181728956) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 828743701471100948) (lf 16443547829) (lf 16443547829))) (node (node (lf 12617777306) (lf 1144013270459334708) (lf 140751985410136) (lf 12617777306)) (node (lf 1531963) (lf 16912449614) (lf 1531963) (lf 1531963)) (node (lf 64328477483045) (lf 936831191234035724) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304224719037) (lf 882808891124514838) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3195173) (lf 7674674284960909033504) (lf 1089541)) (node (lf 11745435815) (lf 1144039658604183652) (lf 11745435815) (lf 11745435815)) (node (lf 47834058006599) (lf 1022424877082640398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941675) (lf 846759202847375374) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 3440987) (lf 140752387866660) (lf 783705509597364358)) (node (lf 25841409253391) (lf 102266258800686) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 140754333990944) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464107210014928) (lf 8560226076996030562318) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1677910037) (lf 837756401169678366) (lf 140752387964976) (lf 1677910037)) (node (lf 99517816152213) (lf 9372080995515052818484) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 124807858061382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 936830092528189460) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615255) (lf 112159246368844) (lf 140750239793214) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 9298276023513268551766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 936836688792256524) (lf 1892455) (lf 1892455)) (node (lf 141304358756543) (lf 1153030366324899862) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1630343) (lf 3473717) (lf 7674701306558673305632) (lf 1630343)) (node (lf 3825606697) (lf 1144050653854679160) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 6051252710184853962766) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 3506535) (lf 7674728331454972461094) (lf 14026940559)) (node (lf 96218744414351) (lf 126455514972206) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151171) (lf 1022424878693253158) (lf 5839151171) (lf 5839151171)) (node (lf 111830139851395718072385586) (lf 8559964871516177481748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 95666437734446) (lf 8560172056890246201400) (lf 14563877013)) (node (lf 12819308711) (lf 138550948364346) (lf 12819308711) (lf 12819308711)) (node (lf 12765696388745191374922) (lf 17181728860) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141303956283625) (lf 7010483406417541988374) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014031999119) (lf 136348502523982) (lf 7969930297422576746566) (lf 105014031999119)) (node (lf 34638576082975) (lf 136354877866086) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870067985174806694) (lf 891809487940616204) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304157634800) (lf 7674566195271317061658) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1384581) (lf 3547567) (lf 999913477223612448) (lf 1384581)) (node (lf 3959808043) (lf 9297996769550045495326) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 1022424877619511318) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 1153011674090078222) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3359091) (lf 855787295105073200) (lf 12013756563)) (node (lf 11216124826914795094032) (lf 8412553066105004310580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443449493) (lf 1130531061630828592) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056518695862450) (lf 738671708923527188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 1144009971924451374) (lf 936853188714823742) (lf 12550627475)) (node (lf 1107986675349635222) (lf 139651667968076) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245099679) (lf 140747017928716) (lf 122610245099679) (lf 122610245099679)) (node (lf 2056315) (lf 1153012774138593302) (lf 2056315) (lf 2056315))) (node (node (lf 88521290481808) (lf 14630469639) (lf 127558247841884) (lf 88521290481808)) (node (lf 4228325409) (lf 9298240003512342544486) (lf 4228325409) (lf 4228325409)) (node (lf 66528037642281) (lf 936853181466918924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 1153030366593335322) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 6789194540624220913696) (lf 1597573)) (node (lf 12148088997) (lf 17046683653) (lf 12148088997) (lf 12148088997)) (node (lf 55530505183301) (lf 15235530764) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 5903624714399380570126) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3342673) (lf 7231979450987862016036) (lf 1171471)) (node (lf 103365905563812) (lf 9150620975343705309214) (lf 103365905563812) (lf 103365905563812)) (node (lf 129756332400836) (lf 124807187529760) (lf 129756332400836) (lf 129756332400836)) (node (lf 13577312604388730732592) (lf 7674701296663068655630) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777027746147745798) (lf 3383707) (lf 1153029268558086192) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 124809469476926) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 855787293226024980) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022454295) (lf 12482723847) (lf 17181687996) (lf 18144022454295)) (node (lf 11585104751532957909018) (lf 1144052852273938510) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598382910851810972958756) (lf 792718200033984524) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1153060609606910140) (lf 140750106050582) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 565253) (lf 3162407) (lf 1153022670414479392) (lf 565253)) (node (lf 127005338427555) (lf 1135033558861054054) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1022435872199081998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 7674521152677973508110) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3195229) (lf 7674638259462424887334) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 8486421103894734667822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 1022421580024102948) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445818464106941382832) (lf 140747018567694) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214797333) (lf 10604306462) (lf 103366441795640) (lf 2214797333)) (node (lf 134702591025317) (lf 9150503897146556252218) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854838808) (lf 140754334302278) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 66527500640313) (lf 140752387735572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521357582479) (lf 13691314252) (lf 891820484533469252) (lf 88521357582479)) (node (lf 16980091067) (lf 136354072559706) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 140748226035724) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 9445881521099733975230) (lf 8560226081394077073430) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598021) (lf 3309881) (lf 8560145022098342395936) (lf 598021)) (node (lf 11879653543) (lf 7527055295275178770462) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 936830092997951508) (lf 7047159881) (lf 7047159881)) (node (lf 16175177933) (lf 846764700405596174) (lf 16175177933) (lf 16175177933))) (node (node (lf 936845490254913678) (lf 3359083) (lf 1153035864956862502) (lf 936845490254913678)) (node (lf 131404458745999) (lf 139649654702126) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728707) (lf 124805710577702) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 6789122476433113088020) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 11678031918) (lf 8560181064089500958776) (lf 1269787)) (node (lf 16577405095) (lf 9371972912422530613306) (lf 16577405095) (lf 16577405095)) (node (lf 12765696388194831515674) (lf 17181925598) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641238713) (lf 7969714098252183502870) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7010483411371519295630) (lf 981902375571374166) (lf 1153035867104346182) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 138554572243056) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498697) (lf 1044931877552914444) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260675) (lf 7231916395095520575514) (lf 3260675) (lf 3260675)))) (node (node (node (lf 756688309946728580) (lf 3293509) (lf 1044923081460252704) (lf 756688309946728580)) (node (lf 1433771) (lf 9150503881753393463326) (lf 1433771) (lf 1433771)) (node (lf 51132458688581) (lf 124809469149206) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735119) (lf 1153012773601722382) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836929063844724740) (lf 3539315) (lf 972880885416919088) (lf 10182836929063844724740)) (node (lf 132503030849681) (lf 8412634130898297126964) (lf 132503030849681) (lf 132503030849681)) (node (lf 134154915823764) (lf 1022424879901212728) (lf 134154915823764) (lf 134154915823764)) (node (lf 8121131061) (lf 6789194534027151147028) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698373275) (lf 12080021509) (lf 1044939579771912254) (lf 14698373275)) (node (lf 3825639465) (lf 9298185946023162839116) (lf 3825639465) (lf 3825639465)) (node (lf 122610177982622) (lf 792714901499052044) (lf 122610177982622) (lf 122610177982622)) (node (lf 1007675) (lf 7674638250666331865110) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1144034161046044762) (lf 11208532131) (lf 11208532131)) (node (lf 175926021652512) (lf 9372081023002843512934) (lf 175926021652512) (lf 175926021652512)) (node (lf 136904835916005) (lf 972885277557686284) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326221) (lf 140752387784730) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286727) (lf 3293455) (lf 7010501426313609642016) (lf 286727)) (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 124804904730636) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 936857579513495564) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885804043) (lf 3342663) (lf 7674593222366639472676) (lf 2885804043)) (node (lf 12550791339) (lf 119857371365406) (lf 12550791339) (lf 12550791339)) (node (lf 59929625468941) (lf 1022413882771505178) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 1153018271159943182) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 3449251) (lf 7231979457584931782704) (lf 12147925139)) (node (lf 3959857203) (lf 981883680853704756) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1044959920468590648) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 792714904452071444) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797013) (lf 1026919677798285319) (lf 140750777450566) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 1135024762163740750) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 843875) (lf 720658405899026444) (lf 843875) (lf 843875)) (node (lf 2072701) (lf 7231952421693516349462) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3408159) (lf 999895885037305888) (lf 1204363)) (node (lf 56628003266595) (lf 1035953267681312868) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953940561512800755716) (lf 1022399588314824718) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811051) (lf 999880490666328078) (lf 811051) (lf 811051))) (node (node (lf 81605370651179753903570950) (lf 3211609) (lf 7674737337554715590692) (lf 81605370651179753903570950)) (node (lf 129754989985956) (lf 810743595673223214) (lf 129754989985956) (lf 129754989985956)) (node (lf 100949364581849158054887438) (lf 1022425977802244128) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507191877809) (lf 7674728318260832927758) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659287) (lf 3539327) (lf 1153030368069730352) (lf 14429659287)) (node (lf 11363716797751741530148) (lf 8855464075059188760628) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 1022431477776384068) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 1153025968144105492) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636831121423) (lf 1116994971095728186) (lf 891817185998585918) (lf 34636831121423)) (node (lf 105016045559963) (lf 131955757547606) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705812644005) (lf 747685501624123404) (lf 134705812644005) (lf 134705812644005)) (node (lf 1720444884832141374) (lf 1153025968278323222) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 122887) (lf 3359023) (lf 972880884343177248) (lf 122887)) (node (lf 2751782949) (lf 1144046255204073477) (lf 2751782949) (lf 2751782949)) (node (lf 126458200121478) (lf 140752723230734) (lf 126458200121478) (lf 126458200121478)) (node (lf 1663147) (lf 5903651735997144842254) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3375461) (lf 8560118003799113007142) (lf 3288473613)) (node (lf 97318524510375) (lf 1144009971320078382) (lf 97318524510375) (lf 97318524510375)) (node (lf 16107839692) (lf 936838890701586468) (lf 16107839692) (lf 16107839692)) (node (lf 958515) (lf 6493929535256949604372) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 1134993976442454046) (lf 999903583229427768) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 9298122885732774887482) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 140752723771472) (lf 14564384921) (lf 14564384921)) (node (lf 13872496542763149099064) (lf 7674539171474529533974) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 122608365609119) (lf 1144026464464650316) (lf 1153035866970128452) (lf 122608365609119)) (node (lf 1564735) (lf 9372081016405773746266) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 140748494503948) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969585) (lf 140747555438614) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 598057) (lf 3506491) (lf 8560172043696106668064) (lf 598057)) (node (lf 15637749925) (lf 9371729702649489375262) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 140752723279892) (lf 5302214723) (lf 5302214723)) (node (lf 16980484301) (lf 720654011879129102) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 3375473) (lf 7010591507102250238000) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 9298276001523035996206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 124807187660848) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 720657310414012436) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 1080959577006932014) (lf 1153035866164822072) (lf 50031738707987)) (node (lf 12819161239) (lf 117661435084876) (lf 12819161239) (lf 12819161239)) (node (lf 1126021967331803290) (lf 720654007852449804) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136904835801273) (lf 6789140491931134230550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140077751713934) (lf 1080981567239487574) (lf 1153040265822011472) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 9150621013826612281444) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500754985) (lf 936849882931986444) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178761) (lf 140750106083354) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3277077) (lf 1153011675298037792) (lf 548875)) (node (lf 88255274414891845003001860) (lf 16643981317) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 124806918242316) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425576) (lf 140751447654412) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 3408207) (lf 8560081973902582349860) (lf 11476885643)) (node (lf 11879669925) (lf 136350046027806) (lf 11879669925) (lf 11879669925)) (node (lf 100344827939107644646129676) (lf 124804905271322) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 999900281875922958) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 3391869) (lf 999903582692556848) (lf 12147957909)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419007622332438) (lf 124807724630084) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072821) (lf 7010591491709087449108) (lf 2072821) (lf 2072821))) (node (node (lf 103364831690900) (lf 1135006071070359604) (lf 1044949475376562256) (lf 103364831690900)) (node (lf 16711622825) (lf 15435874382) (lf 16711622825) (lf 16711622825)) (node (lf 1859779) (lf 855766396733407244) (lf 1859779) (lf 1859779)) (node (lf 1711436586065756252) (lf 8560117995003019984918) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1597587) (lf 3244321) (lf 7010591498306157215776) (lf 1597587)) (node (lf 10847144907794660253702) (lf 1117018060974129252) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15369609413) (lf 1022408384407977998) (lf 15369609413) (lf 15369609413)) (node (lf 1941731) (lf 5903633721598635327502) (lf 1941731) (lf 1941731))) (node (node (lf 96217938911371) (lf 3342681) (lf 8560226089090658467876) (lf 96217938911371)) (node (lf 34637904994343) (lf 8412526041208705155118) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 124809469231136) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 999907978457432078) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429708439) (lf 125353386082309) (lf 1153035865627951152) (lf 14429708439)) (node (lf 103916265447603) (lf 9371981916323250487348) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 140754334285892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 7674737328758622568468) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696838159) (lf 1135009369739460666) (lf 999913479236878398) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 9371972927815693402198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8707908163813707907236) (lf 855771894291628044) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358953151) (lf 7674737329858134196246) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1171591) (lf 3309873) (lf 140750106132512) (lf 1171591)) (node (lf 3288670245) (lf 1135043454599921784) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 7674539167076483022862) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 3408231) (lf 140750106181670) (lf 5436219409)) (node (lf 131403519221927) (lf 119858445107246) (lf 131403519221927) (lf 131403519221927)) (node (lf 131955422757008) (lf 140754334023716) (lf 131955422757008) (lf 131955422757008)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 810743599498428462) (lf 7674728341350577111096) (lf 14563877015)) (node (lf 12819308723) (lf 126456320278586) (lf 12819308723) (lf 12819308723)) (node (lf 1794139) (lf 140754334449752) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 6493974572352735019030) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014032031887) (lf 638983) (lf 140750642446404) (lf 105014032031887)) (node (lf 4228243487) (lf 138553766936676) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 103365904564236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304291885304) (lf 846764701210902554) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1384583) (lf 3408193) (lf 8560181050895361425440) (lf 1384583)) (node (lf 8560118009301034123428) (lf 7527109338470707314718) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 1022408384944848918) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 6789140487533087719438) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 3482023) (lf 999900284157624368) (lf 10403111059)) (node (lf 7583703087) (lf 7896044232040197341236) (lf 7583703087) (lf 7583703087)) (node (lf 14161584277) (lf 124806381666352) (lf 14161584277) (lf 14161584277)) (node (lf 1859795) (lf 6789140490831622602772) (lf 1859795) (lf 1859795))) (node (node (lf 10671579275) (lf 1135002772535476270) (lf 140752388030520) (lf 10671579275)) (node (lf 855785096216887446) (lf 131955086458956) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 191321265094732) (lf 936826793187459084) (lf 191321265094732) (lf 191321265094732)) (node (lf 9187586568371679461560) (lf 7231871356900223533078) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297054836638023696) (lf 1144031962157006934) (lf 140752388227152) (lf 1297054836638023696)) (node (lf 140200551768223) (lf 9372026978707803340900) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500738633) (lf 104466221613068) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293449) (lf 882790195534528538) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 7305658338692754096160) (lf 1138821)) (node (lf 12148056227) (lf 16912523388) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 124808529051660) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 17181687820) (lf 893027) (lf 893027))) (node (node (lf 9887797105876965343236) (lf 3211601) (lf 828752497564123172) (lf 9887797105876965343236)) (node (lf 15906250917) (lf 8855464062964560855070) (lf 15906250917) (lf 15906250917)) (node (lf 1062963875027697860) (lf 1022408385615937568) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510992432) (lf 103363623223310) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47830836371475) (lf 3506557) (lf 7674728336952530599984) (lf 47830836371475)) (node (lf 1466531) (lf 8486484157588052852788) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 17181925564) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 999900282278576148) (lf 2007221) (lf 2007221))) (node (node (lf 12617728148) (lf 102263641718842) (lf 14899707996) (lf 12617728148)) (node (lf 34638576050203) (lf 17046683726) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 82469546278924) (lf 57731139018789) (lf 57731139018789)) (node (lf 1153060609606975724) (lf 936852086653059094) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 106501) (lf 3227941) (lf 828750298540867616) (lf 106501)) (node (lf 127005338443943) (lf 1144039658738401380) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630151028807) (lf 1022425976594284558) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958115) (lf 7010438366023221690382) (lf 1958115) (lf 1958115))) (node (node (lf 783713206245908614) (lf 3473755) (lf 1153049058962374692) (lf 783713206245908614)) (node (lf 34637770743823) (lf 9297996778346138517550) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434513) (lf 1022408385884373028) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014896) (lf 1153035863346249742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797335) (lf 10603446277) (lf 1153049059767681072) (lf 2214797335)) (node (lf 103916265447589) (lf 112162668904506) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 124809469542470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 999913476418306068) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615247) (lf 13690830853) (lf 140752388079678) (lf 88521357615247)) (node (lf 12685107381) (lf 125358956118106) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 87967104499724) (lf 57731273252903) (lf 57731273252903)) (node (lf 140203773386943) (lf 7969930271034297679894) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 204807) (lf 3522869) (lf 7969849211738563002400) (lf 204807)) (node (lf 7046832169) (lf 1144052852743716988) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1022421578950361108) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 6125039686479826386958) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 3211625) (lf 891803991859052582) (lf 11879587985)) (node (lf 105015105904783) (lf 131953073193006) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 1022425978204897318) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 1153003977911222292) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 95666571952174) (lf 7674737348549831868472) (lf 12416458905)) (node (lf 12819308695) (lf 139650460008506) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388745191374874) (lf 17181925468) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141303956283609) (lf 7231844335302459260950) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 122606218043535) (lf 138547525812302) (lf 936857580318883910) (lf 122606218043535)) (node (lf 69823216705583) (lf 138553901154406) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 936845484885409804) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 999887088541499418) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253521) (lf 3195205) (lf 8560226086891635212320) (lf 1253521)) (node (lf 3959775267) (lf 9371783745845017919518) (lf 3959775267) (lf 3959775267)) (node (lf 981896882577490058) (lf 1022425977131155478) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735143) (lf 846767998940528654) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 3391859) (lf 882808892869345328) (lf 14161240211)) (node (lf 11879702697) (lf 8855274923874838855732) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 140752723509296) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 918833285130780677) (lf 972881985733853246) (lf 14698111123)) (node (lf 1107989974287171734) (lf 8486529206778466173004) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202699612319) (lf 675621309442588684) (lf 140202699612319) (lf 140202699612319)) (node (lf 1024123) (lf 6789194535126662774806) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 14630838362) (lf 17181687900) (lf 1335331)) (node (lf 4228259873) (lf 9372026979807314968678) (lf 4228259873) (lf 4228259873)) (node (lf 108807751488355205487591464) (lf 104459779162124) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244301) (lf 999913476820959258) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 846773497706709024) (lf 1138823)) (node (lf 15369314469) (lf 17046741118) (lf 15369314469) (lf 15369314469)) (node (lf 11953832472922519257092) (lf 127558583386124) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909411) (lf 6051198666989325418510) (lf 909411) (lf 909411))) (node (node (lf 43432789811215) (lf 3424599) (lf 7674701308757696561188) (lf 43432789811215)) (node (lf 1062952877965000868) (lf 9371981904228622581790) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535523139599) (lf 138001327063072) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419363561) (lf 855762000700489742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256777031044749778950) (lf 3408255) (lf 7674737344151785357360) (lf 10256777031044749778950)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1044959920871243838) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 972880883537870868) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022454287) (lf 12483354682) (lf 140753059151976) (lf 18144022454287)) (node (lf 11585104751532957843482) (lf 119861129461846) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076771388835266596) (lf 882790193923571724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1139548161054703804) (lf 7674701301061115166742) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1220741) (lf 3211559) (lf 855787294031331360) (lf 1220741)) (node (lf 15503515811) (lf 1135033558995271782) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 124804099964942) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 675618015605342222) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3244381) (lf 792724800056721446) (lf 2214731791)) (node (lf 91277957880799342247591950) (lf 11677581358) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901283135817486237712) (lf 1022424878559035428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818463007429755056) (lf 1044957168870948878) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410069) (lf 1026907585519583262) (lf 122058408656952) (lf 3825410069)) (node (lf 103915996881045) (lf 12482887738) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 124808529150032) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164312) (lf 1153049057888632852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282391) (lf 1026932874287022156) (lf 8560181070686570725444) (lf 105014166282391)) (node (lf 1548469) (lf 138553095848026) (lf 1548469) (lf 1548469)) (node (lf 131407277777095) (lf 828752495148040204) (lf 131407277777095) (lf 131407277777095)) (node (lf 9445881521099197104318) (lf 1153035863883120662) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 335889) (lf 3359035) (lf 1153025968949411872) (lf 335889)) (node (lf 12416524455) (lf 95668115193886) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1022431474555158548) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 7010483402019495477262) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 3391851) (lf 1153040263003439142) (lf 1204243)) (node (lf 7010555477762724118670) (lf 9298185929530488422446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 1044959919260631078) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 846764700808249364) (lf 2007219) (lf 2007219))) (node (node (lf 32437673615379) (lf 11678048302) (lf 1153030368606601272) (lf 32437673615379)) (node (lf 16577405079) (lf 9372026955618059157562) (lf 16577405079) (lf 16577405079)) (node (lf 122610245066907) (lf 140753059471464) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641107641) (lf 720658409925640214) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191075032088930599054) (lf 14362386518) (lf 1153040265150922822) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 139654083887216) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642343) (lf 140749299908620) (lf 66528037642343) (lf 66528037642343)) (node (lf 3416479) (lf 7674638252865355120666) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 3342661) (lf 140748226527264) (lf 1138699)) (node (lf 1400995) (lf 9298077834343338311710) (lf 1400995) (lf 1400995)) (node (lf 51132727140421) (lf 1044959918186889238) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 6789194530728616263694) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243006692703223812) (lf 3252619) (lf 103365904924720) (lf 1243006692703223812)) (node (lf 16174686377) (lf 8486421107193269551156) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070428668052) (lf 1022425979412856888) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 846773496901402644) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 12080685108) (lf 140750240579646) (lf 102815008776339)) (node (lf 3825639449) (lf 9371972922318135263308) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530088606) (lf 882786895388639244) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 2072827) (lf 792716003963699222) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (node (lf 175926021586976) (lf 9298276037806919712880) (lf 175926021586976) (lf 175926021586976)) (node (lf 136905372803303) (lf 107758314094604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162383) (lf 1153049058291286042) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548871) (lf 3178773) (lf 7231862355198526914592) (lf 548871)) (node (lf 55528894308389) (lf 15436144742) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033730115) (lf 124805307432972) (lf 5033730115) (lf 5033730115)) (node (lf 136905372803241) (lf 140750776483852) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3375437) (lf 8560036937906308562980) (lf 10403045515)) (node (lf 11745452171) (lf 125354929586206) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1022418280818081818) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 7010591488410552565774) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220755) (lf 3187075) (lf 7305766433879904206896) (lf 1220755)) (node (lf 3557187603) (lf 12080234548) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 140752723574840) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 999895884231999508) (lf 2040053) (lf 2040053))) (node (node (lf 12684894363) (lf 1035926879402246196) (lf 972891881338503248) (lf 12684894363)) (node (lf 12416622761) (lf 14630469710) (lf 12416622761) (lf 12416622761)) (node (lf 811075) (lf 738672804676943884) (lf 811075) (lf 811075)) (node (lf 68727329366109) (lf 7674674279463350894614) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335435) (lf 3490079) (lf 8560081971703559094304) (lf 1335435)) (node (lf 10846892702916925472774) (lf 1080989263820882020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758931139) (lf 1022401787338113038) (lf 13758931139) (lf 13758931139)) (node (lf 614443) (lf 8559955861018387841038) (lf 614443) (lf 614443))) (node (node (lf 87420906365067) (lf 3227993) (lf 1153030367264423972) (lf 87420906365067)) (node (lf 1433647) (lf 7896017207143898185774) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 1022431475360464928) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057856689) (lf 1153029266276384782) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546515) (lf 98965106622469) (lf 936845485690978352) (lf 10671546515)) (node (lf 11363716797751741530132) (lf 9298185932829023305780) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068487) (lf 124809469526084) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 7674728321559367811092) (lf 16712130791) (lf 16712130791))) (node (node (lf 17044242358287) (lf 1116994971229945914) (lf 999907981678657598) (lf 17044242358287)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474179749) (lf 792721498568917004) (lf 128108474179749) (lf 128108474179749)) (node (lf 1720444884832075838) (lf 7674728322658879438870) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 188423) (lf 3408175) (lf 103364831182880) (lf 188423)) (node (lf 3288670247) (lf 1144046255673950320) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 140754333843470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023323630321834) (lf 6493947546356924235790) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3391845) (lf 1153022670817132582) (lf 5435957261)) (node (lf 97318524510351) (lf 117659421818926) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027423888) (lf 1022435873675477028) (lf 14027423888) (lf 14027423888)) (node (lf 974947) (lf 6789077440436839301140) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 1134993976576671774) (lf 8560145035292481929272) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 119859250413626) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 140754334384208) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956300009) (lf 999883789738131478) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 87421577519247) (lf 117656804573262) (lf 1153040265016705092) (lf 87421577519247)) (node (lf 4228341807) (lf 126459138850916) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 828753594659684364) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751857) (lf 1044957169407819798) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 1153029267484344352) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 7527082316872943042590) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 140754333892628) (lf 6107553867) (lf 6107553867)) (node (lf 2072813) (lf 999887087736193038) (lf 2072813) (lf 2072813))) (node (node (lf 10403094675) (lf 3408241) (lf 7231952435987167510576) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 9372062977818008420398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 138001327194160) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 999887088138846228) (lf 2056419) (lf 2056419))) (node (node (lf 10404224882845061103626) (lf 1116988374025961518) (lf 1044936275599786040) (lf 10404224882845061103626)) (node (lf 16577454247) (lf 119860458373196) (lf 16577454247) (lf 16577454247)) (node (lf 1126020317460381850) (lf 738668406630367244) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445854497302812360920) (lf 7674584207470803320854) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 122059750080592) (lf 1318945)) (node (lf 12819226783) (lf 9298194966416557129828) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642341) (lf 101161244229644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 7674701303260138422298) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 6789149504627947126816) (lf 286739)) (node (lf 10773348927598900822020) (lf 16644087928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 124807320944652) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621465768) (lf 1044953867785797644) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624369291) (lf 3440975) (lf 1153018272636338212) (lf 13624369291)) (node (lf 12685025451) (lf 138549069316126) (lf 12685025451) (lf 12685025451)) (node (lf 114912724082885) (lf 124809469181978) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722499121) (lf 8560117990604973473806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1482901) (lf 3416479) (lf 8560145030894435418160) (lf 1482901)) (node (lf 12148170915) (lf 9298122882434240004148) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 124809066807384) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 7231952420594004721684) (lf 16980549813) (lf 16980549813))) (node (node (lf 10738679956) (lf 1135006071204577332) (lf 140751448539216) (lf 10738679956)) (node (lf 16711622809) (lf 16107044942) (lf 16711622809) (lf 16711622809)) (node (lf 1859747) (lf 882787994900283404) (lf 1859747) (lf 1859747)) (node (lf 1711436586065690716) (lf 1153022669743390742) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1597603) (lf 3277089) (lf 7231952427191074488352) (lf 1597603)) (node (lf 10847144907794593103878) (lf 1135032459349426276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026932878448541828) (lf 1022418280012775438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056429) (lf 6051207674188580175886) (lf 2056429) (lf 2056429))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 1153035864822644772) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 8486313017503677579310) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1044959918857977888) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789224625) (lf 1153030365788028942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7895918115861830975622) (lf 783713205641134110) (lf 1153040263674527792) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 9372026952319524274228) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1022431477910601798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 1153030366190682132) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551816850933027127310) (lf 1144016568860000314) (lf 1153035866567475262) (lf 10551816850933027127310)) (node (lf 9224227824150619963546) (lf 8855473100950141190230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003056068993060733092) (lf 882793492458504204) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358887647) (lf 891795195766030358) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1237127) (lf 3375413) (lf 7231979448788838760480) (lf 1237127)) (node (lf 3825541157) (lf 1144050653720461432) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 999883789201260558) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 3424615) (lf 7305766428382346068006) (lf 10805715087)) (node (lf 105015240155279) (lf 9298140893534214635566) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 675621314140225556) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 882806688208945208) (lf 10805780629)) (node (lf 12416606375) (lf 131953878499386) (lf 12416606375) (lf 12416606375)) (node (lf 51133398278171) (lf 15235530844) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456441) (lf 6789122477532624715798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122606218076303) (lf 1105998) (lf 140752388128836) (lf 122606218076303)) (node (lf 8523341871) (lf 139653278580836) (lf 8523341871) (lf 8523341871)) (node (lf 8781695141208057757862) (lf 855780690384781324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 141304291885296) (lf 7010483408616565243930) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1187973) (lf 3473729) (lf 1153030366995988512) (lf 1187973)) (node (lf 1400875) (lf 102265185058846) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1022418280549646358) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 7674584203072756809742) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 3506545) (lf 8560118009296671146032) (lf 12013723795)) (node (lf 7583703081) (lf 8043618184630142189620) (lf 7583703081) (lf 7583703081)) (node (lf 16443449541) (lf 124809469362224) (lf 16443449541) (lf 16443449541)) (node (lf 1859763) (lf 7231862348601457147924) (lf 1859763) (lf 1859763))) (node (node (lf 12550660251) (lf 1135002772669693998) (lf 1153049060304551992) (lf 12550660251)) (node (lf 1107989974287270054) (lf 136353133035596) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 191323345494092) (lf 78071499702284) (lf 191323345494092) (lf 191323345494092)) (node (lf 9445854497302006923448) (lf 7305658333195195957270) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805829785) (lf 14630469637) (lf 1153049061915164752) (lf 10805829785)) (node (lf 1144019321196232862) (lf 9298276031209849946212) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738601) (lf 114361826410508) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 8560172040397571784730) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 7674593220167616217120) (lf 1204357)) (node (lf 15369281699) (lf 16912449543) (lf 15369281699) (lf 15369281699)) (node (lf 55530236715075) (lf 124809065988108) (lf 55530236715075) (lf 55530236715075)) (node (lf 1007725) (lf 140753058463756) (lf 1007725) (lf 1007725))) (node (node (lf 1207006482449645572) (lf 3244369) (lf 8560118002699601379364) (lf 1207006482449645572)) (node (lf 15906349233) (lf 9150611968144450551838) (lf 15906349233) (lf 15906349233)) (node (lf 129756332400842) (lf 1022413883174158368) (lf 129756332400842) (lf 129756332400842)) (node (lf 13577312605488510795824) (lf 122058408312846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256524826167014998022) (lf 3539325) (lf 882802290162434096) (lf 10256524826167014998022)) (node (lf 1466515) (lf 9298140896832749518900) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 1022424880303865918) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 8560117993903508357140) (lf 2023543) (lf 2023543))) (node (node (lf 12617777300) (lf 981886982408585274) (lf 17181409372) (lf 12617777300)) (node (lf 32439015923739) (lf 1135033558256894030) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076773038304280644) (lf 1044917583901540364) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445872513900345131196) (lf 103364160094230) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 172037) (lf 3260709) (lf 999900283083882528) (lf 172037)) (node (lf 15503532199) (lf 1080990363332509798) (lf 15503532199) (lf 15503532199)) (node (lf 56630687948871) (lf 936826794463068174) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 7231799294908138962958) (lf 2056431) (lf 2056431))) (node (node (lf 783713206178758790) (lf 3490139) (lf 6789194543922755797030) (lf 783713206178758790)) (node (lf 34637770711055) (lf 9371783754641110941742) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 1022413883442593828) (lf 62127843418185) (lf 62127843418185)) (node (lf 8892402629997261095088) (lf 1153040261392826382) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410071) (lf 10604290078) (lf 855787295641944120) (lf 3825410071)) (node (lf 103916265447573) (lf 8412634134196832010298) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1044959921408114758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 8560226080294565445652) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282395) (lf 13691297868) (lf 1153049060707205182) (lf 105014166282395)) (node (lf 12685107381) (lf 126458467762266) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 122056528363532) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9445881521099734106334) (lf 936831192039817238) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335879) (lf 3227961) (lf 855771896305139744) (lf 335879)) (node (lf 7046897705) (lf 1144052852877934716) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022424877485293588) (lf 5973352521) (lf 5973352521)) (node (lf 16175177957) (lf 6493974567954688507918) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 3228009) (lf 1153030367398641702) (lf 14027071633)) (node (lf 105015105872015) (lf 136351119769646) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761491) (lf 936839988602601510) (lf 1761491) (lf 1761491)) (node (lf 2056437) (lf 1153006176934510612) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 963865986695086126) (lf 891813887463702584) (lf 14563942553)) (node (lf 16577454265) (lf 8855464078357723643962) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388745191309338) (lf 127558584352872) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956283577) (lf 7305631311597431685142) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 122608365592727) (lf 139646903238734) (lf 999913479773749318) (lf 122608365592727)) (node (lf 69823216705567) (lf 139653412798566) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243941) (lf 96763197653004) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195139) (lf 1153009475872096282) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384593) (lf 3227973) (lf 1153035864554209312) (lf 1384593)) (node (lf 3959775243) (lf 112160789856286) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1022435872735952918) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 7305658328797149446158) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 891816092124102704) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 9297996781644673400884) (lf 11879702673) (lf 11879702673)) (node (lf 134154915823812) (lf 140754334122032) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389599349) (lf 1153011674492731412) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627467) (lf 918833285130780679) (lf 104466221858878) (lf 12550627467)) (node (lf 1107989973884518550) (lf 8855464088253328293964) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 140202699579551) (lf 720657306387382284) (lf 140202699579551) (lf 140202699579551)) (node (lf 1040507) (lf 846773497035620374) (lf 1040507) (lf 1040507))) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 140753058463836) (lf 2617548835)) (node (lf 3825606689) (lf 9298276032309361573990) (lf 3825606689) (lf 3825606689)) (node (lf 108807751488355205353373736) (lf 140750239547404) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260685) (lf 8560226083593100328986) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 7010555469509138186272) (lf 1204359)) (node (lf 15369412773) (lf 17046683655) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 17181728780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 7010429358823966933006) (lf 909387) (lf 909387))) (node (node (lf 43433863553039) (lf 3473751) (lf 7674728330355460833316) (lf 43433863553039)) (node (lf 129754184630436) (lf 9372026940224896368670) (lf 129754184630436) (lf 129754184630436)) (node (lf 44535523106831) (lf 1022421579755667488) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074417) (lf 999903580410855438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777031044682629126) (lf 3441023) (lf 891809489417191472) (lf 10256777031044682629126)) (node (lf 31339638579237) (lf 136351522422836) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 140752723623998) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 1044938477575929876) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121435) (lf 1026922978548154426) (lf 882809986743828542) (lf 34636831121435)) (node (lf 11585104749883086422042) (lf 9298140915524447191126) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 130307766132933) (lf 936833390257324044) (lf 130307766132933) (lf 130307766132933)) (node (lf 2089087) (lf 855766398747000854) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3227943) (lf 882808891795603488) (lf 1351813)) (node (lf 15503581351) (lf 1144040758115811430) (lf 15503581351) (lf 15503581351)) (node (lf 117661100425350) (lf 124809469083662) (lf 117661100425350) (lf 117661100425350)) (node (lf 1859755) (lf 999881590177972238) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3277149) (lf 8560081975002093977638) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 1026916379263615022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226540187664) (lf 1022425978070679588) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974965) (lf 140752387686414) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 1035914784774340638) (lf 140750106329144) (lf 5972893717)) (node (lf 134702322458773) (lf 1080966172667134010) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601495359512) (lf 1044959922079203408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164280) (lf 5903651740395191353366) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326807) (lf 1035940073541779532) (lf 1153030369411907652) (lf 122606352326807)) (node (lf 16980091061) (lf 139652607492186) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777063) (lf 882795691481792524) (lf 131407277777063) (lf 131407277777063)) (node (lf 9408965512754617893054) (lf 8560262110191096102934) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 598033) (lf 3391803) (lf 7305793446681575456800) (lf 598033)) (node (lf 15637749927) (lf 8486285987109820284958) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 124804502618132) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 7231844330904412749838) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3457387) (lf 1044926379995136038) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 9371972905825460846638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 140752723427366) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 7010483405318030360596) (lf 2056439) (lf 2056439))) (node (node (lf 50029859659795) (lf 1026916381478387758) (lf 936849883737489464) (lf 50029859659795)) (node (lf 12819259559) (lf 9298276008120105762874) (lf 12819259559) (lf 12819259559)) (node (lf 122610245001371) (lf 140754334580840) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303956185305) (lf 999887088273063958) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8191210140627843104918) (lf 14362402902) (lf 122059078991942) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 138555109113976) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 855785088431357964) (lf 62129454243913) (lf 62129454243913)) (node (lf 3514795) (lf 999895884634652698) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 3162439) (lf 1044957170078908448) (lf 1006739467)) (node (lf 1532075) (lf 10603839518) (lf 1532075) (lf 1532075)) (node (lf 44535388872717) (lf 140752723296278) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 846773496498749454) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 3375481) (lf 122058408591408) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 8855355988668131672116) (lf 16174686353) (lf 16174686353)) (node (lf 134154513055892) (lf 936849884207251512) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389566517) (lf 7010555462912068419604) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776331) (lf 12080021511) (lf 936856487249707076) (lf 102815008776331)) (node (lf 8120639541) (lf 9150621000632472748108) (lf 8120639541) (lf 8120639541)) (node (lf 139652943790238) (lf 936830091722391564) (lf 139652943790238) (lf 139652943790238)) (node (lf 2089211) (lf 999895884366217238) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 15301910628) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969377509408) (lf 124804099325964) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 132506789404841) (lf 122058944577548) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p38995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce435a86b30ece099c06c815926ae357c17c82931842333401a825126be17dc46a89091066082c0fb8ce106a6499469083cf12bd4d7e22784551a7634b4029935d808201ea9adc6430c6e499403d9359809a0b9a41ac8fd10694d5e5198a3500f54d5637386370dae180c35a82930b554d4e069807aa6a30bfc03d520da41a0fe29a7c92111a24c829a6c15900f54d2e17c868505c5481e3be9206a6770e7499d855aa693137c207843e8a03093410444f989f21b6c2805347a646159c32384e709ca0a049a2c27d00614d0e207840909ed4d0606b84caa4330ee490c533f830e415a99ec31b06324b5a99dc86710e622e299cc77f0e5a1a1c3dc533784ea082294fc77d253d4b0e06a81f2913b241444e48db8c521a4c96188da91bb19c4258862911ba128a449c8c3112542ce8e7859521654cd60ac82672667036403d52a590e6219a468c8ed11a1246631492a510c51e8e48c885d0eee1e8c3658398a663492c485532f8d2a0ba416f532d8c5e18ac1f591faa4a71dec1e4816326520e6c3139252a6571dec0b18556a6530f24907488b9236222a953c585254d4c9e38f86750f414c9606880b0a64718f43768566a64310dc2db531f84ce0e42902c52906ed480e2369202a4031e0c90083b1240a0c6418d92da903b241c40e531da51a019a900c7830c8a0a24145920090af23f442b531b84ca183a46ec8dd121e223242dc8c110b54c662e2860ca62f196c35953158cde1e8246fc8df0c514c4e34187b6a62313642b0523982f648e2987c72f0f6d4c363ba87210f494b663c186f106320c6c96c85688fbb1f74486530b89621a5a91cc78324714c2618992b2a42f1e0c90b52c18ef2118c32a92c08fc71f8c485878aa60f0a143235305885a124a981c16f25dd4c0636e86f109f54bfe3c1828507c61a2c1d586e50f7d4bf633482a0a5f709fc1dc82a0915f246c45747a78eee1e9a97cc67b0f4d4bde486890f10d94bd60508e9ea5e7135c29852f1851605fc968c3dd0f064b42951c78306264a8a977c78306260f741d652ed89b6137401852eb8e6e04b41bb45358e6e0dda297c5350dc614ba974d2b125cf1ddc38f86750f4516ee2c285baa5cb0fa43dc52e38b16163c12052e18fc6236c31448b78c52242c48d88da8fbf1f7c45b47898caa15ac3bb92df0f1221c648587e3115e246443852df88ce19ec3bb86bf0d861e849248552a5bb243c45852db88e64b662388030a5af11bc2358030a49349244584411811e104407a8030a5ab175c2dc52d3a55a247a968c31307654b3e2c6858f00614b3626f85730ad14b2e39087a0911323b444452c9921a243c47352c7a4162392962c4d70a654b0e48d88e4a58324743ee88b112321f8c485856b0f121b0c2a952bf8cde4af63bb87a2a5330c4c3c183dd050a4a6295dc3dd256d4ae61dc829ca56f09fc189878325314ad62c4866324cd4ace39b812d06e14ac694a8918a55f1bc429b52ad920a233a955c27305754aa61dc83aaa42b485431452a7886e16ea44fc8d111da227a952c8ed11bd4a8e1ee83aaa543137c39b8573025a14da3d0c7770f414a7e3868794a53b05641c8529b84e60bb415d529982de0eca94bc8af252b246c485529391da2122948c0b7016a009403a812ea51f019c42c928d91c61faa945c3170de603c41b8528988121102166c0510b7e0b34120434b807e09640fd822086830d0436e834aa50f2024942c90910554a0e26f856281d303ac07486f2a5030c341d5527f8e6e04ba93ec30b06e147f639a91fca4f7143c28b86f2a4f349e480d8257204d49e61298255207149de01e815100f549d62c585c70c8d49ce38a8344a4d7014c9355271a0a2113c82d526fa4ce191c3c08182a4d349a4832845120e9417e82f844b0892418282fd06908a2417a936d26d20da1124832526d889e115482f526b881a10fa934c45908aa4182933c78304fe191a932c05104ba01ea931c27b0cd2149e23686468a43149c29086f2a4c3014c03d525fa1061a4483b525d8ec21aac307525b921220ca92cc15503e5495e06a8dca90ff241c43f52558eea15542ab839b115e1b143f1890b0f2115563ba885d10ca1f8c3ef890b116e15542ab86c30c321e420d7c3d3014206ba929c6d10ab14946927879112161f8c42e88f307321894369524f8c2a186c369839911ee2414430524d89be1e042b484710881492e48d885ca4931f7448e51ffa3fe15a2923d1711bda11fc8b952458e1a490a3cec77d0f39490e33392418efa0f0c3ce523f8b1216a291ec81711fa200291dc7370de548e626c8562a46f1e04236856690e31ddc33d84670f421b242a947e18fc221c291ac78f0c360e62919c21f2463162421685b0a45f1e0c13f83b0a45b09fc915c78306260eaa914c7772451488e3bb92230fc6242c90e885f0fba2474914c7a50f4e1afc309878aa43b0e6c362921ca44f2474912c90f10bd488e3bb885d12320e6c36587a4a4430c141cc521f8cce1c343cb521d873a186c3c5521b8eee22bc45887e30fba242c48e87890c261e8290cc27f075d485e13f83b906260ec290ac90f11b9484e37b86550f15484637d837f0e81483e3bc816307394836435920b92362462904c10f0689481e386879ca40b159c37883b0a40713642b352018ace47fe27284e7006147f62c58689047e174a8fdc7310f7d) (ReplayFast.packedGroup 6 0x246648c8683007a4e1414789c49e5719442c186ff0eea25c44d78273060a0e6442e891b118a213c2cc83250baa0de44ebc7070ed11a9650a82fb1e561cac9c386510dfe1dd435292a913ae17f451f896113420f3c33e82730f471e2c94a87a293af1dd402089d7274646da4ebd38505d24e1c4b889af078e275a8dbd1b70b2a4682448c8ed11211a9639593870ca21bfc95493a712e226bc35283c7270a175423d53a7a5d24e8e1e783cb129d1a9632885830eea01044b889af078e1a9423d828f0b2a45c2954c31304fe4aa2795ca150ca21bfc3ba83c51e5617f49d18961166e4e9c4d053a39e5617541e28a150ca21cac37f82fb25d22cdc23d93130d060fac48c93a30c8a0a3c35c806f0082126426353a38d0600f44e2c647031e005c00a855f0305246601e819688f719442c186ff0eea01044d7891912e209cc182839908ba217448d88c51216165c3c8847b09322712795ca151e5616549c282e9078a194401e86ff0eea4e8c79e53a784e60c149d2c3990fc71f8c42e4f2ba70a0ba41e28651007a010437f87751e564e8e3c58321273f245c3f083f893af26bc51f897104e60c141cc938110c6088c47689d7109219fc15d52e98eea4ba43c546a58082246422e86470d4a275c24a939ea7431444379539f88be271248cc9af12e209cc18283990cf224629cec30506494e6e14f93998c8a12629b3c70726cd2cde01f8b36a72f0c341db8348a72b00fc17c827b053d4e4e4c6938d8e124e329c8c63b0d714e3e9498862a71b00f401f830b2719211648d8844a71b0e2c1a3538b8b2a35729c4c24519b94dd69ba8066a707019c9ba80989ca70ee44d44b3784fe2cda6b3d383007e359c0618e52a70700fc9c153878d061ee29c2c03f0d6a18ec14f5383817a02ec6d153818d0217329bfc57726254df601f8041200240e42ca902ea6e7492c4355369807a010427f536789b213fa2d4c5890b51233e4678905111d4d56189836e8b531c1430185a8966f0ee415149a38082126217dc2fb008219044d1849500822cdc4db49a385f600fc4d186430d5e0a7a69dc5430a5934b647688ca966f34b46a3496f8cea16da3f4c8fd0fd2019a36bc4bf166e019a17dcd3b1346181c31b82fb0d7225bc34693670dad355637e86510b060d1c1028d4da6e61662453c8c9120a244236bcd470dae1b7c9b18cb301961ce46a68457028612fc44b88fd114e150269dc6d70dbe268c303863705f61ae44b793630bfa1a3439c8d471966032c9aa876b1a9a050c6aa84451a7603449b44d559a8e353422b86e90dbe140c29f88a711fa225c2608d551a7614cc0689379829601ea6aad2891a5b34b423e8d54a6ab4d542a3807b01a234ec28a8d5aa6ab1e043bf935485930b241205369871e01ea9b1cce1199a1daa451c8a31027241c4094ccd82aa33324b7c04d00a64d8c3b2896f1a764da247ac90f11ea1b4a69dcd471a76127c62353698dd2013c02986df0a66271c6a685051a7525be0278c808fd71fac03348a583da25bc40b4833a6f203f4404c8a50ee7242440442fb9066268c17d93690baa1dca9bdc56b16e54de62298540a6ef019c0499375a6d61f9a3b9c6fd0ca2160c3b986e90dae13dc20a859726e7232448289110f154da6357876526e6035c684cd0926d233da9b9c7650d5e181c6848cf726c601ec0ab936987ee32ca9b1c051009e1b7c3758372a50b037c08c42fb85f64d8a3f9d2850fe50bee31b82fb0d72268c303864326d20f149b9838f00f6034c171877f0f064db45b083cf15694db61e5936ca6e70f1437586df26e3013c0288376a6d3268c3b282fb0bfa181c41985910c860a849b4829ea6df1c0447bc90511ee1b4a9b4c7810efe1ba436f8335044200bc0108d2108820d542999354a6b723f4453534f90521ff648387fc935b229c4b7c8fd10590bee4d188330dbe1b5c9b4876b071e0bea3d4c71f0cea14cc21887a925a616da17dc6070bfa1b7c36b876b26de17542c187730dd225bc17d935b00f649841e2804f147a14cc33a871f269e27a24b7c6070bfa1b7c36b876b26de0e2c2ea85830ee61ba436f878305fe01ec930804f135a28f44b7898f0a6619d438f83cf04e60c144f489d507324c844688862a6df1dfc52b838f26a1227e391850b113e16da9b6c3c715d14d3e3d4934f13a94dae48487f2a6d3268c9b3c76526c54bde0eb837299c3055c666c0d500f5268e41986e70dbe18dc36b86b50d661da49b3826701b2268c666807b24ca014c2e68ce11479268e4d18ccd807e01046af8ccd0b2a34b24d1c0d90dae1b7c3b4826705d24d9c03d92650c6e1b9c36f85cd00a61bf432886d70ed20de43bf87730f0633844d18a4107960fe497b878a99c3357c67085b51a7520ce4198d14a6cf1b7c36b876702b21da2419c83326c71b5c36f876b0f021dfc9b153658a921daa9b1c54326ab15e46ad4c2193fe280c03d48d580ce082c92d87e6906720cc3b2826b26aa235461047eb8fd603f4471880ca6c31504946c067251a22a2610c6370d721ba432186d709ee13ec19b815100820a7c110802f004210bc261807a91ab4d5441986af1a8e0ba42fe83790c82308424b88d4966f2cdc3f4535f88ae050c2a084c116fb229c59bc8fd112d235646a84811aa923563bf878316ea2cdc5be83cb241a4b9a419d3550efe1b7c31b86d70d1a)) (q (ReplayFast.packedGroup 6 0x4a12475c58512dd238e3bf937e8593014416448e184ce333246fc039266d140601c8500918f013c94848c38cd20a8a1cec77b0739165e2c185968b6f16142db420f8072083a105c0390415083601c820c841300e410444238076108a20fc03b083d107601d841c884300ec2104097806a025a049c0350125025601a8094813300d404c411b808e046a08cc0470231047e023811e823b011c08e4117808e045a07fc03701fd028e02280a2814b01140524229809208a2115c0490455089e0248226845f01241174103806e040a212c03b0849084601c8210845b01241164101806e040207ec03701f910ee025843a8873012c21c47a58eee1e922dcc5850b71226648788c68fdb246c3f6401391c6004a43cc8e310f120de47188368fef238c3fb484b91c6212a401c8e31005220e47188989103238c44147d991fa1f6243bc8fd10ed20fe47e883e902f23f440b480b91fa202a439c8fd1101215643988549143230c45048279186209a46cc8ed11bd232647688ea918324144814851920a214243ec905119121a6434887c915b21a4456489b90d2226a442c869110922ee46088d8909b230442648419182210241cc8c110711f5e48487d690eb242445d4843921221d240fc909103d1f5648387d49077241c41d46d391f61b4a3f7c8f90da51fb647986d28c5323843144279908609e2033c7ef00cd1f9e3f680668fcb1f9c03347db8fca019a009c7db00251f663ec80128faf1f5c00952d58cda161496a53c187ae058c1cd86d10eee0e7431386cb0c424af4458c91d121e22c42ad52f98eee4be21ccc77b07310e863bd83a087371dec1cd439f8ef60e7a3c8c7750f211e3e3ba878ea4271dd490945578ef2155a2adc7790ab5154e3bc85528ab31de42ac45998b0616622cdc5830b3516762c1859c881b014c2065365809a4d92352c77f0d494e1e3bf9386a64b013499253818b164e029dfc66925f54d260299348a4331e0c90c534b84f64d2a989c77f26254c3e3bf930ea4ff013c93f42cd84b60b3290fc77d243d4a260299288a77b19ec96552cd8f024b32941c78125054a063c19280a4bb09ac92e424180a20902223c053088d11060298440887f014c21f444580a611123ddc77f0f751ee63bf87b88f7b1dfc3de47b78efe1eda3dfc77f0f7d47ee3bf91fa8acb1e042b245638f02158a1d9c783076515a63c085688ac31e042b045678f02159a988c78126211e663be87988407163c10144138b1a104a059c04d016502de02680b68ba7162c2e9412f809e04ba05ac04d016902be02680ae8163013405845ab8b1216aa2d7c5890b5d17462c585d08b9f162c2e745cd8b1617322e5c58b0b95088601f8220885f010421743ab8f060eaa1d6c78307590ebe3c183ae87631e0c1d845ad8b1216b22d8c5890b611e6e3be879a8f2f1df43cb47958efa1e529c2c04d27094a563ba9294978b1dd45e252038f02480a65dc03f197516a632b85a8a72b19749ca53238f024c8a971c05125c51f563ea8012a77703240669032a773225c26053b787ee420a9dac0af01124ece045864681f7019c07d87730fcd110e221858d081e1bca9d8c6f301ee4eb29d7c63f05160a2437984e189c2138c01853ad8c7e4eb2419c13f007620ca9d6c63d2757024496752f7a5ee0dba9d4d04d274f44fc1fb9102a74b19d42dc538581a64d92206c40d08814d9604580b0a007422c1fa9002a553013402882e09093162c11f8848a52b1de43bd8b48a4431c143018766a36f0c4c1ee92ea978b1de43bb8bc4a147163c31f8221053d40362c1858517cd3cae383936497631c7c3908bb09a2f0e3c68b47718e521c1c2a1876a8edf1dbc36a87709def05340a5876a9d3f1c1c26c86f29a2f0e3403d4cbb80da008411049c59d3e46b424f91a68fc71dd43f1490d84e60f5433e87a38eea1e8a46bc6fd0ca21e2e3ba878a90bf09fc14f46a58e4a4e1a17dd39505f511ee84c8f21064244fa17dc8d712b628544e286a50dc2162c02085a9007e0bec42f9387121a28fc4d783c71976345c519859508f524361e78d1e90bf1a9431f803f138a285414f82e90dfe1dd402085a9007a0f146328ccb06420fe4436890f121a217c3c5885d0ca2267a6e2c07100de07ca4e2c6a5077227126a6c4371a69271631f89a1807e0a8a352c6a511af4e344be478d8eea1e3242ec273244121262fe872727011a9650a8775008216a439586a5138a2cdc42e895f133e4e8c424485d83ce285432886ff0eea00fc9d193a70f16242c486891b121e217443683fd05d20a7c46b826f244226824e2c2fb0e561a946a680410b5228cc17d86a50e5627146a6c07100de4c4c9c381c503e5288e1478646938b285459b86510dfe1dd44b889af04e60c141e393a48d4b01042d486a513fd219e59b899e909319f402085a904e60c141cc886310ce23b44398849124a4b9c51185fd2702235c48cc22305d20aea46bc5fd0d021ad2465c3df270d1a9650a87390d4a2cdc48c93a30ca2160c37f8775007a00cc01f80410d1a4e9c80690a31dee37143c5813b0186244c48688ed121e232c43685990baa11549c282e907f20dec2fa88d711b223f446087f50fda024c000806692330bec50a86a5166e1cac48c938712e226bc1e38f2a92330f1417d8a150d4a2cdc3958f2b26260fac32885830dfe1dd448c85d51a99) (q (ReplayFast.packedGroup 6 0x123c82a806300be13c476f883d812616f6a4b80fc891f115c829883d01a63974a7f845720a620f46d680d31cba01fc06c901f00ee543c7a98453209e010422690510812014c22d905b00c6017c64f8ca108ee123c248843f0882140c39985b30b7a171432390132a2602540fa800f03ee1fd480288170b4e088408c82810e2a069c26b80310de603cc7e7483daa1e3d4c229904f089a4144204805308ae414c22d905b29e2018c0328c9f19424d7412f826504d2404c802901f03ee541423b848f092236b441e8e5d087e110428185b30b7a08ac32388410112206c0588199023920f602f8065055e01fc41e8226aa0b1024a8354ff88b6416c229904f089a4144204842f0b4e40142c8845720a6019422095050b66171406c9013203e07dc15794feaa2f07dc105551581c203f2a7fc22929fe082aa89c05f00ca0abc03f9511845220f604a936b1079543e226905108a6413c204905929e714a421f54f1a9e2415422b905300ea116ca79550d9dbe0c84106550b91da542640a877301f9541e2179505888217e4264550380120252106c06300ca0834a7e8102aa0308aca7fc83b106153f641c880ea9d301fca7454fba6d61ffaa7bcedf00c6017c23b8dad00fe03f4a4b8094a9e3151403a94f720a653c4827845529e753cc82d54a181fe528408c54f18a8a53dc82994f90a8a53dc829940524e201e4216854929e21842a7cc075098d53de225845120a2501482754f5862200c2a79c4cb29e31aac82e54efa9862002a74c0a529d21ffa410c0e302d2046440b8820a9db112c22b905120aa102421f94eb8a2a4162a74d36b0129539e040809329cb05a4a71c81d0fe1538637786e106e5537e36386cf29bb4af4a6dd227073153661308220a9af1cac1b754d581aa4962a69c4df0a61534630992bc914f229c2cb54cf8d960e62a66c0e3022d532e05f80bd204553260a883370721531e04180a4a98b032c0608e56a987205c08b4eef806e00ec01c8eeea983137437954bf84f60b82a5ec7350ba552ee0fb822aa97334c466c85b51a9552de41c87e6a96b138429854b38e3e4b9c96988eaa96309cc15f54af8e3e4b9c9f394ad9182247aa55c1f7041152a6218850ca94f1e0c189923aa9270c4ca4954a5819e02d2a51c0ff29431dcc40a549f8cfa4af2a4ec1a71cb9526e4288326a933094498e43af8dee1e321d6c3ad075e1b9431d87b8a92f1fdc406549580ea0c02a49c3db050a0ecaa48c8a30a79523e38c87a4a75f4ebc1d554778e5651daa46c23f06ed522e32a878ea91303b409753d187164f42a43c79f0afd521649189150f4e1e9430986bf0f214ca61399328a9070c4c37954778e1251daa40c7150de551fe31383a0a8fb0f64a3dc67d0f4d4f4618593d091e71cc434588f2a8f30c54120547787161daaa3ac30b07160d0aa39c27b054151c613d82e2a8df1c4c379546d84f6191aa35c0c3013151a634583e30f7d519e10f8348a8a70edca295465821e49caa31c26106015186233867f09554f5e38993d6a8bf1ccc379545d8caa2db2a2dc7250f75516639385d2a8af087c1a0533b8caa4ceaa2ac21f0b55514e18683aca4671c449195451814219fc15f544f8fda242aa26c7e91001512e32282a0a893119c050867f094d511e38a810f09f5511627d84f90e2210baa21c6270ab5155e94b8556a883109c27b543f821e065aa1ec075099950ee1868344a8730f4497c522f877248baa1bd2b126190a6614c8646a86b1dcc3f25433843e50c633185b0a85f05ec900542d88da506aa15c8c110c150a613f83aaa84f0f24a01449b8cd2126aa12c6510dfa1e42a11c089016d4a0613f9280a8430a2414592eca83f11b4988521b8dfe486aa0ec72d0d0e1edaa0dc669092d486e90d85530c32187c3c892b10f4150661e887a4a82f184c3d05415a416154c30f87a0a82717543b354118baa10c42e5540f8a721cf2a06c4d909ed502e958878aa813034c1715407860a500aa02c409087d500e3c593310735500626b84f6a7ff066c7d240a9850e02a417153fda0ee4fee837849f1cd54fe6421841ea7ef03b493f53f590ee10929f9d2dd0aa54fc620e886900cd4fbe37c8596a7db021c05753eb8fba24029f4c26b0c154f9e37c85d90e7d4f963838766a7c7119c26888cd11a64b7444988a10ab612ac0d3850ca7c31f9c4208226a7bf0a141d553dda676155a9edc30507354f6604380b6a7af087c1a153d584ae092447d53d3885a13da9e8c70906894f3e08d88130fb54f36388923ea60b198498253cb810e4c929e4c08701614f1e34593c58e4a1eda9e1c46d0ac14ed6345930ea74b1a2c3de53838caa1e42927c661249d4dfe332929ea6bf1bdc9a3c6550ad64c8499dd2970f214cde06980b4a64313442b592e588c6154a948ce6b0346390a942c2690c1549462338552a49f1c44216923ea49b09cc1d0488f84d2183a285c88f113a142a91ac0d10169437686e85b523b948762048446822b044c08a87d50fb51ea63bb87a8a3ff00d49c14d558eea3552851c781268d3a7e3bd933a91bb117c46e4ccd8eea49424b7c7752469246e02693b4921f1624851489f8b0a227a484c78123fd185e30b924e920f1dd490e490581964d7a481c723264123f6029924c91f716149d248f98f023a7a465c77f119523ce3bf92e490bb1dec42e48ed808e) (ReplayFast.packedGroup 6 0x165aabcc6e30ed955de395838b24f955d690587a0aae7043c9e85571885a13faab7c4df246d51563319454aadb0fac097556b8c0e0bec03d556981de03c4ab3c7590e9a1bcaab2c1a729d152d60158025024252d2ab1c2b7044d08261908208aac31d943a883590b99557e07880ef0de521ce06080950fea21cc24f8438aabb1a2416f555b829a1474097555981be03faaabc62b0c721252a2cc60b28b21842aaac31905120ec2a93c449080a03f4a93841c845316d411455538cc616aaaa8c0c3006a04ec081880d0fee4c74aa7c001012955362da822aaa97170428d8446aa93030c01a804701be1faaaa3c6330c8a125aaa2c7610721541e3b2860d0b621d94a8395438cae1832aa0c6870f7d21363f3884d05e554fe024803903ee2354114883b10621f6c2f4820aaa7b10743fdc8690ff554ee307953980f2152aa9bc73107d61eeaa9ac0d9099947c603a854aa1bb43748f8549580f25252a7fc835107e07dca7f553381a6132aa98c2ed22611ffe3ff936b012554be180826704d21dbaa96c4d902e2158aa95c6d50dc613ea3dec68b07da1ef2a94c62b0c72125aa36c66928d9549e4348810aa4b055c2a55523827e5452a8ed24b2a2721ac1fd55118d2247e246ac0390bbe175c46a550d80ee132aa83c7650c1d53fe10585d7045553de22787e8a9e3036426554ed8c9a53ae37f878aa55f1cdc09692af25d549c639a8689047e1732828c8c910dd413e333870f8e1e1e721bac051028e08cc03d436d86ea1b941b64c9f84d61d9430847d5827e037c282811a8bb7152c38387270de5083627484ef0de50046008901f041a0364829845129da413a106c011203e0834827845508a2416c82986af0995123e3348498841b004480f94f100820834829844b08b2414482d826924c108360208011203e123c82a94f1041a09a4357807b009e01347a98e5d09e23b7c06f94f70999083693887d508ee004480f804129e2014c03d8261200a096c80981f704ce40b46d6905b091e4154031805f00ca13c476f8321041a040c2ed8807101a20ec3fb8229012a0a9c03e807f016639723eac011203e0104a78805300f60984802825b202607dc133902d0812123c82a842f09e21644a864011802236b2288c0f30de50166016843e8023004402c442381be03f202cd27120b6115482780592809106e140803080b3123ca75905480230164802803f091e4154a78826500221d6438884ef0e2a18348279057197608841a585b308a2120c03d81f52026414c0699512802301648028265091e4154a788c9f194200448288449209e13a42d384230de607fc20d822088471d3430687330a95004624790550022170428d84448023123c82a8c9f1942004428884230de514462078511087d108e02c900508370cc481e401180b24014132848f20aa327c6508011209e13a42d386f300b707fc110401180b2401413294f1007e498402d8edf08a2414c0698e5d083608842c8807f00c6017c04987f5101621dc07e80110846120c82b441b80fe0164802848f20aa017c0328c9f194200bc0fa81fb03fe404c37982af0a22415c22384830b66544219fc265005603a419f84178b4a0882116c5a70c21016e02c9005007e123c82a94f100be0194278904f20ae115422484510906416c828905304ca49840698e5d00fe02543fa883f10ee016c2d985c520260abc116405baa461644211840308810166a8e904f08924144a8387d508363b7ca7f825f202607dc247905500be016c02c806520ae120c04c87f5106a20fc1058417207a06247e780810fb2038c7a9851d045616cc222551d88363b7c24784f120a953fe01e848f20aa53c49309051089213c482747f980c6017c03282091072203c3fc94fd81fe4d7600480928837541c3ea94f129fa20f420d90510892413c9ae804f009a3d4c72e80df00fe53fa41ec06300be002c007883c88371f54a8394f100a653f49ae904f00f6005c00d848f20aa018c02f80652a3a203407e81030012037c070832101263d4c7e7902d0fea147441a812f088e0d6410581c70b66404c20d9513aa263972a8ec05f00ca1fdc41b80990836082aa7ec06300ca097c1359013205a07dc190810329fa0822a83c7d5091e4154031805f00ca416c9388455209e10242788edf2a0e1fd404980990012002c23b80fd085e20342c8950f906e082aa83c48f20aa115482784f11dbe0104a78806300ca202c41f80fd0206002400783212a1e40b42ed92650456404a3eac7d520b649c422c845520a6413c0698e5d00fe123c82a84f129fe3b7c06f8f530a3a50123ead51d209e114482980d31cba01fc02f950700ee5474827845120a6034c72e87d5001e1124828848f20aa019410585910836548c2d985c52a26404aa91c0770c1a150c22247d580fe1124828848f20aa017c03280930fea1fe43f88835109a1f5410581f503ee404c2e28241054e0bcc34684450a86183a3eac44920a2017c02d805900ca164420b87d503ea07dc80985c50482182c153868d05e55476a8e800900fe39740699053091e4154031805f09e23b7c82b80fd09025486406951f8fee0262a8ec48f20aa018c02f8c9f194213c427484ef29fe3b7c06f80931ea61fd44058103064240b4a8dc35d06a21bcaa8cc3630de5543e02f806529fe003c1059507906a54163fa8092a9ff)))) (q (q (ReplayFast.packedGroup 6 0x53dab4fc017003e01ea19dc015003a01ea197c33b065e1bcab44c1cb2d115a762418094ad37011c09987eaad33035c2635697881610ba47ac8f5119a16eab4ac515087d5a4e025840527e15a46032883d041620d441b87f5101a024c00480fcad1f0cbc110568d96d22ed42b58bccad1704eca8a56898a3259d2b43c5a7085d5a1615b80a2ad07127c0525681834e0abc051567f834e531a3f5c0370fd559f601b813f08ae1faab3dc1cd27d959e603f967788fe0252afac65d2be959d60a69488ace7135c29b5671878e2172827c6f70f150efe1df904e858f0b1c1688646acdf0384a93566d83965222b35c505023159a60709667864203fab32c0790b8a183ab31c5c5081926b60f689ad0a7559862d2834aacbf053428c812eacbb012422785b50fce2104115565b807204e4023845b2931596609a80e30336229408b565781c2202609f80fd101214eab2ac52301e204bab29c4d70a861c1c27e56518996131cb27c65b0931593604482c70165592e0f6928701f959263ab8390ac8f0b2c12080270165591601d84532639590e04180a2ac8333941fb8cf8ac7f021c96756358c7e58d2b1ec38b2c1558ee027963980a25382b1bc04d00d20b9c1805635854658a415052418cce1b649205633826658c606f8116ac4b049c9d64b7f8bae2dfab11d6231a52114469f5389ac4a4e24664562f901a03f2b16c0c32c57020404956298b12163ca6c562783860b9ab12c251049632d265ec03b007232f2b11c45908aa3492b0fd61f0fc9588606180cb182953f63f487e50fea1dcca7e561f8ee6040ab0ec3392c153376b0e8cf1048e3372b0ec2550496333ab0dc0c30102584ab0cc07700ea0e42b0bc1191147228c29d561581764c72b09c0930fe71fcc0f656119026045ab07c5890b165836135860cac1716242c79560ac1358245e385e717a158262ec85dd1791213e925884eac0f16546515605826a0462b01c04b008e31d2b00c14b2bff1b84376858b0b1a110429955fd8dc21bbc2c5858f04820fa41b855fb86fe2beaafcc5890b1e099411055f784ca0a7aafac2ff0d71243e037807701b2243aaf9c5890b164fa4942848cabdb57b464a55f191761f9aaf7c58b0b1a145422355ed8b6a3292af5c5d71ab957a62bb95e7a3e2132aaf2c06710d21092af1c91d244a0e6aaf0c5890b1601b430555df83760dc267dcd0507ee33c265cccb90b2a33ea676ccab1a060fdc67655d582b201ec13395d4abb30d2c16f55d584c60a7a6a6c6e10dda162c0278053140e14dc4ef8d4d139d55861318220aa331c042ca83248ca732646498321189512366588d0707ee33d2230c2f90d691066329841908c21232a48c5890b1601e4305545591724a941cd528d8d5e53c2515c17902ea00c24c5c66f0e324af24c2c71328a925a61c887392922046a295c0470a56390a2e4d28d0a75171e315863305c514ae02580491d5e39ec4c285c50b8e1724aec852b0ece55843b4452b988a311c0248e7b00963abc4c285c92bb217144b4852b1d6e0d8c10695da8a57012473d83591d2226141b28ea3267214aa4b4d5d5009239ec1ac8e91188a311c0258eaf130a1724aec85c51d820d2c73989691d6e28ac39d898b064238a4276951892d3012473d95d5069639cc6228c4700963abc4c285c92bb2171476083630de608342758968abb3012c75780491cf626142e28ec10b9257546238c450dba1c441ac834b1d2239ccaec8eb7041a13cc4b4cea712d238a24c2d5d5009239ec0258eaf009e311c622836b06c60d6474889850a3a14943b88eb70e220d2caf08e732bb23b024c2ce91009239ec0258eaf243a3a9caef87070e220d2c73995e11d8257642ca8eb7130a13ccaeb55e184be1832aefc04b1d5e311c22155dd8696576e331923e94573b047538e730b5e28aaaecc7110e0e28ac39d8ea7131613d4aebc3211c5157560248e7b00963abc6238c450e2a57541b18524abab1c540248e7b00963abc6238c4506d60d8c379931989b610fa528c25f263128ae39d8595145521e643c88a892d30c842ca89848a57012473d804b1d5e171411f8ec10e7629441e789688a4b149429586f2aba73a141fb8e90a4ff49fca8c55d1856e42e2ae7c6ff0dfa2ab2ae6c221069609942e643ab86320a241d555cb8b62099491f55c98cc210a42d855c78e961d5c37955c5819e4fb2ae1c04f009a0792ae0c46d0ac94b6637892d892131914144828b121156fe268855aaaeb0f7c8fd48ffaaea23fa411c8031045520626b9480ab7b156c3ef892327791af6a0587a08d771af431586ba9207161448155bb835a396aadcc149025d56de3c8929724a154fe128953eab6b15c43df55b3a046414c1f89032ab63244c4648692a5b315a423992d8ab5f137c29655ad8e56520aad5c5e70e79520e3c19482ab53247c460873ca9eb09f414094f4a4631c4491855a7a57a18841cc55a586fe4e72ad1c5f90d021acaad0c37f060a23d4480873eab3f10dc9de89211122128aacec16327b5566e21b889eab334dcc1fc55978efe1cc4acac30b0de5564e21685a8ab231cd437952338cd248caac7c46d08e210ba14ec21f0cc60a72ac6c89911cd562e216958989f213fc26b854aab0f055cac2c0d703e5560e188810506895606330849888370a941508215083555fe26c9446aafb043c1a0557b8bae) (q (ReplayFast.packedGroup 6 0x591487c90f50b46184421cc4c3085d0b4e15280eb01ba007c00b875909de43d41698f77026610e403d854b01721fac22490f70a2a43fa21cc13301d6055c197901d21ee1124aa442d3854a03ac06e801f002e053403d80b905a61fac22490f70a3a152a169c0ed1fb2020400b801f029a01ec031813b027a4074871833f05a6033c2d290f91cfe140c28e90f7080a21ca04ecefd19ca339c04e8133027e04f47bb90fb21c655a42d0955e813b373477e80dd003e005c01680fd013a02e406180c70176407487c8e7f067e01ec87d81490faa43dc21c85c08fab3ddc40388130fa91706012801f002e00b421f80b1038652d204ec0dd1dfa0a940758025003e005c015802d19ca339c3f5809d089a43dc97684391145027677e8dcd013a43ecb6990f9067e065a04ec2a501ba03ac3f580fd101a1fdc012801f002e00b46728ce7012a0034040807f1fb239fc07680f501e63ddc379809d21f6552c87b844b21f20cfc069901d00f6056487183f32d7a43ca04ec0dd01fa00dc016809d21ee10e62e08440854b011c21c8f76813b113404e429b853618cc1524a51803e005c2e1c7eb017201ea2d0c51f0b4910e6016804b009243dc85c812b0b8a111a1b5c0450fd50cfe0ab80d72d3d0cbe016969521fd0b4e06b8dcd08fe43e204ec505008e03ac06e8025100e203443f8813263a10e4b3580b9013a0664b7840eb865e438c12b9101049e422c12490b906d63ddc030805d048603746728ce72982039c075833f1fb21b542e18a51054e1cac1b3860d21e616840d481171032200cb218e7f05a60a82a60c32f29820c4493954c1803e005c015802525da0cbc87182572202093c84582430442105c2d384fe94a300ac12083172b21228e18b86f28b7f16fc12086850c1d2206b5290fa90f321e429d435b82b25a9a197cce719ca0cbc845824521720d6c18b80250056005c00f802d04a2440444085c5088e1384379875b14a251bc06e836b1eee018428196eb02352206197908b048a42e41ad825122020c5c6728ce711021d6ca604881a1ee0cbc845824521720d6c1289101062e0dac7bb806500c2090c06e8025003e005c0158ce519ce228c0ac85a50a06138408d86f3103213bc44090f5080a10ec2d9860d28de5a9a451d0f706d63ddc032806101ba43ec28288a302355bbeb648dcc865f0dac7bb806101ba00b4197873506b61cac39b90b9049644042d290fb088e43dc282811b102a1dcc42196ef063a0ce407f8efcaddf0194121802b044216442d390f5080a10822d2c1590a950cbe6738ce5062e169426e86f3065e440412590b906a643cc1b58f7700c2037401296ef022e06640d181ad203a39fcb7ac0cf01615bbe015824304421c14b75c8150ee6018406e96eb01fa3bf2b75c24302a20e424b4d5db044116962d28ce519ce137419745a599ca339c19f8efd062e0dac7bb824301ba00ac11085a50de6138c07a8fd912d2055480e819b2c6125a61b58f7700ca018412180dd005a0e442fd876521f6111c87b850512d10dae1218ce519ce0dac871835906ba42e4125824522025bac845436badde33946738249049e095c85c908b22020dacb7a56618e2a5982b7ad6612abd5bce3ae955eaddf0394b7780ef24e55bbeb7991012dde090c6728ce706b21cd485c96eb048a422ab77d6ef22025bce12582572d955bbe1218ce519ce5bbcaaf87130e121832b78c0b11cfd5bbe07280ef2ddb1b541ae8344add703c4015955f065e105ab74c1a1033a3ddc0768fd8a8df0c2ca3756e582ae5b92b73c0df0266140ca8556e5819e5b8e0e181f2adc3037c09996df901603f2b6ed6dd21f959de0639676adbb06146e68fd92db7031cb68c4812d93020404a56c5826a066c4528118ad6b09ac03d56a5ad4a055cb628fd92d923ddcb5a96d1034e5b5473f56d989b2159ab6bc1572dab033c0f956d1ad6a5b147ec96c91eee038cb5296d10172035c06790f91cfe373404196d3012a1fc440e90ff02d215342bd56d3890243f2b68d6b52d4a5b3e0ab81f2ad6b5b147ec96a521fe070c73f808303325b247bb80e32c623bf42788dcd21fa43d405d84832d3a1fd440b88772d6a018c08b5631826658c2b64d6a502ae5b24083812f2d9b06fc87f56cba1c60d6485c56c9832a5b16b528157030a3734b628f772d8f06cca4456c59dfa43f406f813301fa20343fb96c521f2031c240809500fa01fc73f80cf036a02c2b62c0d702ae43fcb61c1b903e55ade30186570d695a9680e96a52d6e066487f96c31dfa13ac27884f3020e043cb2f8f77034239fcb6290f901a64e14b2856c5a1ea43f46e684830186068c87980470076339467384ad08a2126c57c96a10fca5abc1bd90e2ad8703e40cb56c1aabe04bab5fc15924c95adeb5b90fead7b073405856bb86c20da437956b7a03a5a94b5b563181fa201c4099630ad6f4074b5b96b981863732352c7c50d495ade87e901d03da5adc415815309e2210c2a590f52d72120c6e656b9ad6a115488087650ebe4ea2b5bd01d1dfa0644b5996891eed5ad620e8403080a5aaab59c0df2c955ac607281d3025d5abe1ab834d0de55ab61329260ad5710fc87b56a1a6d6210cb5056a989b2158a4a5c94b129201eab53c26b07215a966728ce70276050409a8efd21c63ddcb51c4eb09e6546ab50c483083a003404a54f78096) (ReplayFast.packedGroup 6 0x568aa65c0c12995531606694c4a7ab1c7c9ea48fb8e3e23ea476c13311d923ae38f88ea91c71cbc47142c984b60b22465c731119514ae022852aaa831cb4aa054338e2650cab93c2ed2b315c960d08e8cae470bb49cf94ecae430f7c91556b986225ae2b8fd2d7267a05cc1d855a58df656929a2c58908da428c24c864702ea05e42149344ab330f1cacc9670a8e70be4a39571da54a245c3c6569b8e4a5a6ab8dc1f103de01eab8cd24b07315726389821f11865724140827d00620c440828348ae2f184c30d94dcae2b1a1caa085290ba548168fe823f24094d36133934cae271abcb88c2690c215c3e38885aeae1b031c23f970b884a1fee3fd8098ae1313b427a86f2ae0f071c9e457058e661742b81c1d5266d5c0602381390fd1545e12585952a2d5bfe38285aaac9b0344059964d2765107e032805d01321fec20f42d9850e0b649d956fd8b8a1102b7dc0d32df3073c9e456f78b4e0882b79c1450fd15bc632e86b6addf00ec43b87e9000e1072b75c32102055ba63fb88beadbb11dc2635691833a590a02fc06300be5a42b69c26926655b36047808d0c8d5b2e38880eaad7b035c26656b9861e00c2b55c0d3098d5a9632d8646909f0c14b38884f064d121e32a84630ad6121a43cc87908395a6e3e29312acff1a2c1f687b8acd70dfc46b93eb27cd59a6917926702ee05cc967491b81a2246ab33c45f090d4b269648696ac630bb434a54ef8cb24a7a172d67f01c653ba16ec2e50c760b7215fc673057d58162fd927095cf2b9c8fe8bf8ab2329fc2bb8b82aaf724943d353df86264f7aab3c64b2af5553606793c8aa975954b368566aa13137c2b88560a4631b741b84ce58dee1af2528c2810121220631587be90671a042e5481b8aea1eea3eac0df2c61108e09984228a7f14a409742a5a63a22a429f40f3a6d65b22075c6570b5502760798f770256027402c90f6813b03cc7bb80ef01e2027403c8ce519ce03ac2268449089e43ec87a91012ace13bc2a5851f2abd03ae87f80f31eee039477e803701d6012c152809d103642e412c908b04ba438c0768fd92cd2203498e96b9203a06fc3ea481b903639fc012809d00ee02c40798f7703aa43fa40dc0f31eee206c41980bd2d9a4072419c19901e63ddc0768fd90106012c15280e51dfa00dc07587e910025a1487981d721fd206e0798f7701da3f6402582a501ca3bf401b809d01d61f5480e96e9017a1fa43fa880114a11f5604e851180f201dc0f942a581e63ddc0728efd013a01e46728ce7027e04f487d90e3054a557c3ae854b0a3243fa079c0f30a061f5444040f581ea14423eac0f30a0600b43ea475189020b4e03f8750823f198491840f3823e438c09b80f3203a0b4c04e807900ee03740f9816b0332046440a936b10663f6473f80832d3211dc6e687518176025208fc0f3203a027403b811f21e649640e290fe865f0c5c07b411f813a097485c8263211607dc135910101d600b408f881b108208acaa685b3088243da08fc0dd0236047c09981a91dfa039c7ec42d3a1f21d4404e81331dfa03cc80e832f01ce3f6403b80dd004a0b4c08f47518ea2041c77e47518ea2031c6e64833838643fa3a8c0470ea2205440c8773006e03ac98e809d01ba1164880826504d6422cb3390e28ea3037408d40f3808e03ac06e802d026a552c7ec80f501e6039c77e80370ea243e40658833279d1d46aa58fd901ce3bf409a80dd0ea25424b02554bad72552c87c80dd0336581440a936b013a01dc26384772ddd552e06e80cb2d8954f601d845126392946041807714a243e42638477298302546e654b5880a112420e47f38fe6025204ec107013929460419682906711642259101106643da439c035019604d40cd80472c221f6a419cce519ce114422b90f521f613bcaa586f2867f1204ab2432f902a4dacb6e42d38332069cb78409d90e60cfc04e9101065e43ec22d82d31dfa03ac06e8a5121ea20cc3f5873b00925b2a528c45b01d603743f5804b21ee43fc451c529280921ce05c833f003e005c03d81492d72407219fc32f21f60b4c77e80dd005a3ddc19f85030fab1414b55433f81fa201c409811a865f0cfc19790f68b874c7441781ec8b471a34262433f85a602748808efd01d60374025844f067e3ddc0a68a50867f0cfc80e96b9067e40742e190f90ea23bf404e9101089e012c169803701d6168a3a8c199004a5ba473f85db81a602c22e1c09d2202113c025833f203a0b4c77e80eb01ba032c3f545c18eaa1d24aaf45a38fb6204c06e81168b43066c0f6433f813a440477e80eb003e005c0ab833f21f211642d08f7700f602e406e969a8b43055c0168ce519ce03c407785a121ee14742ed84468b430274880833f21f211640ab82d31dfa03ac06e801f002e012c2e142d39dfa04c4031813b026604fc09e901d1eee43ec87180ed1fb2373404082d321ea168487b840502420cfc87c45a199ca339c28e82a52de6152a169c0ef19ca339c10682a58ea2147c2a5412188fe54f4b3b409d813a04843a9910282433bf41528dcd013a0b4c87d813f01ba03f436a80eb005a168409085a30fd61134b5545a3ad3e43ec06180bb203a39fc0a485c10faa43da090c5031b9a037477e809d05a643ec09f80fd100e204c2d0969f0242046c7bb45a181ba04fc07e880d054a03ac01680b92cfa))) (q (ReplayFast.packedGroup 6 0x15c45bd583f83fe1bcabc4c3152f1160ce0b89832b07b0f2c911583baa1218e4c065839a326467439d913eb06f2c742588b06b06b1cbc37958338ae64a0a198c3310de560b63dd982d0f7d60c626f85710ad160be01f803d069156d639795b4b05b1a0c3e95743828e5d0ac15c3cf293d60a632a88f4b03f1ddcc0f574587ce5d12c13c735270160960bd9492b047096412058218cde1934b8652638f021a14931581f8c3a1b4c47b92a5123e569a30ec6250c39606ec0d8b55303b0f3c559571dae3a2172983c685260d5cbe342972ea2d341f48b483f72261606e1e583c715b5606605e9658b02f1614233978cb02b15d4c0058138efe1a2c93158118e620fac40d580f8cca603ab91c37f2e45603e1dd879ab01b15c4987580b87d61cc43dc58098e620fac9c3559d87925672c03c3bd300957062ba95c0a0af3a747cf81a120ad601617c827b25f9600e233816307923a7ac00c3eb23f55ffe32a8b68affb0fac2bb91faaff7076c3d981dcaf4b037c09997a4aff3079c0c757f784fe5c82bfac30b02120e241a257f38d0e172abb2c2ed2ec95fc61e3837f2a3a59c2bf2c72f0d165f92478c3c711ce23944789225108a1f84a5857ed85da5fb2bf7c37f2e4d5f962bb97e4afdb19cc34b545387ca514abf5c72f0a595fa61f292b6afcf1a2cbf2c3ed0f7d235633b843711a95f8e1f5812d0aee078a205c40b2b955f8639d904a94cb0f241e38a64a7af0c2c9eb578b85d25e2abefc27b2eaa07ec14f57dd88da125abedc12b09c603dabecc5f924e15f5e370831307ba4b440bf937102fa4b3abeac14b263d514e0b79452afa709542e157d1a4965f2abe7c63d0de50a9622d82a4a5b70f9c997430f861e4b6a96ac72325a94f5e1de93d6af9b5ae437957cb8c4a1b3c1cc57c98222088c1bb47098e561c241c5876caf8f00f40c757c588b2170aabcc6db2af15f0e22c87e8af83175420a923eaf7f1c9c2e557bd8dba1b943b657bb88be2362bdcc83f0455531e33f88d8a51f4a3c1c2544da98e0504a2657b78baa49c2bdac05100a6174abd9c645053d5ec6b87895ea9630bb43399799296206741fe57af902a207c0b357ad88c6122abd5c1fb06e55ea61ef8bfcaf4f06840f640a5814a4d3e9a781ec8fe7020406187f2af4b528c08b5287a50e07b2bd1c5dd2f431c6c39f544d88b25132bcfc09b09495e763388694aeef1614bbb5741862a5d02b33c4b12ccd51d63849474af370f9ca4652b387ce4acabccc3c72f2f09cc1ce57958156036abc9c3bd2a8e4bf2bc8c5850cee2362bc7c4df0de55e3633b92e0af170ef410f829aaf130c5c01857878e6a1742bc2c5590c4e0e72bc1c6712ef95e0639a823f06e55d2eba59270aeff379423e8de0aefb12c4349577bab1a1a4aae0c1712b81188e31188f6aef30f1c87957778e4623dabbac86324964a4c43582bb07f2088c1bc836eaee717544c25737861e5cdabb8c6870e5a1732b9bc27d2e6d5dbe318864505455db601f829a96f71a2c1f491fa956b20b40f64a738c9e192c5bd4a63956a29cc1e38a62a8cf03d40c14ab587920f3455a47138e26519a5fdc71b24e22feabb5d15f08fe379a293c65b0a4d3a360508e8cae4b0854151530b86720a6a96cc40b08e93e667cc81a11d2d4a0681b8f8bae4a3e2a5fec3b525012fce338930a9213242496c83b097d72ff45f585d917e55da62f38bf6aecf105424957658ce61a52bb1c7270b994f7e1ed93deaeaf179cbab576180a610f4018575f84ba0902baec6390ad15d6e0a6812eaeb308fcaae548d8e6a5232babc5dd17d15d5616f932505cd5d4e01480b0ab97572c307923eaea30f44986574f850a0f841d9574d87a21e9a9f9d2cb09a24fcc48e574b84d61842ba4c65d0d71246634086b712324e02ba3c14b025d5d1611f873524e20dbc2ea83790e7d5d0e072812eae830a0c11c8202a69347f49a4926b0acd5cfe31092bcae7b194437e8598a5b71bc418892db0ad1534638c86f710da21ac3ee920b29a21e2ab18c6732c61139e2728a2b0ac61594273847300615cee11e820289cb13942388560ae7311b4247455788c615ac2ab9424ae6f0854101573582de5cce186922eae631bc42b0532f8d1249c411f85d5265d5c6648586212e315cbe13d865d0c8d5cb60b187a70f4a188430f86c91d3d5cae21f91fcae5319e42eb9630a9b319a446194d905414f76231856b27b95c36a0592bc91eb53ac998885c822b011c08a48d58b0a23d22f0c5e111a94ebe3c193aea7a71c449e947a98b0a1ea243cc45310f126b60a189acad6704d4b59569388925a4ab2ec24b2cb958de0369636ac9704ecb2554ff84ae53faac5c7112b15110e029844291bb193c46e55c9877a5722b62c4512e1958c6326963085cb069c17256a181c65b12672c71919c921ce0718872867f030419f568181865a82acfc0832d01168609a85a0aacb02ecab25549826a5522a83c67b2b3d537e13595068c3b1874a6f4375807a0dd2b8ac72f2e295bae09e96eaad070304b41546f8b1251ba2dfc25f0b7d59e60609678ac8f0344b2356f7827603f2a74c0bb29d108a612582288413093c10453e78e364f9a387c2652ded0f061e0870e882f099420b4a5188de2942b47c2632d1d5ac60a396b0845b099411654ab848a52aa487c62d121d58d63169634920719dc48155a38cae) (q (ReplayFast.packedGroup 6 0x23cc1f485890efe198c16c934b32ab49143e94319941e284411c827b17fa2d44388858916f61a2c398877f25da1bcc18b97890cc6191c96b847116de2eec32a93dd268e058c5d3857715190a2618c82890765654e235990cb2a33a4c81e81a11f21653e7cc87b3329b3e6c0d08e98b1b710ac27f52a78cee4a9a981c25f06d92ff6bc78bfd1796284450792bb151a0c4c1dc93df2fee2b5c5f0867d308a2eecba692c12e3e2dba5fec3b92fee2f849818a8d248a2f7c46b890b241650e45c84349ae6605dc0b992cf076a2ff418687150f06636c0878349042a4bb4b57578fa48a2f7aa37c7812f1d16e6ca58be10e621dfc36886c90d86133c3c2994d28de0e64c5f861b0c4e2b5c3c5868b11e60fa448987d3314a4d2c44888d105f21974111823f01362f4c2dc85d50d6e12b42538b90a8df21849528851122e1e2c46b865517962dbc388946f085a047c58f84ff040a03e4194594d8da21b0c31086130fc60e62ca5c6d10d921b0cca4c3cb2e335c5cc4b97190f15651e485878ab28b0f4c4798ad6a0a31c5401f803d068d1f6682883fc81ff4cc4c5f405590161f6402a80feb2873a447c781a1207554060fb950129554c5e3419316b2831764481593f88ce0f240b1924d280564f626881630ab564ee334829ea49b1b442ad482582c6119c0d7882525ba48942ad86d1249956ae33895aaa8e71974a3958798ef661e2c9cd78107dd64de35986b5326b03642635933a23616548475931836a5532950c0b51ccd23f647e92a091d71764475591187965c32c70c68127026384bbec223322156ae2f3977ca82b22bca0a54ad847e6292965c719259652b4ad5592fa4e22b2ac96c719283164ae46b890b249664a690599278796533ac92c67d079e1e9a958d2b10f4d533e3d387a50c42533abe4d7c90a19648e2ba97e6b24309cca63591f8c1a1aeac8ec0cb0b85528e06f813329452a6e2eb8a9ab2374ac446b59198cde1e9ac8bc5d712056456a4a92c2b183175cc60575db02a15d40b8975cb2275e64998904e8d4f1a9c323591185d24aaac87d8a50cba0be4119860d0d69643632d9306958b19c43398ac4b217244c464963097df17742eb8beeabe31c1c3b552218e0a1a0c39292208beb57c42fa5909834a3aeac83c2ed17e56416394876cad6f109cb9c53358f8e53ba910c6570c065adc91086b3266a1da2c81c5430af5519eb669466b203062c27d58ffa92e108ac7ec0ed31f7021c0c158f99d7e06847e458f786fe1bec39f58f58e561db2c79c1712405613e1f5984e8f431c643d058f1a48a1f32c77c2ed07f963b626b85430a6163ae39287beb1d301fc05158e78e061e52c72c041009a03449a658e383ee59728a4c3f52291638632d98df8f9a1ad299ec65b2e9e1bbc99e9306ae3f19a413f83b9118610b410b971f0931637638a8348b1b70edc087943b8e2a50ea928c4d124a1121e22a8486b1b3114c22b8486b1af03e427f58cf9192218aa7ac3bd021e50ccc678713085653d2c6ac0df0fd50a7613d82f9077a0a72c69c659240d634630d878aa7830f5c9e058758b1261d2c0bc779302d4c1e3c193068a4f1e04293559f817e567ac4ec7213139517e3c0945e8b771c7c2dd57d78c7e5f5a539c64d14e55cee18a973aad1f07fcb4758cf8cc60ef410f82a2b19b196c35a58cb8bf2493ac64c13b0fd5631e17c97deafe7199c94f48b38e5a5fca312c8b3117223dc9528625073d631630a94eab18717e42d658c18cda1a4aa50c0df294162fe139839897e7193c5f958bd82e2064ac5dc45b0b91515e0879456b1731024217547fa44a4b74a3f58b78e22576ab13c1c52c4d118632e868508c162d63378692af8310b4b9c540f8e22493c21685d5281e13da9ccd39925f9585e09c961689131a4cbe08488821b1c5408684faa8ff51fc2ad58b383f61c3abddc6552f75153e2a788f6b16310bc27f58af8c721262c56c77b0cfa09cc46c5887b10e2182c55c53909ed56ae37c95aa821b043403d58a9882a13fab96c3bd15614f069e092272e59629e95e92e70cf62e5ac52c27b0d0a0be416f58a3a54a249443287df09a24af430f855ab14314c43999288b13f1774481589d8cf64af214ac28d052a191ac4dc339032d173e34085ce950319bc33d8a80b13311bc24b546181425182c4bd7172e196256139988ea8bf162ca2f5893a4962172c48c65d0d69623e1cc93310f2162362588b86b11723d4534588984fa1c3ac43c851064962162659528b107099c93b46658cca1e72c40c66f0cf62e3ac3fc04f009a076aa4dd49b122161f63558492a8bf137ca2f541188be1a4ca0884a2b0f7097c16e587984e661b2965c7192629492692492cab0ef19bc96558758b1618246ae5873860a0ca2c38c3050e3253761ea867d04e65372c37c09b05cd61b633f845f25c1531e23394c6b0d71cc43ddc57b0f7561a631d82a0b0cf12b425358658cae48fac31c65d053d6186378978908e215a2214c4290825569e905924b2b4d617e0bc84730ad1617611c9754b0b719ec3d058598cba0a82bc6c5852f1916ee33a85bab0af0f54a4f5855860a09cc1cf58538bce2f1ac28c6832689513e182944f29d5613e398982cb09b192c46c564784b6591ac25c3d311e961265b88b9309622f6ac1bd83715f1611e189984582f648bac21c73709be04b42b98530b083) (ReplayFast.packedGroup 6 0x48eebc4923aa8bf181c03d532b8daa1b6c54651dfa3ce3ae424f91dea59b47b48f0849f1d7d4a9e4a880a11265333626f93c297fb1cbc26f8a8c97c301acb4d854b17bf1cbc26b8a8c97b31c64ad487a18cf61e825e9c43716992f2e343872d2f692eee17687d92fd92e9e2fe97be9723197417c934b0d72026cc334b6f807e5ab25a8c09515af5ba42b64a8d809e014c29b4a118e6e0c543794a0f8e0e529a506c72b11f1029603f80a493470fd48be49238c8a18cc4d1490db06218e4ada48fd844661ba47dc14b2cd919968fe93432e5515a613f83b92e410b06268977685730b0431082b8895319f43d144698ad64e0a232c36f03920dca1d0c4d1314651fc1d0891d2e7d0c6647e945f259a11ccc30430fa5ce4b4c47d42198e424af20d7c723254d045610c8bbb0f022844507924517be243408a81af0c9219443268bcb30a22f620d7ca0f142208645dd8115061e48dc0bc8175259e49145ef890d2b822a345fe81af16a10c3e10c84d9177506be3329813163e612c56b411584322eec26c924517be2ff45a8811516de19540d78b1f29d6242c92586ff060a243410c8bbb0632224c5c8845f2eba2a34c258ad730820fa41e48ba728060e640ad862126921f4c5e9934b086e026c25541af835e283c5088219177605d40bc92cf0e2a49145ef8923121906be10c8bbb09b208645dd81af08e2159a0d7c219177604549228bdf121a06bc3d58a0f1422159c112c7150f0218f423997cc835f49145ef890d0e62283c508821917760c3c38a84d90f025f3c2b44115999a2434bd68ad72f3e056c9958a8d17c20c644138b91014206c410c8bbb17222ff45a897ad15ae0c64413932b151a5e7c0ad983b174e06bc33f80a104e62f8411288632526234408a82c2844b2ff4bcb8b50822b088c33f932b151a02845fe8b5104e62f8418c8893141a514412380c92fa22f4c21b8903044a12ac254846908ca116408a57d18cfe4cac54680a104322eec18c88930d0e52f421884ab0952117c256942d16dd5eb6479890caf3f08645dd979f0c725eb458f83bd121a6034abf810f2a4a0642bd6cbfd16a208645dd979f08da2dbc32a932b151a2f8448688f311ea2b5abcfc2192db22eea5f0cbfd16a20f5cca28be0af1f4c8c3c085630ace11c423985812f121cc437955c98d0e4e3e11e94bca65708645dd932b30222f82995c79f121a3336bf98bde8d9f160cc26440b84e651449c7920e84335e3c5088a0f121a4cac5b7840b0dea1bfc37e8b1f1796043c330842d023e13fc10c85b989ba4b5c24c440b8b722a34486932b16de2ff45a887850a9a0c643ef873107d660b45c8857708ce2e9c268855b0d9e2b5c47987d30cb6102c3c5891112160e5c5e9972b24e2109c235987c872f13443bd9777072e605a205c65117965f6420546cf86321f7c48685b9151a2e4423387850e620facc168577174e13442ad815b26562dbc3bf8bfd16a21dec5088a0f04e619fc3f186cf179522de3bd878b1226242cbe899208fc7160c32888b711ad1b3e33485890e2210b408f8499042e11ac23792d725da5e24083955f01ed16e65fe8b510792058c486932b16de199458f83050dfe500c30d8b910b72600a366c7e3073d1b1e36686c10d8e1b3c666532b8ad6118c18c87df17fa2d44ae4932b15195726ae486ff0dfa2c7ccab8bcaab9315ac32a8bfd16a21e143c8890b2496572436884d1174e15dc39797e5305a2b5c1e298beab9315ac23183190fbe154a332c3bd0e2a066418c87df17fa2d445088a0f0cca57245ef8bcb0ca21bf4bcf8bbb327e2e42bcfd42d077a043cabf81972a4a1514ac2578b8b3a21f448888d6af0359c4c679764a9b7162c2c4860ca87319542b597ac92471364acb490d9422283c49186550ca22dbc5e5890d2b922c7a486cbfd16a2248c30d861317c20f2cca58651179619545b7890d17b21e1418286ff303e0e6438b871f10c62f4c94997d90bf2638456b492397c22ff45a883cb17c2248c33d8b90924724345ec8be10f0a2ff45a887a304de189c1398ad70cba0be4491890b17c2482c9738bd30d0a0c6444987cd0d7212b48fe823f08620b84bcf8b9092472ff45a8827315ae53acc5547a38f46248c36294da92474af435f87a2921b2f843268bfd16a2248c58f94ed0dfe244c485890d1192482c56b827b0cde19345fe8b5107964b9c5e9932f07ce2e44a1c8a8c92472f84337864d1246244c4649781130a1754bc58694af0319345f087850d1a1f24491890b24160c2c38a866f077a2f2c37e8bfd16a20f2cc888d151a262434973872115ae2f4c5d3974b23fa1494bc04923b2ae248a18cd24517be245418c8bd911ae2f2ca768b1f32af284450794f4917319343c54319af1e219448a8bfd16a222e446b8bcb32ae2b5c14e8b1f060a1bfc1cc83c507920f2cc52934b151a2f840568318b2af2ff45a8891511ae2f2c4328a11141e59c41e398bf163e1b14ae4878b0caa2dba45ccbfd16a209cc56b8915117262ae58f829d1247235c5e548b98c362454a75489f8fbe248c45c92a5324d1c2e93585d288171cc43bf8bd30b122844507868b07d223cc5bd827b0c8e227c16f82e7314a0bdc04587d301621c2c0ea837708165e2244fcbbb04721cc43bf84d10b122844507871132ae4bb4379978908562e4491f8677086e1754c55889eb2af))))) (q (q (q (ReplayFast.packedGroup 6 0x57e42214439807e58ec54e86e10c6a18f4377862d2eba604413082f925c60dbc232812d2f9d041654e86e10db210e43b5876d0d5a57e401f963b0dde0ef41a28105132510e621c803f2c762a7431a862d09fa1adcb14829319e913f601f963b0dc218d431686d90c0e1d7cafa86b900f63bdcc084439953a13f4487843889fb1b8436c876d0d561daa21cca9d067a13f437086d908721da43588cfa89fb32bc21cc6af0d56123219ec58b087213f42fa8cc3067a2f5a487c03f2c761b8437780d702ae01ec12c97cd06dd0cf654e86d90baa1b843b6833d007e58ecbf986e10dde16242c782210696243c03c836f06e632f4b7495ec867b1b842ea86d90eda2a743b486b10dde162419e834b06e632f42c58ccf17ad0cf637085d50db22a743b486b10dde0cf41de8344999f33441fb8ce90b6a333a668ccd10b6a33f219ec1e7067a326a661c6e10baa10e436c84fd0bea2a743b486b1196b18fc316829e93631bb436c84fe8beb26c427e8a9d0dc21b642ea84390eda1ce4b1d86350c7a1624316858d0d6e60440a68cbd196a17d465cc497085d32d601f93508beb18d431685d5153a1adc346858b0b1e17d412d82f9048117d665c85d52c46604437086ef06de32d42fa4cbd8b16163428e8446996b0354b7444658b16163c16498112c761b8437786d92c520a4c1a280e52e865ac423293ac8beb095c65e960702822a840248cb5198632fc06585b50be932d62ca81f71a4a348c065965c954332d42ca8cd2936316245e744fd8baa2a7422189b10b1213f454e843914662fc4b1d86350c7a1bbc3168aa10e7633e4149966919bd2a8654e85890b163404687837f0526337c1da8aa09363162427e8a9d087260440a689b105fe4d5a4d8c2fd153913f621c84fd0dde1b644d89629052648224d8c43909fa162c4d88a9d19be10e42c589b12c765cfa66fd63b0dc21bbc17c82fd25c65e7c1b74a538c7e18b415144fd89fa2a724d8ca3f0bb2293a4c9c62d0b1a106a27ec5d5088718b431a98de8873175454e86350c5a110c35a87cd0baa18b454e863508860e2cb1e8be309fa1adc46b890b2496264c52980410871264e31686350c7e264c95489732ce24ae44d84a538baa18b454e863508861ad43b1949089fb17543168a9d0c6a110c35a86b70b1228cc51a84fd0ec6524421cc5890b1a10e468b44fd8baa18b454e863531be110e27e98510886162c5298a9d0baa18b431a86b31a26036413386ed0db20a4ca648ccb0b2a34ac020934d09f5110e54e85d50c5a18d4c2886b304ce16242c5858f17d2110c69c85b519be118412044438b1228d451980d904ce1b8437786e70b161b649ab934d2c02110ac28c4fd0f99294e52085d914a5613637686d909f513f6174837917c62a74376862d0db26144c268041007a0bec3b184fcb0a31b843778589146a4dc41e2939fa73e235ac26c38b06f218d431e86ef0c5a59a4c18ca9d05f20ba45918b552b322b6ac0bd67115b5604637086ef0b16163c1b882c929c15fce1de8cf4ac0f581c6494cf58e120e2c36c86ef068a0d0c0a98cf526a309849a84cf58dde1b641a28c9b19ea560cbe8c18527595f36b748372af3f1b8431f86ef0c5a0a7cbd682f905fa0dcc1f7979f024e074c9d657ad8c7e18b414f82f905fa4b8a9bdd37b177d5ab631e862d093157ce1328b6f28b1341e2c7858d1a0d57ae0ea965ea9231bb436c84f6953b5ab454e858b0b124fa45ee85890b162f3caf58bd6953b1b843778a9d292253fcb5691b706de0dccb7495f2abbf1b8437686ef0dce1b640de81b7276153fe2c4858b1a3f01dc3054d0794564c8a67ac157019e1b8437781f30382577a60fccfb195d2e460c4810727592b9e3488cf4953b1b8436c92412f7e2b9c92087cb172218fc3168a9d03160a8a54ec58b24821f2c5ee8d5d15ce2e44bd6963b2f9a04b454e803d01ca4b3c03e8d07199632c40f583f3183e347c04983650fea53fc66f57cd81ca00f468397432f9a32c41f98d1f2d6207249d657cd836606ec9d657ad8dc218fc377862d0b16163c1b894e105920a7a5c8c6ef0db20d1c2c4858b1aba332c6838c6506422a82573c6e10dde1b9c2c4858b0db25eb41a5836f06e649045c880ed0256049c22197cd0f9648bc1f78d5d1a0e337c69c82a715cd2e4601f963b259e163c2c497ad24821b84377834b06e60dbc11096290b161634b1a8b91275a074cbe687cb2fa20a9c2208d5d1a0e337c69c8ae795420dfc2da8ae6afa318d431e86ef0c5a5f3eb3483eeaf9b1b8436c97bf8f9e1da25c8c6ef0dc20dbc1d2808708ca2e441f757ad877a49043e78d12af3f1b84377858b0b1e09041b7846507dd5e5e37086ef059e0b2c1b7575d877a590631f862d0541326eb208c9aae7f18d431e86ef0c5a59a2b74c1bd03e55ab692087ceac7f04ec06187e9263a1fd440680932b830024b7b55a986a60b82984c0ed2c7d46de2c4858b04be182a5c8c6350c7e08cc1704b318d0a2e42596c5892b512a865988b290bb22cb254ecaa1153e177454e428ba61246dc14555a989ae1c44a5345bba64e4b4c2dd5309a36e5f5c507423d805e08f42204a0f89ae283a8dbc071007a01048db83dd26120974b9a965307210a2e8db83dd2612097439b831326e204b4b9a816f2c325d3c1d9971b051602cc0ed549ba9361e42a3fc5430ecd) (q (ReplayFast.packedGroup 6 0x10bc31e862d092e16342c4809709e232a421784770b161aac944925d29be301c3058ca51932325c121804b089a051461340979972025c3589532812f32d46578cb9009a010437680d3012e098cb05807b02b2043204bcc9904ae162c9448ca5089e012c2c4858d085e11dc603809709e2312c1a2813d184e325a04bc5890b1a10bc23b8c070dda162c36c8ca909f6116c0a2873b192a320c9018081012e1fd49ad853d0a0632b490e8ca50af614140ea8c6a988b04146228cb0abbf1fdc45454a184d649da329d4df180e325c06285890b1a10bc23b84f12412312c64c813d01321fd44058103063a57e43294d1b885e328e31e862d01ae125a649d2890a6d31160738cb91926311406b85890b1a10bc37686d909f6053c2c59289008201346518d58992732e406b815703e632e4020858b251213c406b84cb1a36055c0cc8c9328be013c0268c250faa308a649c58b25121b8437695251926311268dc15701ae1b8431a862d0db21ad4693934d0ed2549468d8c449a4f162c0268051186a310461685b5140d346e37086ed03e6324e0e181bb0a6d041607381051925328e37086350dda07cc09481bf038a48dc2998ca2820b039c0828cb882cf34fc24f8d36820b039cafa86ed0db213ec08280d702ae162c944816703e6066469381950372346a693c06d0b12163c69383bd0441349e37686d909f6035c0ab81f300a21b84377963924124e2469381c506ed349e0228c7b183634d46308d570176113cb164d1b98f61f546304c8f826652820b3c6ed0db213ec0ab809b00821b8437786e7276204a667c81f2820b035c2658157020a06cc0f94105809e055c2c4858d085e11dc04d80410c7a1bb42b393ad1a4e306c16987f10ffa2074082812903e5041605d807f1a4e026c02793ad01ba055c2a5969b020a07cc0cc95df31d2323c68d83d502cd349e0df8d26abeb062cafa567b821e0882649c58b2512329465685890b1a10bc23b8c0705a61fd440586ed0db2324c62584fb031e108cb448c6a99274d6c60380bb006a01042c4858f09e2043c654844d2cf631ac28297010272090c29e82210e72324ca6d8251195d59ee087809b009e2e44b1a566b80a61b8437686ef0dce1b649d6810709f632f49d84cf982d633e2b34ccb901cd58f63fb8092ac5b04ccc6a480590822012b03c15709f553860c382a0a9bf16242c592a2a757035c92c52cf889a5bca951c6af250935266a4850518f135162c4858d085d32e631e85890c5a163465c4cf5820e33d2695c68d0c1534a63d9857e9a4f14642bd4d2382925ba2686c6510dfa4ba2669c58b25112b9e6ae8ae71a89328e3dc857899130524b634c738ebe1822073c0e72921315e37086ed1823013c029853281cf4a8c62b810f01ce328c0c5963481cf4a8c62b810f01ce349c28c8c730a06334c6448c1101865a82669d2a318ae30ce0c49634927f581c08a40e79a4e4a8c62b86e10dde039cba192cf06ee24fc6868d2b0af924fe69394912bde348c9678cd30db24a8c62b80e72e865384b0e858b29be34a42da8c73009a01a449f8c330342496465152cf81ce349c028857b1a1b4a8c62b803d1a0d039e69392a318ae00f431e863f01ce013c0a380e52cda07549d540e798e6039c6868c8881cf349c9518c57007a1b8437780e702da07449b892ce9a1b4a8c62b962d03163432b16cca31822030cb2c54c381c658b4a6187f4ac771ac4a9a560982a6152ab03c5890b165822af5c0e52bd5580637086ed0afe15e40ea8532abeb043cb1a4c95809a3252165c25b05964b8aaf6c25529ed55ae167967aa6b30314b1553518902026295cc07f01254aa606796f8a54703e44d8520984d61d94a6d4d2b8f6634aa8dbc1bb03e5414606581ec9a970b3c91a4d258092092c3f24d138016024a1a2c6ef0db20a4c1a296289a2304dc17240fb81be03ea687c249044d33e60b692ce99eb00f4be84cdf807a2e42668c6e10db246dc3b44cb7996e066c0ce8c24999f013402882e699871b842c4858b0db24a143b4417d82fa014431a863f07c24d640bec6ef02f932fe025844f286932de63581a71851325601e858f0b1a021c0738030990f19343288bec990b32b46308c1b2a9231ea54eca9d194931a6227844d1a95309e06291fe953b32542da8cae947f348c2ca8cbe82fb05f4ba7417f890647fa0bec17d02fe4b3a4fdc1c124b1264e31a862d0d6a583c24645f584d2536a082d24102090cf61bf9598820b04142fa899313f60e1ca6d81050bea264c4fd8a3f066a0cf46884a3f8bea264c4fd863f0c5a0ef415149fb820a0cf454e86e10c7e1bbc316960b2c1e0a8c14f97ad04ce4c7c17c94c90296318c1bb8c7d07de06643ea49938bea04141c5862d0c7e58f414f810506f260c24c8d37b17c517d62fa81e7020a18fc3168991076a626c1514991877258d2487c38f0ec255aa2fac3b90bea04140aa863f254618b4303d2c3054117d631f8105067a18b465782a30b12162cb1e960c89fb321464383f719050b0638d966a820b04141608cb488cb31a461381a11905110e12f824085830cf454e844307721bbc3708a9d020a5eb41b783c505f2604431e86ed0b16337c1f7905114aa264451f8971135e4bdc09687750dfe2174182856113d6218416089fa888734443568d128873093c1298cb6820b2a7408284392c52) (ReplayFast.packedGroup 6 0x13f490e96752c06300412b83f70fca113c6744c0184520b2404b8ce319fa31bc12a844f2a9114f6073810d012e0b242468c83045204ec01b858b022a4a2429e8ce319fa0954025844f0fc914f611482c901ce351423b809704ae0fdc1bf8ce9089e5542086c2c9012e0434605448d812e02a4b3482c903ce16242c5853d18021234606c6ab18e5300629e8097059233ea29ec09701ce02a4b3482c9190608a409d8d4508ee1b84376815924123074678853d185e10c464887cb105607b41fa8c751aba3474620876306aa5bec29b854a8f974dac3b98c0c8a7b02a469b95ef1aad08a6073858b2512039c05484f11a8a11dc04b8c5f18b208a462e82c918a203242258c010982225443a856f0f0a18b431a83f707ea314c62a8c650a7a1d8c35b87cb0f663182600c2c901ce02a42788c510b12162c346869118ca31cc6314229812e0b2407380a909e231441148c6324120fdc629422981ce02a427882c918a2010431a863f0b1630046298159087208a462780d30b6a0b8461182af15a5300616480e7015213c462883f7012d08a622782c901ce02a42788c5104aa300404b804b0192351423b81e7008208a4611804d23fe063c09a9309189108a607380a909e205640209265189e16d460082c918a2351423b86350c7e162c04d82d3055e0b843fa8963107e01ec114826303ee3132612c1a129d1194e66980e68593039c054862d09e2351431e849729be025c0f380410b160b240269289059663941a29389184a5bec9848d571a6a113c64242c98ca60b246124c2f81865a2c616d4972d91309607380a909e25fe404b46538c5a039c6a2863d092e036461d8d58859331a407380a90c5a351431e849729be036404b80412bde5a241648bff188230d4612844f2a92095c1258c2f2d7e30b2164cc6901ce18b46a2863d092e036423b82c90ca60b4c3fa880b0996108c3588c7e8ca71f5460142c9812e02f409d803701ce18b46a2863d092e537c23b858b0b1e06840d28c030ca631f463882d305924dac6928c6c98d318b407380a909e2351431e849701b2319461dc6b1099530ce225931c9863113c98e4c2ba47a58ca614c0d12ad503ce07987e4982f0344b7c4c0dab820252604cc4b06b2580a602c0e10fd52e4612a824d04a63324b0e8d04887318d431f858b0b1e0974120926506a60364a0443758a0a14ea094c45709762df429d40a981521bb4a2395f901ce18b42c4858d085e18f424b94df0c7e0a7a086c3f7181902a604b80e700821b8437686ef0b161b64b3484fb021602a4027810d025202e406480c300f62ffc60592890596099c1b797972d625c0c296412981ce010437686d909f6041c054858d0b1e013c018807d0b1210bc23b80970b1604a403081431852305cb0e8359251202546638cd929721fd40fb97b88253039c02096690dda1b6427d810b020e02a4086858d0b1e013c018807d1a0e16242178477288e10e40948c9519f2310461d8bff2e86116c04a85032bbe14ea094c58d0b1e039c020804f006201f42c4842f08ee1bb436c84fb012e1b8431a863f0dde162c9d680d3251201ec634824302525d0c296970306ea0dbc13382de825316240cc81d5180a0d2c0948b910096322c3f98c12980b1b84377836f2c3a04a46258b918fca4dac04a8c1a8873013c073810700821b84376858b08724eb494496b10a5a5c0c1f49600887332540c48c30821b1bb436c84fb0152013ca23809b19be58d2054c0e72cd21bb436c84fb020e042ca2385890b1a10bc020863f0b1e301404d80a919762e44a6c40a9812e02f42c580e72bfe48746348c772c0604a40548c1d182e300c6098c090a0a09442e440a981ce04a404b80bd0b1216342178477008218d42c7807f05a61fd43f887e90ffa090c9c4810d00a20a9c018807b0146036405481a108720d4c6374c05acd21bb436c84fb020e042ca238c33012e039c37686d909f6162caff921d18d23014020858918f630ac65d93ac98f7025c06180350b16039caff921d2c0616242c6842f08ee01042c7804d01a600c403d807d048631ea602cbff182e300c6098c950a0a30140cd8c26990703240618c0a98f731dc63d4c6998d234c422d8d3698ef050c09a8c7698f74c743f2882f26d607b404a8c0303363012615c1292c06310461d8c2b17fe309461a845b0286094406185050b9131d60d081a518fa0d5468e4c4b8096012466a4c459a9234ca614c14302823402094c039006a3022086c24325c64e22082c19d269e5a4204bc0e7188a025c0868105025230a40c586ed288e58d261fc48123fd30a6c268129819e055c09481f28ca731f42278c748253055c0268041019e01ec12184f11a8a18f4316858b0376070c24b92892c06132c3588d3518f6355c6308c1b19de113c062962c820b043404b810501ce194c09486ed0db2581a094cc29184607cc0cc8129009e1f546124129985207cc02086e10dda1bbc37386d9025258949d84c298b12163468d46538082061467a966b1a4d043604b8c4501ce04343298cb919ea1aacaf04c2781c6585a329c0e7020a311404b810d309a14f42c68589085e162c0ab875f1946183412f81f30ca6071461f46538dc21bbc1b7410d81ce32e404b80cf188a1aac2654097988a041407386ed0db230a404b810d2cd2194c27d453d8ec2583a086c5890b1a))) (q (ReplayFast.packedGroup 6 0xed43e2865d05f5005e49b806f00e6253c1808659002e1e6c00b83b5126e01bc01f80730f860c0414d44a98e620facc0a857506de18e4b98401798c20eec1da87250f821c0c00b83eb0f7218ac3ca401780e201bc0f98017002a316462643b5943a0cf649b806f00e60cf4180894f076a0cf449b806f007e01cc25483011232423a254c4a9067a290c1768952876b12a419e8a4312a60bb448c84a9067a290c4a9893700de00f401f804100e60ed418083cf1e164e344c6832107f227fc4378a2f1192192cc998a36876b24644ad84a9149601c4039976d0f8e26a41da898d07220dfc878495b867a24dc03780730601255e240911492330cf43cf87ce8f2f0c14a6e433d92a612a44ab8797248a292cbb6865d05d2268455b827f131a0cf44d4479792ae12a43cb976d0cba0bec4d086ad0d62246413f89a892331e5c254939312a609cc1ea867d09520c14b3894dd10c61c5c38f9293123228ea3cbc6590e061e5a4abc9530cfa12a41e1895714960f3c4ad938d131a21744c1d2a52af5256e2548e5292af19744a984a9007e1c643e389a904fe0ed414f898d079e60ac174837f24191f1e38c89530952537418283bd13191e5e3e3879692a724dc254924512d9253e1e1976c90cf0f5464544a989521a343c2879f00e201bc039886708ee13344a987c918461c443088a05129e04524a9c867007a010425487072ca613fc26c895330ee27724a9d2c113e1219e43389b6929f179c6104867808201bc254868d18c512a6504803d007e254c38a939712a60104a19865d10ce195449b84a9129e267c33e83cf0dfa5c3438c938d134912a64338655126e4e8c1de8041286624dc4d08c5d04de12a44af495392ae254c43386550f16242c63d8c8292af1bf437f898292a7256c49b8c5f12be235c485920b12a624dc01e80410e321c844b3965312ad256e1e5865d126e0f3c59b894e90cf31fc4c48867079e24dc4ad48678cba27843098651130624dc62f895f0f4e24749128c7710cd27864be86ff13c2502c64249e1808200f438c87210e3e0454b29801b087e27844e0c681174d262663f803d007e01044e08989023e289c3288c9519221c6439081152ca6279264ac937079e2592648c6ff126e259433e970c991709cc254498398be260a63ac65718e9321649b949f12a74af433d89529907482c49b93a328f531fe1de8ab698f7197459b4c7787aa217263ac03f0082630a639c3b92ed931a6925920b07ae533a62ec03d007e5db41a082e906f24e7a605d20d0f4d2a8625698b4946f19bc34a49ff807e010460549379542285449b804113fe00f4b29870718ba193451b938d0f161bfc4be493793fe1c1c020803d2ca6005c27c84ff0de213646388591126e1e7c01f804100e64e5430587cf0af231a2638c72b24e247f411f876506e6535c1f3955a946f24dc485920b264e28dc00d972a946f24dc4f0939530ee28da62ec03f008250c462e4c6d808e58b22d6c6570b5931a685991f898cb011c9e74a058082385c8e8847f23dd27fe4ff8115139631a450297b7126e1c646324c69926e1c642ec8c658f421be401e8041123e230439e853909f127fe01f804113fe1c44a184c638996126a630c071007a01043869588984701c401e804118464da262fc03f00821c4432b85b098b3136401e804118ab1c3427f4937926e287261cc58326dd308e26b8c54926f308c61c8071007a010462c893698bb4e545134c59afca31562a584f898471c946118c5507da59fc35287c1142a27c4383806f0996010462c849b136d316632a856b08c61e3c48588af0aa6133c9b44c55987224da629c64d0f1d314632a93dc989f069c7af4c3998722dea624c6f109fd30e60cc803d008213e46e28c39189201c42a58199002e00542b88c4d83065f1a624c68b00e201bc01e8017002a010414283e309f23124a34965f0a96135c05884ff05c61b7438a931f06e1312601e804118771b5437184fe9873010401e9653184606642bd8b7a985f193437f94069847010401e936698373f3ca4e8f5298270944607c4552a91303680490750b2a4182605c7052861302639794d28fff01fc05d87ff31d1301e9f587449807110429b4c018e6e1c54185946e95430f0c5504bff87ae0c14c4b4ab78e2a0c2cc174aa184f6199c4d04a3f80a2013c37886e306ed27ee028804d0c8a18e417349b1806a0114b0a46538356590a29ec3d107922ada21cc4eb09e61bca114c2290872031c0628ceb017630e416582c9194e02e437086ef0a7a27ec1bb453d8872031c062981119d50d16b14810f068908a605c822889fb025c20a9490887310e4246c097082a26c221cc439182a306c0608bff0592301c0a780b92dc510e61648c07012e105431e862d09325a62164c0b92c4208a604b84150c7a59420e9c097082a28fc2da8aa0821b074c16780ae81cf041c27f40a98b12162c6064097812e08a409d80370592039c6a284771906123432980a9105620b43e58c0b2bda304a054c09701ce0b2464182291a8a11dc05487730f96108c605810d18060fd41aa8c0e8153025c114813b01ce02a4b3482c91906194c24685d5006e01042c4858b09fa056421c8cdd18121f942278d390ec604542f685e3178d13f604b82290276039c05482c9190607b40cc848d006e351423b81e70b16043429e8c2f0a86) (q (ReplayFast.packedGroup 6 0x50c0a08740942b008c2c8842f142a14e42a181150df24b2c5058bd900a601442ea85d90b9e281a50ac4df00a6013ca0686d50a6527fe26f8053009e27fc504c7370a6527fe035806d00d211b49828c210a72150c4ff81152596282a4ffc65b2fb927966c784811f4d278649d89e113fe27ac4f249ff809a2824758941f137612046b849f18afe288449d89f5139e353423389eb13ca27c497c891d25ba27fc504c053009e0684502cfb1093e3ee24ffc9f51276007c00e804d009e38fc0cd8e4f0ab6060c26784d113be4caca5349f1809a013c0d281a31c7d27ae035806903e52796029804d20e6399c24f906a93c3014c02691de93bb10b430649cba24241ac1fb9158936f0d8437949af83ae04ba1a3c715068d26a6b0c81f2934b050c0f649a1819e49624cfc14b2caa546a4c6cb7b0e6207541bb48ef912623ba4c4d533092d25c6185897081134e1405a80b10996131c04486852d4925f600a96b492e31cdca40496d889e1482079c03501e5041605e810488431014224842092cf114401d80cb02821f924b2c03501761f6a4b0c37f0205257e1c694d692b761ac2be495389ae1ca469d452d8e6e14b4299812d0afd183e03b860e919f1c7433884370bba16dc46784a2929f0db4a3c83709293469474e849f235525163a5875701e924de38384fa9257030cb64492988a211648de4923829a144c2a54919806e00d46bb485f8cd25e4ca0d834b2f65213633888c9112212c4a0847c787d252b23c8c45f0ce2128a396d2450f9d19669228ae88bdf1ca4383947e8bdb17b482e83f1207517b61fb91488b5b19a4140829e8a4300e4a4c44958366553219ec13902310ad62588b3c8557219495287df122e156430c878e85530a6c15081fd044101ce72c900f055e406a038c8af2496494a037c01500f64d3413487688083005406c96d3269a1da201fc18b0312076a01ec015009e4de2019c03b08fe11449f840198c5618ec151401598fe00544db893700de01cc0198301007e006200dd90b29d900663348923053d005e37f9894802b272c49b8033002a25942588671002e25b432a845f00de11dc264833d12fa006401f80730552006c15a89131122232425186930862175415588b3048225842da9084803700cc19e897d007a00fc0208073213e3c9c190914d092a006c03893390c1627fc307407180e201ccaa2401b867a01044be803f213e00f47938321229a125404b877f00e2006c03991c30b5a22ccbb89339087e0d3cb2485208b5b24dc00c801b008201cc120844112c2434c2da91b8892b01043d991c4856b1954a7542ab926e00fc02085d50b2a5ec2154c937006600544b284b10ce2005c4b6865512fa1bfc0378477099201c401e803f008201cc8e08e091e6a42ac24183210f22458448988c9072227fc349859512bd005600a803314110056037803308ee132419e8015126e02cc00b803f09620aa41558cc1198a39bc0508945056a0fac84e42b58c9e0ac415a8bf330da2392155c033055624dc037803d00e60c041768f02855725f4019893700de01cc19082ab06020bb487442ab855600cc00b893700e201bc039830107220bb44ff912d145e1d842ca912a855700cc49b806f008201cc18082ed22290aa6327897d0eea1bfc3c584b10c9e19fc22f806f006611dc264833d002a24dc059897d003201cc489890b1122232434b86930baa0aac2528c37086261b445982a9048239e2155c4b10c9e00f401f82b105560abcc368cd71a32316c6608353064233fa1b5c64509290cf619e8033148e24dc4be806f00e60c0419e893712e2005c52a94ed1216492cb388c73135d0c1e326984a85f71754bb8403392fa005c19e893700e201bc03982fb006625c452a836b0baa0c1c9ab88d7121619749259671166e26ba1b5c33d149e0dac5198c7512320c1a1b5c017067a29541bf86ff126e25c446b891112161974460924b0e7e59c438e89af13d60dac14582e912920f349cf436b807e217a183c03f008216b2019c03f00820c1c2d682fb00e601c41c887c700660c1c1b58019126e09044b38a290ca210044d283c711e9100639883df26a90dae49b89670d06162c63a872d0b9628a446b890b249659c44d2865d24ce0f7caba831324d614a41b8430785f624dc039807107221f1c0198967007e317c51488d7121619749259671134a09fc46586ad053d00ce37f868d00e60dfc4a785910ca2235c4898911122e34b442888c10fc20c1c2ea860d0e7e5cf42cb87450d961c741038453064e04fc1b586ad0d5617b41fd8401078a5504019857713b900ce49b807100de00cc00a80af03e639649dd8045056221322f6c13f006617b40198dcb019224ac2e445ed818658fc00080030126525cb7b436b91ae245c3f080331bd6507499c83c507f65524b1f8f8f009624a4294915c860f0dfc4a788d7122223049f3890b2496214437f893700e201bc01e8033002a00fc0208659015e07cc9be8307212e37a48a98f171d1e1d14103804508a658fa183c37f007a00cc02085ef0bda0c1c7878de11d1204ec061804500fe4dda183c5ed0bde0dfc01e803f0b2a54647768e6d1ace0c1c09d836a8cb324dc32c89612ce25fa45a6494f80e201bc0398c5f184124660398c5f0c191f1e00b8a148cb31cb4341801b0b965ff421f43b5860a621cb3842fb802e) (ReplayFast.packedGroup 6 0x38a424f8f2ea5c344b47068eb5235e4b847fc47958f821c0c33387949daf093c129908e9dab11440194d119e3238a476b8d111da94e5e1348cd8a41b09cc90644338866128a9cac42700614e4e33b959a8b5f10ac2d7520f82c622bc9259443241d35263e28d48a71b1c542c587352b2925f60aa80d712f94e2613d937d8b12198c32343318e2a0cc200ac04d0029083e648880d0fee20dc108820f00ba344a9bcc457184d4dce36e86f109ed4dbe12b8037027a53da883d36f089e1154883910508125a54886536f826a011c06180352a921f9477f84f122165a048825369806e53f29b3c0cf03865d4c21f42cd80a6528214ac1fb059a01442d3829519d25a5a9b1c0ed2e8d4d5e3ba944e946b0c1437f8a34857f0f1c15f5355aa0e1a447294c4f833a313a9a9c13d02823b0a855d0ab064245829a7c4570a814d36068807aa68b031406480bf1b66070c6b6533da67a35fc0628f02a67b031c0668d7aa6674ccc6bf80cb1aed4cce06380c31dc14cae027805106d94c2eae181e503be033c03d53098bae2daa982d22732314bd6028825f00f54bce2ea85ee958319cc338866d15814bc656a84b115794bb65a782b5856a2cd2971cfe11ff21a447fe4ccf8c6618ac6674dbf807600e401a8dbea5c30ac48d55005a05a40141908ede9c9f3d1c0d08e4ea5af0b549c286468f0f186436187870aa54b4e38c98f6a59f1754c7b52cb948e2472958c47108e600c2948d51d27b54996aeb8e72873b09cc1ea839ca4c315d4a96525d82e25b62929c305073108962388224a47b484439f845b04aa172291dc72532454886908942b27b5483633992e0a4131c949c393390c161da21a3c26504d60d1a144c3dd051148162fc9864a4032ef49728b70a3bf0ef4a3251d19ab2065a8dec5792335099e1e592bd244e4f6a02ac5430229001e39b87352439001613382630535000e00380050006000402a9504a37300d4062931c86eb04e4226837490f3050c43c48dd8b0a10dc46e51ab83561ffa8d2c0e3034e05a28acc5890e0a1bca8a4c6632dfd449e28c9121837e5d0a88bc1c5258542ce0d1811ca1471b441cd509d821e28a2842d69b02293ec61e388b69e1f49145d44e798d8a22e246cc12d0d8f1cdcc76449d846e17fcc1342bf87fa4dcc42e42bb8d8e09cc3ba864d0ce60bb43c789131216245c94988c911b2492c3f082bf05765fb4bb2979918c20ff41fc80c1093a092ca264e01aede506a6fdc035007638046f0873b1bf5375e37f8dd68d67180c3594e6f8c0626124b7c3cb257a247491287dd0f1a1b144b74e5392064b4c9de47a989ae1ea26ebc039006e61ca6e2c0c5048e4dd49ac450b8e4610dc33b846709a2142c2514015802a4d4a0bec01502f9341e00a8d069acf0054a2f4225802a08926acc0152e35355600a923a8633005418c4d4d802a5e3a6a4c0152441351600a933c9a770054b8f4d39802a53d2484c015121134d600a97889a630054beb4d27802a5d82273c01509cd349600a96b89a3b00549a64d1b802a4d1268cc015285d28ae00a8a2a9a2f0054b694d01802a575220dc015083533fe00a942099fb00549d744e1802a138267dc0152759104600a841099f3005468b4cf5802a4d8a670c01519c1238600a88e099df00548514ceb802a4802674c01525ad338e00a92ec99bb00549324cd9802a4982018c015006101ee00a807a92af33644ab912708fe445a4abc48312ad33666eb8dd508fa374266bc1371841023e047847499ab1bb4c54809699a71dfcc1a4cc7835e4b4cc4e4349802a0d22662d2b1117133063458687048132e600a933299634a440d681a51ec532b609b811680ab00dc02a4c5f8cba317a55bc04b156d26a60aa89a88f97030c3e54017860a005a654c04b259d1f8e3ba87e287431c841d0440b87a6102a412c3d31049329e32595aa994b1de4c90496d809625b23c8c4b10f21328e37f939c992f013c66f470b8c721c2a508c58f142132561229500992304ccaac498d8d162632086c0d1021930262b88c08991702f4b484c858b1a654a562c66f1589320e05d98e898ff0c5cbed4c7b8e2a5fd263bc7152b0531d638a959686871c541a14c73836a57125fec57117f9105e38a841698c30f4ca584c5f8d0a631a62ec0272fbd316e38a8d5498b31dd4bdd43d987b24bd2626c6ff2e3930de3bc94c698670ef49854bfb8e322fea611c7352409308601d969297b30144b1b4ba78c9e599a59bc01504d23382019c47f2dde1fd404a8001001a00ca574d65524fd2ade0658c3294ab11fc4954a4fa10246d40d28ebe949741341f9913e948f1f74912830529d6186c1cc4a4387d21a2ca384a3b8cc61c44216811f040a085c19498d70b73005421685b8946b1c84ca44a338e6204b42a1857725e5263618a83eb050608e44c682e68513005438397d725e205bcad6828925d928be31f83b281e30ddc1b780f12e8d1e76381879c9453135c2a18936942b014c02787290a864b12504c6031469197e32f8a2093ff250c99a894093e31604a0f49e1834a06b47ac47418266549a32fc9f1139e27842c084df13fe28545018a29022a1c64c2d891f1182282429c87411432197c90889808cbf197c1e047418a721c64c2d891f11821bdc5ec87410baa0dfc4c289809413137c029804f141128a6029804f0a86289e3948532943b)))) (q (q (ReplayFast.packedGroup 6 0x7cc3468ddb1bba534ca3f925704ae35a2a1ace8529d23772a19c30b0e2535a66b48d7aa8133a1489692f18ea244c26b4cd691bb637546c480c125e14fa625c84b516c54e769ce80c3019637529cecda7018e408a1a3c3471cae02ec6d34d6d9ada4fa49ce5053a0a6398a9f4c0c7018235929cecdb30176398a6b6c0c3019602f46b64eff9dfe3bea884d0e907e64422688d39d1a214ece7eb8e6b034e3d8a9b4d12b1862447299ed023204e3d34978c45918d94a2e02280371b0a3d847ae8f4f0ea204f4a21505393c2414a8f0ce8b07e63a6a8e7c1a503423e7c6c687511f39443e3a88459008e04dc12b93749f7f095c1f991071b9d3cc687783f3221d3bfe1f98efe9d93095c22787ea9d8f3ad40d08fbc992300dc72c8e631c5a39a409e80471922095c22c94349c43050409a8ec69c3f1dfc09787ad0e624a2a67ac0bd1d69327ea6594c51d0125b62ee98528e9b3b2470f8e188e27043caa694648d37040c4b6880c868f030c05e8d688683002c087868d0d3628a41de8197032a32241a387650ebe15243a694570682519413286f10c161c4c59b807b0172033c3becf0b1f0637749d8807f1d091c4e1de80691f7e3cc41804347877a043c0cb8715288e13e4a9587130de210b41a3946527d2473c3b08cf501aa3cc4a974713821e511c27c86f109b65a1cc6e469b821e1a341de877d1c42327c18587128d331a6c30986989f872f2c3438fc30061474e878902907e64442710c10f0e2a51941a086f11c41002ea2f838b0015473e1de810f288e13e437884db09ba637438996870c164bf4334863b2f6a106a775cdbb1dd64ec47b150df881262e42fd84408017002ca2f868d21be473c64f84e92865473e005868d077a1df286fc30b0016043c38a868d09fe08b4a804fc3ad9a063a24bc62f0c82125a453c8d70dfa229a7dfc10f0e2a008cbda863b25fa62c27dacf111bca3a2ca588f869e333c647c78deb29623a427add1cf23c23afc8f68e15080a5022798c6892f693c7e7fc907703363ef2710c22d09fd383e8b283f720ed357e09d8f5a9a8f0a1c9d982e09a831a349788ab8934302fc731477d821e511c27c86f1045a6372080c75f0fa5002e174810f063a52b4005805f25c61df43488f3901c2040440687f729211df618e8e17289e3cf2280c1f5044d017e346945f248a5462005d45f2a3a0554a56810f0e2a335400585010d22095479c8e0d1a8e03147a28fbd18da4ec422785e900fe476c02f8eb500a6556485745018e2a335418e8e171e7a03148f791f71abe120404c87f5101632447a28fca8017517c346952d0efa002c348868d2a3a1404a56810f288e13e426b82f104aa0c744d08c6d08b6113ca0291d293433ed49b48d928efb002c12a86910d1a5474a2f8501295a0ba4a96810f1afe00d4765933d1e62116cb8087f5012601fc71081b51341002e346945f2a5a1a34a2f94ad2a3a002c0668f1f0a02061c087831d288e3efc26d84dd101a1fdc3be804701be350470782ef2cf9350606693b1013201f424084b71a4a31b412390de8efb03347e14501821e3224aa88a290efa1f4a005cf1f02aa0c746a08e0b2aa203147dd842327622034005807f106e140475990ad009a5566067826300f53c7e0c3810f1e3d554638a810f19aa3d164b88c889c9b39340d08f448f5b1dfcab687ad2abd3f0e6cb93511f85553613198dcaa8b1a34caa552da48a534aa8ec10f077a065aa8cc38b0fa5541e0e798fa9a4b01446925501877a63727dfc103192204fc7df54fd8286116c9ba4e39808a38e2a7ac0bf018a3592a56c3bd2959046e06f811aa50f04ec9438102a9bf113c63654dda80a10fc20784fea9af0ac43ff54d38ec61f4aa63cfcb03423b02a5cc45b18d952c603f93b09f8f06847e34d259a4a00c40fd98dc9da306847684f5b827e04cc7ad4ecd826a050c7664ec9834206947644e41834639027d1c1a1034a3e8aa56c68d268250faa4ecf3d285e3f2a618c04b1861526681794811e9d4da609f845b02064da440680012c79525e06480c51b51524634882e91c1a4d64971548188aa31b2a3fccd50fa61f3c392876d0a9228a43bf96c0a8f717040974e1f8346387aa3cc7b12d9951ae8b38de9276251ac8b5807f09023a3cb7d916291031f4c3e88881240d513e062944ea8bf0c2c8ef544fac5603843fa880b020151367748c6d1ec148fe3318705247d510e6fa87f4a85f5b9c2a5542b8a3a50860a6854aa823062c27f50c588a2101409050bf8f661f321b4c36906c210e280ac04b0092405285bd0bf216e095412390c4a16f42fc85b824b21dd42fe124825704a642fa863d0c7048e43c2a05c24b04ae403a80cd019049240e2a04c45127bb01fc09051618c8e157ca334df584ae5f0a6b7c1a3034237d46148d6e9e8343b48b0869122d5301e37b837f180e413a724cf411f9e06847244e359c6a06ac0cf81a91c5938d660d819d033638d2733c76906e6347c0fd85b0936f144c4db4c4f9b22313c0cd8e3e85ab0b54a114d919faa313c7334d639b22127c6b153cf838252929ddd6d932054ec6c7f8092a1773f7488490bb23570adc8d553af827a1faa8e6cfad1f0e3b2c7d38d931e8a3edc09e84832cdd380e9d791cd1c2611f470151cd88fe12048e653afa38a383424191eaa75b3a1424f9124a74735cc24f8e06a73b) (q (ReplayFast.packedGroup 6 0x11440658047026a00cca9e80671bce20bc45f889b097521a6256849b22a637848a784810ee74c245b44207895a126c065970f0282081c6b88141019612b47d48f6d1b1e3eac4f28f930092116407981891e85081e0a08dbf095a126cbb880cb2e1e011c10384510066259ca9e806710ea20bc44d8d750976066c6b78da0840f081c4bf8c2907e6467a103c207031230a41f99170840f011c0a080cb2cb23fbc6ce8459187d018625c800b0efe2becb8784ad093621a403085eb040e1dcc7c245eba12a09448b3420788fa2be45b485eb040e425a030c06500c2032c127825721623dac8508dc31ce25a047b44869895a126cb878c9110d23e346c58f85184b3d946128f8890d336fc06584ad008e04d43b984510066019c6de8de71bd221a42ca977f08491dce09a80470196454c744909108b214843b94c919b7e12b424d80cb2e1e05046878c911ae311440198d971b0e36542ca847d16d1324671b8d8f1f563ea40228c909a1f050406580471a1e1144019953d105e35d40d181a11ad61ecc6b84d7582824142687c0470196343c0c48d7508b246026bac141263a20bc1f981ed329e45c2687cd0f12ff472c6fe897f1fd912ee22880cb08fa15b40f684bb18422da45b28b6b0ce21c8c9f199169a1f011c0a080cb2cb23fbc7258d9d192337d43fa875092ff116443944b980161dfc57d970f095a25fc0688d0f1232126c25c90351b5240e4800902f184b120464844b9ae1e002c25c813706fa309225ccdbf095a126c934970f1b4612e46ba8d8500663d526d1cda3200e031c0194d75808e12b424d9269097235d43f380670fd2210443487f51bb640fc0c48db49bb700cc23e8da5084a36e42eb94ba9b6b36bcb688fd08973031c25c8db91b5e32462ca8b689073109443d88392a2d25fe005877f15f632444bf8d77849e095c8054afbac520984c1f896892ff3584b878c9112fe0df457d4d61808e50ca648c4ad24d240d46d490391bb6400481784810fea16549fa497f9b7e12b46b6926900ce1fa443487f5192235d46b0897f0066368a6bacdb50066418a4bfc97f1ac336bc3a88e5e95f736fc2568d6d24d2309457d80471ac12bee256849b206a36a481c900115f640ba6b0c137251d3096256849b1eba36147b08f4b1eaa2bee240859515f525fe2ca847d08492466028825b00f502962a48763014a392412d818f18520db2081c4ad24d21164225940520d902963b1875f014a040c0cb8293123238846128d7712fe00e46ba8e231c3235842408d81808e47fa6bac0450fd220b43fa97a71d9e1d446ba4d779aee3c5c1288eec9aef093c12b8ef4984b12dc22c84b31c4e3b4c6128d8092ff3bcc70e8d79008a00d49ba87509233040c77289191c363b0c6bb8edb221e3ba23b9c82f2f4d040e06080cb1c35029625687630ebe406408181971ada25fc149877308b212cc71783211bd23e340528e8e9c5f370c7388f6b014b068405247739c5e015c71887731f1a09447b24773884620343b98e8f0a4239b23b9c7731ed320acbd34e31849e095c7b5952d1ce138be01b8c6d1c5e0c847c48e311b161d4402293749c5f31b401b8d871c5e3da424080450f961f924bfc4ad1ada25fc211880d0fee3244a278ddba06a36a43a88e58992341ec73487511b7125fe2568d6d251638b2081c763203212b43e0875f0016065c6b68c91020620343fb8037095a25fc59092870c9a376c98e953d096e11644538af9249e2c626edcddb239e3e2c1f982571d413e2e74381a31c61376e3d98f8b049e095c1498fc71ce132462568d6d2032040c40687f71922376ca32800b0d1a60dc23b924f05a62c642f58db89bb712dc22c82d31b71343e1218d0f1bb546de0678149236d55ae6d3819b1b1155667428fe1034e3e0a723d62b012601fc723405d80ba515c6b45551a0523a140d08f82aa9b40a40cd8f82aa5b06843ea4cb199623a8c82e81a11f49546679d87d51f91540623f967700661fd42f593f4a8cb31b4a049433808a38b2a05c0c701763ad2a04c0372c3d4d364b68114a3a30adc3ff4cf5819633d288ac4510241406609e813b02663d3a6edd40b20311c4e6e58d7b1bb637443898d889eb73c0c895911521d21c4c7bd4f45826e00ca775ce0d25723ad2752ce6b1b7601fc7754c0f8282040c40687f71e8a024c03f8eb31d4a38ec12b8c0e9e8b382c6fc87131b253926026934c9c5702e46b6804d00f529567f08ddd14aa446a0aacf031e1235ec77d81551e01343e028807a99e744ac22a911497b34e74811902124d2406c76c92791b4e04f4019471384ae52021a0c1f71a1d05560a0825708aa00ca02fce351c9206940d18e2a80175474a56951d068226141de810f0d1a002ca2384f90de2136c38998dd28ca055402f9793085d017e08783bd032a4b0c14681b723a22f64a94842e801754740ab8341130a0ef438a810f19aa002c02f8f5b1e1606546ee943303e6033ca2f94092cea03b47a2955b06b25c14679896d00a950ce005805f1eb6377408783bd032a3c2ca8e81b5036650227add43300be54740ab8341130a0ef4087868d01aa0c049618cd904f606540da81b9036e47440118bd92a5210bc7ad5433877a50caa65d6272fcd52b606b94918d1a132aa2bc0bb018e3a02a04d4090fea202c2118f82a89f116412b8c6ca887534ca3f525782ae) (ReplayFast.packedGroup 6 0x1c1c005868d02aa11dc29082111df63dd487789e504a309444bf42118e0e1fe42c981410f963c247628f051af63c04023803508aa08423e5c03713ca36247c08f790f961154b7787e517b31fd4aa749e58e0e31b4a6e87128a43126c05c84ca82ab018400187630ebe1c1c005868d11be055477d90e71eea43bc80c842308aa011c4068c6d0a4225fe41c908882ab1a34001806100160552389c71322321124891471388aa113c88945939db240847a69481204d0556383875f0ec61fe446f8155098a3d6a0aac4ad10624e745ec871302aa05042c947f990721fe22c9cc6d00663de2030c0030e921d8c2a1875f0e0e1dfc005868d082a13c404b818f041a03d44bf806113ca525c2c98c0f184a10ac8a48663042e3f0c90e8c12984b62e4609c4c51bca3e1c8b18f1122aa00d409a842304aa32fa607cedb1b5240cc7a793b1099201fc0698e588b2712ec34885931f1a63fca3549e58e0e1a3412989e5098a0fdc6078f591dc241d4636844f29ba41a2607c0b9018a13246d949e584a6105404b877f019a1a44607842b2292198c10b8fc3243a2792607c691019a094cc5c89e587ee51342f0c44b20d90186346800b0ebe1d8c00184f1031e1d243bf8415012e083438380f512fe178446f80611b963bec7ba90e92762132403f80d31cf925fe20a80970efe493c213866912ce07fc1a58cbb06da51e401849678cd216b414f827d2a8e00c444dc069099501862f0868d0ebe1d8c00184f111361314781912b1ef637543ea82570346018488348df817213249ce45e18d1a1c1c3af87630e92000c278818f0efe105404b820d0016226c07a84ad0bc2237c92795470cd2506c14f81ff197633a22f0c4ad0bc2164a46fc749082a025c3bf820d0ec6150c3af88df216e095c1af8f3091bf050406588df1b123e047be8459090226e48ff48df89e2501406588df1e12448c2258c6c91bf032c22c8fbf18da1ecc783489b9b4e49e476c8f4d1136408c26580b901a64ec403f8e56913712b4063933c90d3163c3794839abba42da418c45108b244623fcc24f04ae42323a0d0b72bba425a34dced90d223ba22f0c0cb1eea037cb258f4103461ecc87245939df61a4478b44bba0361a4481c420f87ee43e2030c7b32251000e3a487630ebe1c1c005868d00c2083c1208003097613c4a788f8722c645348498de522be011c09a845504a2030c0bf44bb8e0e1d7c3a482410ec612eca788f871e22458c8a690931826379225dc7070482150ca0294f122aa3e1c78891632126379422782512a9109063bf84bb15f613ac12044bb89e209061498196840f1154a5b95168007083c03087c10a921d243b185430ebe1c1c346800309d613c4a788dbf2e1e05041038f672152370484f90ad008e030c22a825704235a043f242078efe084412d89192bfa3924379820704b6080402881892ff60bdc120835f1a9a15ecaa042118422081e8c6824f02823e5402391891bde45fc06182068423093c0a0818907720a3c1088fb71f4e3eec6c98f7108aa120c061804923fd0846bb8814104223fdc705819b29850846023824f093629cc0a082e90b26030c2f082110975178604b8d3d040f120c10344bb81861dfc25d86f28b2705046fc8d9f1b92545c0cd80e32c2220c225dc3f302820db418180470f662b0434b88e7244a43640fb953f0bc262fc5a642118d160bd472483e905cd081e01c859508aa5792001c20f028201842a485430ebe1c1c346820709fe3bbc26d94f100063d9c7788dc1213e42b402380df0186115412b87ea8007093c0a082111f6e3e9c7658fbb1b26115424183210186000c8ff4211849e0504023821104b6392471584bb1afe3ccc793848323fe115479b44bb8642303a108c43f042247a479b8e0b2386476406f84830e81084610893331df2638c7964211849e0c84b75880d106e0844a55859521a5081e3a4870719aa1dfc0c780f5032e083c0a080610f8215243b185430ebe1a341068303074e4524147829729e2501425c82071ece3bc46e090ad214a011c06f80c31d9112e63bf9697085e12e4323802f04b63302103c8b3032e002c14b818f02b611dca94942d283662640c184bb00d202e410344bb88ee22cc3bf868d09760c04b26806d1ada081e67481f5040e3eb47658fbb06421a6a103c24f040e3cdc70583210ff231b2103c047049e164c10391ff089e3cb22c9cd7f29be381225dc2f507da27ec03d44b98efe5a5c32387b106d9083e03087490ec61d7c383877f00161a3410784eb09e22bec25c8d77041e1a3403084bb29e23d6225dc4f100161dfc383875f0e9213ac57d8dbf0a921a3402381370b2612eca7890088b27014412d8e49197238ac731907120c249a46d987e900fe1fd4b4e44bb8d1a53c483a907120c249a46d990170b2a120c41c420f801601840cb818f05261a3425d875f1aee083a25dc763097353c4819420f8e0e33543e085490e921d8c3af820f09fe1bc41b9805104b6246465c80b91dc249a46368f58841f056c2a1877f0d1a083418183a729e23b8483a90091b6650147ac88b3040f0c84211820f101a192c2c985d7106e2cac5a688df0d99029602580491edd018625685490e921d8c2a1875f0e0e1ce43bf800b014a13ac2788afb2e1e12e403080d11c9224641219771093636fc103886909763e346128d8a8977))) (q (ReplayFast.packedGroup 6 0x1a2c2228e1f03320a2424c8a73057a13ac21c84130ac20d8c69a816d03c2029c6df807b04da0ba43d6869711ce48943ee8ab529da2bb45614ab594e62b843c788d72d191eb664c82b51a820afc3d683c70096012486742bdb1d618ac31c8499009e0af414485432a8263ac34586350cd618ec315970f0a722ad2576d6711af92b865848b2b162e142c5874ab594e6002c609818f11f20dbc0ad8223053e0ba434b88e911ce4ab491287dd156a53b45619855169a2d1496a8b5895872b0c5658ae10a162b3a55acaad2f322d3457992d515d92ab655688d715610af6c7586390c5612b4249804f05120af23d6c2b51a824fa45398ab52f010af6c75868b1a820ad4139800b19320c149f48eef033219ac31d862b2e1e304c1b78223031e056c1cf829f10c60ba49498d77008a0af2073c4a90a861c1c000814d0f5a55b437680e695d7012c09d8c0489531f043a485430ebe1c1c000814d009e1dfc29c800b0d1a105427884e9012e510c37987ad03325f9caa098eb25122b041b195ad09524cb431d96ff1536063c0ad81c702da0a7c6ba8d3505d253c42138d6d14e635dc34b88e911ce21f491287dd15d653b456e97991afb2d345a28b410a162d2256ecadd15c21c04ab34aeb9af25e645a68aef15d6142c5764d79955a2ac4ae79567155d35de5398c991a820ad465f82bf156b0ad46a09599028237d455a4d719ae244e26bac04b0092011473b4c0f804e303a612c037007600d46be486992d2016c4344c1b984a306a2efc5df0bd2476422491c29ae30fcc8b94d6f8346068474d4d61809638e2687d0191d8604dc76d4c9f993e417c834906120e236cc8198f59080a120c129813727e133ce1298c6c98d73c0c63590e8997f326415a8d41060a19cc1398695319e0e7a64fc04b008e3eb264cc68d306d324e27984eb2d5d30ee97f9469031230ea648c0d11c920bd405a4c6f81a2392417a80b28973105404b84b88b27120c2c94c6b88465bac7b34c49839a021c16b80b6984b03249ce4c1ba73a03340628db297cb304c1b94bd99da2389254dc037007200d46bc4a978c9a301a494ce6912523d82549ca9b152e17745494929835a416a2f4c44b1251177e2f485f10bbe2f922f5c5eb049e095c858442594ee2f64542405f80be109254dc5e71535304e36e8c48981f00ac0c14bd98ad62a3a4f2cf230faa3e724f0ca7714d229bc52e8a8f0c9e23d24d0c13502823e1a4a7c731129d25fe25b8a7691bf0324b2548319fea066c7dc47fbb16e0d2a3fcc6873001083e10791388e8324641b6469b9c7627847ce40a5808e0292290c0c9193d109660d8e351c8a06b479f42518d363b82001c003193d08460cd81a31fd105561fb83f51e1901863979541192500ce09d8e20801b09341299000800703344d040018d1a6554005868d0e0e1d7c2a187630e92000c030800102aa0844019800d07ee0944212845507ea451c3d9916a884b126c92784770efe1a343fc87411f1a3e2463784250b263d9409d8e2109d6148437947f98076362c023813527e23084201843f1bc5094623b91531bc23e143a0844f04a2452a3a0c1351b01003624d924f08ee1a340aa877f001a40bc64c8da92072526476d84eb0de610948008521aa1a016a212c4550b2a5c2a006c4770d1a05542128521001a36143fd841d0806101421f8f568b275bbc5ec817e801b00ec023813718424fc4b778403001a1fd404a843f1b61109623b8f55084a1486128926c884b04dc02391ff1b5d00ce00587070ebe1d8c001806100020844346815500661092108c255049a094c3a040338ec61d7c34680330a42114422a8593099a034c1fb8de91f1a0844747459387ee458a290c52107ee3e12290c68d0b26133406983f71bc23a24108c1a105da1ffa019c68d042200cc26283f71f1a1a447c340338d1a131409a80470a4205fc01983f722bd14861fb8de50d2237a2108c68d0a421fe47c28fab02821a447d384cd01a638dc02282108ff31a3402381350b261334069821107ee3a222c9c3f7229a1a448a9452187ee3782212c68d00c21d7c21284c524d11096005875f0ec60184000868d02aa000c93c85210e921c1c3bf85930ff231ac7a78f610d223d64266807701a63584716807f04224d4c27586f31eba120cb4e87f510ee10942c8859500b63d2a3fcd2790d1a1fe409b84bb098a40ca3fcc0470d1a00cc0bf9071099a034c1088e648b271a346dc8691098a36ca290c68d20ca1a442629060842301fc01a937682ab02e406480cd018a132c6d9400180c2000c3b185430ebe1c1c005868d02aa148410884770e0e002c3fc80010e260946935848e800309440a0859300765bbc61087f5000220c49f84001808e000404a8d889063100c0068095087e374a2c9cdd11b023de2128cda720423d348138047026e11548ff415580c2000c3b1875f0e0e002c34688df02aa08466e5901b21ce3dd487790eb006a011c09a84552d0209443f241558d1a000c46f815500c21d8c3af870700161fe42628957042205043e588310b26062487a803b2dde4fc43fa800d298120c63e58047000236247bd8f812a023de23e5c83119e5164e0a089570b2600ecb7793f1105a1fd400687cb012a37523e5c1410066366cab58d748b2737440798fda8423369c8108f4d24d23d14811415580c2000c3b185430ebe) (q (ReplayFast.packedGroup 6 0x537202ec00102ae024c2bb83630f5e1ecc0f881b30d1a49143e984bb00ba09b225dc1c328e209ec48c962684db253c1b6825b04b20a6a02ec68d03e2132c0e181b903ce062c136947100b912e600584018166506c491405dafd20664005894f06da090c12c914910be017449189e5268a0fc47da405d8d1a01746b48e470fea202c2008c6a84db055c3a040b38c625eca049c7f90166024c136874907d61efc192c62b30d102ce000818b030e024c2a1844503e209b43ca87490366055c00597e907d602ca0f2c2ed1a8102ce34684cb2fce06643df930b03ca18ac31d952901660a7c0148259043a10bc25d91cd0faa3cd2136c0930e925f9c00087950ebe07c40ab868d05d22464180977104c2452413697e92fce07c40f3800b0d1a132c19283c51c0212e45608a730fb21a5a25cc68d08010c9600c87be84db024c3a497e70d1a00043af81f1060209848a4815712325dc43ca8543036612e4000818b091a061cb54868d03e25f9c1808261052e5fa40ab891905d2079c3bf853900161114265826d078a1ec4575849b082a0834181832484db5f9c560818b030e066434681e50f7e09b431c8988897312b4000868d01261d24bf397e905d2079c00584b90936100664c840125d912e604987492fce1d7c00081f102ae2464bb8868d2fd21e540c5848d051e0a5c180826122920ba42a181b303ce1dfc0058415041a12e4181988531d60f14192c3fd10de21b469688d1119248943ee8325155a53b456e4325b17e2bcca768aec81271a343e98093064a135c000868d0fa606cc386818b09fe0fac030459d8e02165cc4988c4864b549400042898d1a1f020d9c1b30d1a5514383875f0a861e54ba1947e836700040ab81f1037e06f40d9875f0a964bd4a1592ae836700040df81bd2a8206ec0d981f10332013c3bf95450e0e150c3a4879531d63564bf3863b0c7218d422285c105120c9427584f10872104c266c0911a690c96222868d2a1a19ac31c862b02ae14e42b284cd0c72159431d862b03ce002c346988501220a7c1028259043a084c1b78a7301ce0c0c20a892312ce0bb456195cf1172244c4888d2d10a235e42ce8325157e0fc44e249679d0242ec6ea49238d1a32643e0d2ed0f5b350415fc2ed057d1336222800b05d2098448c85ab283609b653981e715361eb434b88e70fba2ad4a768d7d057e2b0a049d32d240d0006000814d01261d8c13685190a9509b604980010d1a09b43bf83510e620d548fd863508721d8ca69892318a909b63bf841509d213bc04b951a84830534096854a81cf00c46718412812700040a6800b01261eccb4487ab0a3205541b1826d0ff6039cb2f80ef06dd039e00580010126146413694210e0e05341b196890f5605543d987fb01ce1f04120977103320754aed84cc8f971a349768d4105da5de2266c707029a0d8c00589690d1a543422287fb05ba4864266849b09751336ad9910923c20bb41fa87ff1be512ee6a0868d25da0bb41e387ad00764412136c001029a024c28c826d06c71d7c2a5426d8016000404996890f561ebc28c81550f660534027877f2e1e12ec27581072bd65d0caa287c105121f2c266843906c65dc4222826c899b325c64d426d8f561a3497b826d062a01ec2668ce90826259a266c68d09991f2e28c97430aea0534af59689009e1dfc4e59771088a1f2a4e5c04f06c633ec21c47cb8f960ba40cc853925ee1bbc4e5807b1972064c24d82f70f5a2baa4e5c68d2a1a126c346950d0f960ba417a87ad139635c4575cac105d229cc34b88e70fba4a5414b828f156a191ca76845d201a35f456182732429272e8388c0d2d191f2e01d80392122426c1f990068977000425d8092899b131406d44bbad12063a200c2bf1a810556278818e820725a4388822081cf07fc398836e812700040a6868d0126039c08384012ad9039e34684010002024c0a6956d01da063a049c0e700021a34aa08103012610040aa97428803150ccaa41558332002c34680e72a82040c04984f10ff613ac279877f0e622dec8fd932d08020dbc57d8639279a016c03b9245088a126426684bb02aa41ca25dcd4105da1eb44ab89b484a356cc0aac4bb2211040e3af931a812755040738001029a013c3bf800b0d1a024c3fd99550e0e150c3a487c131d6090431586390c6a111441c849928f6309434684c518360dbcc7586390de2104c69a862b279a002c0cc97e7051205b4081815504a212ee1fb83f5228109463e58f03223a2bac7ee4155984a0944934901520663f4c81190171b6604f46e241039a820bb43d6409380021a342778093248a51fa049c001012610ac0c78415012e040a049c18f0002071c073800b0696066420a80970d1a1cc4096836f280a040c02d8427098a090c130809320e614840aa813b006e592c0f68009105220b441787fd26d212ec7598e8b26de3aa225dc0a3055e0ac4868409381260554a628037027607b44178ab71395040e027877f02da1cc469a820c812753146ba90b704a212ec0818037027a4ebc3f287e900124dac40080931aca0024b41906a81cf4914073415582aa3bfa579cb4d168a2d64c8b8b4095db2d34b948af281cf1a3407387d289531934ad894ec857b2fbcbb48be681cf00040a6804f0efe14e400587070ebe150c3a487c109525c3c073954131d618ac31c866b0c6a) (ReplayFast.packedGroup 6 0xfc00087250372055c88b8ae70efe1c1c3cc855d0af53586000803f03721c943dc863b0c561c1c3b494d529c1343e236857a99f704cc09e8f8e996f330cc09857a94db0fcc878403f807e480c536857a88cb32dc2324c55819253d2536c03f0d1a3154af4800114da13c4aab980a998304d40a08f8e99733f2c64fcf8318d71a447de4c558d1a00fc000872518aa132c6358c9b89e2126a635cc0d038a063a62ac1f1031e13c4290980a987719a413e829e8a4318acc5740038a42000a606d5290f711f2e12490ca8f335abc3b4406f88f22fbc212403f80de00fc3cc960903211e66a92806f807e064c3cc806f0e0e1364b6780691a991e66037857a875b26ec50c856b13e901be01f806f038a064a037c725000200fc1d6967f03261524383868d03e21e64037806d06011e6634684c50f96463a381c7030f31301675a8ff9034e3ef25f7c9e525c6066c78f877d0d223f2a5f3caf31fae3d8c0d4905c97770a24701892a96eb380c3f942899bba385c3488e0c807f00fcb04828895f723cc4a74af395e63fac0d18f4895e7067c9ff4aeb80d6152a55ac0010d1a12ee47984ba899b13347854aa7a53a167245fc0cb2a7a11f445f856e94db54940c746cfa87a152a266cf3d0d223ce219dc19d1d450a260c79525007f0a24000833b0d1a13ac38384f10e4a1dfc149803f2db24c8c318863908e611c493585b10d9e1ee201fc4f10af6062c27587250efe0fac3dc9339007e18ec31c8635088a57ac21c8413099900fe0c5870702a661fc556803e86771a34262833a94b729f45338a6d11ea296a19dc28906765d0c000870709d62bcc55a854d0316306c57d8aeb154d2bee7fc8fbd1c1a038ca734ab595e600048f59245051200040c5833b15e65d0c55a4af3851213ac383833b2e8600042bd886f03162afc575c04d1a9911e68f591310d2247da19dc28909d61c1c083818b07d61dfc39280010d1a131457586f309e2054c3dc933930fe18ac31d8639088a104c2668725053e34d4053833b19f211e2576cc1b13ca408c6d98765006a327a575c68d0c6a2b9caf08cfb03b21ee2570c68d098a0bb44ab8b6316ca2dac21b9124957f4ecc55f8e5103423d22553caa7157e393256ec3f732852b0e8f595311a812afe0ce819b1c852ad678f8424955b03440374aa79eb2398c0d38fd29447383c896495f9f7a3ce49d88e0c8efb55347f0459d8b3a1df23a2c2ed12b90a2614485490e0e1c943bf857b09b213fc9dd848d041a11c43a292c3031d1d1639280010c721ee4059834d2d0e1da2367c6f32d5e0d7c69a876900da51622cecea507ee3c62144ca2307d60a22203cd41056a09cc20342898e4a00042a487070f7218ac31d8289009a1b3a144c0010e4a1ee431d862b07865fa4005868d098a59fc2a48707051261fc03d806f071a1da42ea92f50c0a257c37884ff082a09445398d41056a32643a283c70b390a2600585490e0e079c367868d098a01b44ce830105124b82511c1f1031d1336c3f84cc8d9f01ec0378d01053e11e61328768880f350415a8c990e8a62fc3bd864b10c61674367845108f2101c9f849e5a4be40a24e5c1a3034a38ca4e2cf5d035a39924b4cfc71d79171e0e4967486d70b8c2e3836a92cf11bc04844938c5a18f4249488187e24072073cce9272a039a437ca77096229fa42fc197032a20e60ab96c28ff7011c6b047f983f633023eccf7f03363f7a14bc29714450cc619888688f83198cae547ad84d23922107c20f20850c46a8684cb098a01a4334829b0bd20a8424c81fd041a109c110831108351e569e8805b06960dca3a2cb8b09622da23a1d801025d1c3663a96188bd318c4a25410399c6040a2e0c5e70bba2dd2019c0331a1d0a661488298897752542a5440184f6508a1b1c77f2ee222cc935927484db1d0c35f87448117022c05b405d80ba0fc41fb905880bb44341f990248003002c346800100ba1d8ca6989a90482549439883eb0e1a135c2bb80612822220202ec05d046f150caa241b38e22636a081c71131b600c2080d69f0676060a049c7112aa50176000815706c6024c02e877f0016040427984eb09e2040a080c00102ae0174b6a8100820762dcb1a95450e9207cc96186f300ee016c14d4101891a4914000815706c6024c02e81b30efe002c34695450e0e1d24a6e81f325864d0403b80690536065425d80f50202304c3fd8103107223e405280270af6060c61d918b0af61a349a0815706c6350464c85e902ae07cc05c92c305da495c4ab8f0723fe31b41be8f7482030a6c106805b03fe198c2158031011a0a82049c68d0126491408040938002055c02e81f3019e035c03b818b091a4b0c0c381b303ce1dfc29c800b0d1a49141dc87d30e0e150c3a4826d1166024c1e287b32d5208dc25d8b7b057f0afc20044bba49e506c24d80b300b60832200cae10c9a2eec5578aa9154a142c55342bf857e100225ccce928350afe5dd82bf0c9a35f2200cac30dfe2b345639347157108de00081e7036601740c58157258607cc03b80d7019e0ee434692450fa6150c383826d1166024c3d98749091a1dfc0058b7b046e0d7c106849b12450a263d68c98846f002c1b984b900b6493c64c800b0802016c92782888127024c3d79471129d024e5bd894e80bb00040ab80930aee0d8c02e8bcb2ee208dc6ac426d8316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c0c483e5074d0c1e0a992c2857f03bc15f8001007e4f1431d862b03120a8215fc03f00024f1431c8565060e18acc7380ef03665d0c31a93c728b61c94a0e84450efe1a3427884f309d6148437984c500de17540878193074613243db8703057d1ede4188aec8e071a349768c991a821a3cbc044c98d1a131425dc42510de47aa183c03f00024f1431d862b01de062c150420fa59a29fa066c0c1019a3a12077c03f00021dfc264820f03665d6c39880ef060e1eda107c0010d1a083c25d87030366083c8f8895f2792063a4afc001041e1c0c2d283469247084c61d47d992d241fa3cccd4b274a48d2264c4c9041e2ad2264c70303661e6426445fba2de4edc89a44c98d1a083c2fd87030002132403b80b901a6002c55345fb80021c0c10791f10bf606cc0c788f327d917ee000803f283a1c0c0d9820f0d1a54ec2fd8799acea063a2fdc5fb10de47b2381c20f2a491b3e06280c7225916760629456868f0d1c2ce46078c9a4b2445c434798aa0d1a2e3c19d1d7913a670191651e72476c8e2813d2a4d123e6278ffa875301dcc42420f8d1a000401f941d0e4a516c9e2820f0efe0c1c38386390c561264c42842d069a347c3b443078c6a0834290420f80160ea401f8001278a18ac107945b0b8e06cc94f93c70e4a1c1c31a877f01ea18e4a0e8445060e065a1f2c26910dd0c1e9ec83c5074a4c440c1807d0d1a13146b689e112be109415a8c991a824b341838b92875300fc00093c5041e06cc0c3862b0a9218ec30342bf8fb24092107c00b0a9200fc000945b0e0e083c27f84dd2ada136c60993c50c56639cb54868d098a18e431d941d088a4f1c39282bf031e5b3cb6b80d500d202440188e670eca11e4570832c857f00fc000945b278a18acc7396a9078a4f1ca0e853907ca063c0f382be866757dc03d42bf92460afa107c00b0e4a00fc00093c50c6a1dfc10684e90c561c1c31d945b0366063cb6780d5053e0c543878798836700fc0009536807f06ccb048001007e06cc392820f09e214843dc81d11a1e123a107c1b3041e5822146c33310d1083e01f86cf041d09a6ca6904c841f06cc0a9803f00021a34529876519261ed410782690c5a18fca7f8cc319a257cc14f4269800200fc0d98a530d1a324c10781d10baa13ac27984f10e4a054cb44815b0efe1bcc1d4828d03121c0c14d82e92a6a445c9428269179601ec17b947514e60f147018a5b197e0e9a146c33304ca016a107c7b5007e07443b281b309d613cc27887252d1200043bf868d0b1245643319431075245840c2818911e60a34262820e9927294c3b28d7894a713ac27984f10e4a1dfcc5b87690312341c3dc8c932c3a294a683c0050c6a0064379833900b5335600189e5099a17ecb598cb898d731ac7e54cb78faa3ef257dcc0d269a531c43791ee8d9f073c0008afa836706cc34695e70d9e32dc6b04875a98e420a2b7c82b10ea15ba57dc8f327b1217e388866328cd1b3e0d985a519aa2bec3da8cb715d647c434686cf007e5a24000877f0af64f242af8d0710be35b414b859c95f706cc00093392a7200fcb448afa99ab06cca924cb7836654e401f96890002074499c8afb8b4a2bea606d34d21052a6e7c181a322211d662f683108c0b36ec83e848120ed17ee4f294c72aa21a441d34491817a030c6b94407a6d65a72196cad9159a15ac55c43119f060b563ea8f0a83670b543b281b3007e0004346832d062254d406c8269196e0c02188c68d000200fc0d982d50eca1c1c392877f080e15742af84ff098a54349a0848d092210b421380f524120c4430587b5053230ec7e144078d1a000401f81b305aa1d942bd832d8e0e1c940e884c52a1a1ee490486690c7210b424c42d58e0e33543468001007e1c940d987070ed25a2416a832d0efe101c2ae8798880f1a340d9803f00025a2416a857a865b1dfc3dd87b90aba18ac31d86350de613fc26294f1053e10b4b4742d58e4a1c1c3b481d1098a53c4a8687b9249e19a431d829f0ff25a3c1bb420f841e21bc6a082ed2aa106ce6068d610d1a00fc1968d7d0bf635fc00587652d1200cc3da83c5181a1d642ea8725000212346c088f929ba0c0c1af85d3014a06cca2c8d1f250a23cc121826527da306c5608a9b080e306c6b441b38e4a0cb43ac8d8129ba35f43da803f0efe12342fd8d7f11f20d7c2e9855d09fe15246069689000218140d9859f1c56458416a827b04fa35dc5154d81981a15ea6bfc3a5032d17ee01f8187065a15246bf86010bf635f488b87650e4a5a243ca829a9aff0cb401f8c0d0af61c943ac877f091a03d434688f9107201a468f8179062a040a6bec32d0eca000401f8d79ad1235c699c930315f53036392832d007e00040e893392cfe1d94b448c0d007e0cb40e88549039e06e43b2968901b64bd41b64c0d84d2253a4f0d07d1d763f140d089e0865b30341968d619a1e506a1d3cec720ed0cb600087250e0e1da41968c0d007e1dfc246857b0aba5aba196cd61032e000439287070ed20de401f8c0d0f761ee431a88f91ac21a2c9ec8d6d2d120e9c1968d709aef26746b4877b1af130366bb803f000207443928c0c9af3350450382731376273c46e89de9aef000439287070ed200fc0e7967f1ac205bc00583791ada000401f96891ae335a46a082b52e4e32626b4ceb51c1a01fc4af4d619ac2) (q (ReplayFast.packedGroup 6 0x29b2116c23702aa1f04037420980de055428f8513009e126c24b84ef2abe284425c41558d1a13142a1806f029a1a34a15806102aa0624104958b192508262a1806f0d1a0184a15851902aa03b4146800b0d1a0ee4607818312be16b20aad5870a26013c0aa818f1246148407284f31422039c67482990b5901be2a1823700c20cc41a3806f2dae5b3c0c58187001602e4b0c8209180a04542668f18841321bc55a406f868e0cc42a183c300de002c1ad85d5046e0184144818922d208dc1ad85d50d1a082429c8115045a13361bf8c98845b37ac8788481099908261ad8fbd225a459470690771e72094c8f680df0846552428a880d09d220dc11690af107a0822144c00b0a72063c2788e0305123c7c3be84cd8d1e04545b88c0715f10a2653d8a7d152e299a037c331068e0f0c11b8cb900c2140c14484cd00de15344f2813525c62fbc0408820899b062426684798846201c409811a868f0cc42a1823700c21a341a396d702ae5b3c0c58187001601dcb0c958b0c2211e452d8c2d18090d1e19885430d1a1edc1988237197211dc60d849b051213c4266952108450cc6030868d2b0e13142a1868d068e135c278810709e6248c1988c930cc2047c63184992b9601a46748733307d0cc62a18347249e13cc278810f09ae08dc34684cb2a1a58642fd934d12461ccc1988cb695272a4ca4e43478016150c11b868d099654ccb0c8346992754343084c7f9a6a0dc2635c0c71da9317e3378cc481e31bc407843198ae60c62627c02718bd2ffe7cc90489777031c9a84b7f82b6313a453c651114d2dd60a1934e944704d48594965808a2592494c24529751fe60e398fc823704cc08d435b8eca0d6a2d7c7110b5d1e4e09d8ecc885311ac214475984b21fe2244c64f09111d16342990e8bc3198c68d40f3818603ca2efc6ff17fd167637f949a8a7b2e542588b72860f11642f040ef87ae03ba120d1d1222107962bf8d5a83bf24a47d18e4083670f3429e40efa60a0e6a030c54300c206cc0c58189066e056434694c904825a9cb0c806d0486098c12e84d7198613c42798dbf2e1e543460d89e515ce4b8c24d8bbb26d60794b5781df0a2a5c1405285df1c061f9407781351f95079631786431a01018634681b300c2150c0f2815903320afc00582412d4e1334a178c9f29390afe346953280c312342a184d70f261f4427f857719a60d34120806083cb06cc0ac85431986002c12096a7057e150c0cc81e506210afea56854303661a3415f83070016150c0ac82412d4e3352183c00b0d1a06cc2a1961909950afebf187d0851b333426241e5899a2dfca17851918d506ce2ce818b0b3a13c41468759046e066409681e50a2e06ca0f2c759051a1d142ce84f1046e13cc0a98543033206cc0cc82bf1836380c28a8c93198206645ba83071446174c97a80db2f2a07640f2825094471a240f28a22860f1a3418386630c110afe15f87c18a322dfa3a2c28d19361672146c68d051a13121afc12d03b90a363469533025a16743ac874509ae13cc27896ad0d1a150c29087d30316335c68481dd0a2e145493d950d06be174c65b87c10c120a32491c62f0c8212623a2c54319864dfa2cecd0f046e15143ac8199124607c43a2859d037654622cec12d0b392b0e0f292e08b3b1d642a282371a1e248c0f887450d1a5af42ce4a5b899a30b4a178fbc8e8b1a34b5e81990a3207140e18ac306221d1455a807b03ca61ec61649239a1e08dc2a1854503321a3452d892303762ad467d8310924715142a182371a1e135c52d875919a2126c21384ef092e551c24689671246570c6aa492394b6551c3ac89670a8a150c11b8d0f09ae294c23b8c7f19a2126c277892299a311dc0cc868d0a2a14640e18cd1156a33ee3488d0698ff1a3403b80b90c224b8c14484cd010202543fa880b2a2a33ec09e81bf1e81296ea568d0e9247135c0de873718fe2a34b398a5b124601ea561cebb1c262b0c15387fe9a1f1d640c74cd783b614640f047598312335c0e381b5046e07340cc87589a0f1edca4e4cf3a5ea0b7a66bc189030e08dc66b8cf3039229b2679c237068d335e11b818903725a241a34cd1a25a4eb4a1a45ed8bda474a536c5ed204a29b488847938f261d543e94cc38d1a00043e84cb78cd24e6a62ac083234918163028c54836742047fd81b31c292dd66ee8b751fc1324e81d90291ec641bc833825319ad315673594e91b7530b626692e3051233eca8a8481018e30b25bfd1ed2a2244ca576cebf29d2385255accb71e71167655a8f3b1c2a45b47e4913323da12cc2ce8cf28e8b014416e874506212b869668ab59f9238547fd91f51d7e0cfc8f64aa7aef6166252dc0530062338c20484fe94a71c44ab8495faa1a131492782208b83257c8f38e1108fe4722006c00d1ffe093c80d405d80ba43b48a283f5206d03be2e080ee93c34afc9638a3692d35dfc24084832299257e4af8dff08fa38224afc4810906470210ec21d01251ede334849b2a8e08b414f433381b60cca3ccc2f705ea01ea381c16f02f615f22b2c13b1e25132695896d8891f520c67f92d087cb1c843cb420180a2080407343a3968e15ac5a940ef96fe2de201fc03f2c1203ba183d5cb0c110afe4f2828925c606ce6608b74807f000401f80ef03660afc1839743283a111434693c50f3213c429094f1041e) (ReplayFast.packedGroup 6 0x2a441e5917890df0f248bc483da8e60fba261c4c300f5208e4118c54904309f4018478d89b21c0e2c085628d43546cc7a45f78e0e510228ec78d0d4214743e785f68a3b1a8428e85f78e06466a28ec51d1322208435087cd0e7217dc5ce8b670e4219545c3867b0d7a1bfc1a48b10906f50dc3c545f7932215ac5b287030bed147628e86a08bef1a348249191028624148c586b10d5643fc8cc83f504aa116c9868541123a22ac3ee88bb11ae17da28ec78304fe15e4824919123361a3423b87cd0e7224148c586b10bd21472410cba917c61c845de84d11726064c0ad84671162616a381c57d0e064bba3e0c7df0ab51e362bc91948d431e34ab986a08f1b20843c68b4316aa2d4c5788b470e42134490d478da08e1a845e291970f9e1e345d48b21177a2f8c39084d10f2e227c56c980524011e363e0883717562c8c26883050dfe1e34488890b2eee492c5eb967110922b6a41bc3cb22ee4654911857d03ae07647cb98191d29208635091bd0f9e20845a18b5516a62bc41d187210dfe564c5a586510d7a19d433e8b4d10922aca410c82117522c845f187210f2e51cc56c482190422c8c4c89593179e235c48598052496605a410c3cb2446056c0c947c196222e7451a8bbe8d431f348de451d8d4214721b4c36927b51ede31886390d711d06044849a8e6709541268247210d1aa6340991e8d1f025c241847d18291816afd8b788bf7025c20a96ac8b8f04b41f3836c8113034c044459f94d22a3c54382c115110e8e1d18b348a6f2d3c1e58bdc8a3b1aa432344ef9f663f2c2da8f7289d3113c22a91ba899b09ec230868519e512ee25c89c5267d12e625c81a303423a7225ccf9f034a38f21e1ce43055e3dca1d4cfb9034646b21b7c09708aa112469b436990c22144ad2435f825a08cc1b643318cea6442168c2fd05fe01ea163c3cb079e296210ec685041f02aca3841bb878e62fa0aad4250ca232944894119a5be21c43c6406180c2490403085890b161a342a187d3269a61d207bc68d29e1024e9b282c680c30f0c030408d85a653ec641406f809a2ab2030c68d0a861f4c1b4806100de145c07b808d009a352c99293cb05a21ee40138025099215fa046c06106d201bc07b843b0a32150c2a2800b263e1a343e98503012606246b6820f0312018421d85150a2e14642a1854506d21a34a94958b02aa02342e5934d10e9024e21d800b263e1a343e98abf012621bc83b8eb51ff23ef44d080831042153425d40938876024a07bc5190a861514030800b263e03dc06881d90e8103de0cc85150a32150c2a2806100164c7c34687d30a0603dc0c481871ada0dbc01981ed023211dc10740f78aee066428a85170a32150c2a2806100164c7c34687d301ee06ec0c58ab527d204542668d110faa3e3a0ddc68d0a861f4c2a2806100164c7c1498d6d041e13cc27894312e2206ea107cf191ad2133408a40f783321a343e9809301aa062c48c958b02aa52742e8934c8127326c0c7406f80161a342a187d30a8a0da403082e901ee10ec648806f276a4c3ca0e82930c72223c1dc941b01262bec5398c0d0a3a4d3410785c7197e47ba037c5430d1a1f4c03780610a861514005931f06d201548f684cd22d901be03080f70876150c2a2800b263e1a343e984d706d24f0c0f2805522da078c52784e900dd078e1bf8a6881ef150cc2785430a8a0184005931f0d1a1f4c1b480f7043a05b402a8c6f030e06246b681e31e3213348f641e3830e07240f1421d80c20cc40c581990d1a150c3e98545043a147c399888f293a0a4c049934c843b1514030833101aa24640c5854300164c7c26b8a8d166e33840968537043a62e45f243318d1a150c3e9854500c20d7c3d68e4904c206ee02a818f09e2380cb878b6316e62dc4539867119c903de2a2836900c203dc0b6849b09de109c637868d0a8611dc3e983690376146c966833083770da42cf40f78a8a135c2a1836900c21a341d480d503162464c42849b2a8e562c21397110bf6013472481bb04c2181437280f7040612e2302c5cd180517ee34685430fa60da42fd851b0a3e2b822fdc3692a8e259c24d842709de167e24b84d7151a35521d4c68d0a861f4c2a2805506be03443d68e491232493c2cf8733075217322cfc96d23f10b46168923489d34ed41e282cf0402147c28e89b7259a1bd45ca8c5f172510ee0ab92c283c704b40f1436fa0ee4fec30243698d1a53c40304347a0f23f040d08eb8866719349648c528663066457642998dba0dba146c28d053206a40d58e42853339440d68f48851b3a8c7d281a71fd50a26202844908750466414882b10264dac14482d30232390a144cd8311da366211bc87f087508b65bf8e4f1b2108261de834a823320a4415881326d6540c08c406180c208dc2a1868d127e61d2100d8f921010556a94958b0c22182412f85d2811b145428b8545249e2a4c2e888b30b9615fc31b852102f205d4100820c80df0ee41f740618a8601bc28c814d02aa50ac28f8513009e1a341168209030e03b40c480610ac2139c31c80b3271e4c6a030c0610d1a0234308860900ee097c2e9862b0c764f24199408d8e222cb427f98fb0306167c04683328413150c037851902aa08b4104942b046e018434682892dae5b3c03b860f0c2250748fe8b2d07de2b0c899428980160d6c0c78d5b06d2))) (q (ReplayFast.packedGroup 6 0xd1416581d30dde0d0cb1a42cb808a23840f0d64103a701140c5848c808b12340879635012e1054b56848d0c16490427e8335091a0784149858b0b1a150c22380450ec61d7cb1d836f08ca1a3c0878af9052616242c589bb16d22dac5b28b7116ce337c46b87230eea1344165891103a630e4682831f199111960c48097195634f468185eb183232340a0847f01e5078619a99350c5a639c19a848d09fa054c2a186e10c6a1b643d6876903124c8c0378c9708ca354c21281e1301615e23d6c4fd066a12340a987ad1aa61a3c4dd8cde8dcf025c22484511a5d0cd604b84152d5a123419a86b7812e105431e96512d5601a466f460b83124c8a19ac62d0c6a182c35b8097082a124c27e83350ec633b460f868f0b12162c3b98b6c866b18b431a860b0d6e025c20a84930dc2162436c876915ce354c19a868f0dce2dda305c58b09fa18d42c4862d0ebe1ae430586ed84ca32d2373c0972716332a022c0450596312a19ac097082a1b8437686e70b121b64131833510d101160258045186936d693e957d06da1cd4c114db38b6a278a6d3c45b2e01369608a8a030bb2281a6d1c06d29b5368612f83729b3f075cba14d9d8e6e23b4291927c9b371a0c6c846a795220f2c537469f8d3e1a9a6cccce309f50d9e1f78367297d2de65bc90c694f729ec0d2819f1ca1365e192829b0bd24ad4110408b8116191a637cc6f06e136567508fa320b5364e36e95db2d1d364635d95430d71363e26c94448d531aa435c4d8b80c200fa6c4c73706e5358614d98890541343e6b08d0e99b33364b3945958b2a2f226c3c24f04ae42d26c2c1d70bd908f611e84429b0732944314d8189222cdc6dd4d7f8c664e426bec44d08a646fa3e5c2570f95110e2e2844296fb43f41f8913a8acb2df40a0856496fb40d409e8ee48a7714ec5be84be9ac30ab46b04d79a19243cc1578e929603051409e8f1c8f271e4c5804d7799f263d26afc6d50db614c25bfd2ed079621fa28dc51b27412c066af8b7f02723b0a307cb010b8a183a1b5d55706d5151e2a3807a9ad301240228e749ac30ac473a4d1ba482346a6a2c27d09c134c622b85c89a3f1d8c94e4d1b84fe199c19285e90c8d344626c84fa9a1f574473f42a98cd20aa23dec5750f7a48ec3e94d098e320dfc18283cb2b4e544a683c06d00d60e449954c918de2133c21b8723113a4ab4648432f8e0e504a093c127065d33ee1ea8983317d0af62ea82bc8d67195c35946018c021db2553c64b154d1e6e268879a916313444584cf3805e111a5fcc7230e3a2fe215ed24f057933ae33b88fd886e224446884ab11fa06ba65fc437122632fc4884cd78e0e338cad64cd591824b3a5f5d4951a2d0af615e8bea846b08d4300976299a71bdc39e4c7fa3fa31fca464c15913e493460a42abb2960f2c1558c9b920e4a5c64d4cd1823e503c10b85b8999b218c0dd4cc58fba5092661c7050ecd330692583c72f9661e211dc6890476174a2dcc6690b7105562c18154841f1a241074cbf91a222746484cb98df6568264fc71130c9326e851978499235f240d74587840a3242269c58709a623da649c4370f21324608f8bb485770f1c15d439d87aa0e72372c6e50ed51896312855a87c31f7c48a948a82fb05f41f0990d13f6351263fc111295131bebaf837687670f741898d3107661cac9b8484d8c9e21321d0c305074118963bd8624899b0f9c17c821d0999318e20a886e989f1e0426c938c985f1bfc9ab448f9a62123a616c30b06ed22c623388b098371a1417c9748982b0f2caf187a6981b235c5e74c07885a5602602c8d7169507860f0835503b92fbe525917c945f2fbc824439da93e489c1ce49b787661bbc5174211936e084482c4befa27a0fdc87f4be5a65631fa5e2c0bb05c92dfe3c98d5f1dc52de6124825321812cde24880bb1cd50ece38395ad06260eca580d66525e90ece67f83b295fb01d42654afb800a0a6c19c839095db4e2413d95d895c328fc67c4ac38102020c6b94ab58c6218e435b4967850e259a556c70709ed26de10889b6952f5014935964e95271cac47645db861649ca109c5db005210fa108c21304223d1a546c64d28b91d3e3ad874f0de529f619296f094f73f5c73581ab20b929b602580451cc1220681e88812055299e3a5875702965b024d1c9a32205296e35887ce8427067c0cd8fa08407084c10149c599c6510401844b98972271482b4a598ca25ffa527c6510dfa5e2a4f2c25729ed26de7ea81a91ebd1bae36f86eb06e1268626884672b7922ae6d288ab1b71257e06f98c8927f19a42f492fd09320a0413e9394923348fc110475388da13123a3c7530e8e1bca482c4d9126d23fe11f836c91db1c54aca48bb862a0dca455c5b51b6121d638c88ff0e7d21c637c873e907b2c042ec8afc8a3b13f428e479b8cde49242ad4181830233aa28ec51d107a199c3cd47d1879629c23cdc79b0f3a1f4241ed8d30a3b147468c851d317a20f428e88710f1a55fc0ad887490ff14f45ee487590ea29bcc1e8a9090eb21d45aa8bdd16460f24617487587a260f45a78af10dfe317a438c7cf16a62f8c5ed83cb32322474912943f151e2d4c590904d27b6056c0cd81912e863e6a41ec51d1a3220f2437c707281920f641e98bd0a3920f628e858109ce009c41e8c4f016e21bc5aa8b3d14de0f64559486f90de) (q (ReplayFast.packedGroup 6 0x87692285b70612187438c821d17262c1c1829948843b187438c830909ae16dc39c85730aee19ec3d0891f123a230491287dd0f9a214c2a7827b0be20be423086850baa21d439e83790a7208742e3812d07ce5d64296860d2cc61bac9c445f18e721f343d0891d0fba489448f88c10cf61c6428181990d7a2ef45908bdb025a119c60a83cb242263dc2f88c2707ce3e9235ec39311721af429b8b1d0c36494a2a7c77b15b22aac56694eb060a046430d86150a9e0e7a429c7a1123a1f7448f88c10e321e5c590921311ae2be4a078b188f0f2dc45ed86cb8c9e5e0a30ec3090b6e15cc2bb861d172919861028ca28853135c388842d0cc2500428a84291246126423786e48c3b2f8c5918305177e119c26b873903321f34096837f0c3a03e43ea8f8f0d96244448588512496328c1028fc503762b6c13d8a210e724dec51d8669179e0a7c16082f92e962f5a365c46911ae2dcc5298bce8c3b0dfc182884f064e2b6c429885107ce2244488904f1172184c5988bdc86131ce42bb8503033204b43d687cd19020c7418445b78e7215dc28181990dee1bec9228b21025a1eb43e6838599020c26647810f18cd08ae0a083f707964be448e8a47244a247c460892111224a4c233889f307a19ec3c4861d03da20a441687fd1076215c2db84a70946590cc5681bb25561e1c3658309049208ac1c28437086a16d44d6873c8b6f05040f6882f110620b442b882910761ff41fb83cb25f224745239225124223244688891252660f433d861d17ee12acb2198ad03764aac32686cb0612092411584c10b6e178c1c24bf782820fdc22584c10c9a5e745f5825707092fae37b87193041209e1eb8c69148e242c48e9228904b0c2c37342c3a44a1f7473c81ba8117508c04541b188ce19fc050932904e60f4c0b1840b104a218c4328e9f01924a4c448882709aa0b0ca3094490362091c225813518c92f66394870709ae154a5d9c68127025df435a48db8b06179c46d4b9189a2483a574d33903ae5072113c2af044e2014641400788ae112c228912f224a446c003820c95cf058cc1e4a9da40605d4b5b882185022082549c13901be542a53dcd7f05c1299eba1818c941f19742c648f98cae23e2506c3cb131518a62c286790c5123e6137858885b74cdc16d88f8937f034c9e449bd82c64952022c0451b391a7e022869e81170114045451b808a146a4d9c04519ad1d3e022874e933f01145334993808a2a4a3a3c0450e8d23b602288ec92e30114ae34741808a1d024b0c0452d810a5e022829690bf011442f470d808a1c324a2c04522c1246e0228d4691f3011496b4295808a0a52434c04515d11f6e022899e8f5b01144b8479d808a25123cac0453219022602280888de70114a8d4439808a10e2377c04518011bb602296a28dcf011450646e5808a3552370c04528dd1b6602294668d6f011498346af808a498a350c0452d991a3e02298128c8f011448d4527808a149a31fc0452e5d0b6602282d88c7b0114b8440f5808a03d231ac0452d5d149602285248c5b011493f460b808a520a2fdc04528d917de0228c748beb0114ad645eb808a55a2106c0450419178602294a68b1f011447c40e9808a03a22c6c04524cd162e022926e8b1301143234553808a1bca27ec09b094d136e0228a0e892717541bc9904891b2fdc21b8bb288cb0c2c1b944419a4a5cda1b7cbd91dcd024e91a804501a2024a1afc0450d410d161b294bf07dd0d0e02296ba866b1b74372431f808a1d6c4cf42cb878a29ea164c67d19f508de3c085e0846b1abc5f5420f85ee083a114c4db0bed08761f3835e83c30be410e4097826e025a031c67300c503c637180f082ff1a2411a41678ad64b0498a86bf08c61b2499d855282431cac3ca40a98276258204bc2490709018e1e3929a808b0114afa848c808b01142c5806300a2014c6d18097153a281a04bc5fb0152018c0908069012e105431e81e12ca21a3a054c063008a0b2c054850315d5048602280631b4601a404b84150c7a3544b288166815301146d1805306de013c11480510086025c01d8c7919b634cc6a88135049610142da82370fb5018e04b84152d5a018c246810f2c6a1adc2464063866a018c347834280c70cd427e8045012e163c2c6848d024258240548caf0592041c018807d183a120c04a87f510ee018c6ae8d572c7657bc28c8cf106de580c5c8817e80c7025c0318135083a31f42028cbd1a6d02a602284fd024216242c585f50c1202a44c94121891a025c20a858b0b1e163418f96231a7e041c018807d183a048420284411a6d0c7e02285f50dda0c7a19ac097082a5ab419a83452c76354a1a2c48d196a58746764335812e13f424683351aa211542c7858d1a7a041c018807d1a9e57bc6998405024230621a1c045022a16242c58b690bb22daa19ac0450b12162c2fa960d19d90c7e02294da8597315c0228da300a60144027858b1aa2336c6998c451b65078602285890b16270c4df85d91379059e0268053012e105424980451b4634fc620847d02ce26ca0e9c0d91a39011604b84150c7a18fc31681e1008a074c24c963b0541011631681d30f3a01120f0c63d03c2025c20a82cb00d25942165c62d31ce01160f08045012e1054249848d030a4c8c1d681e100a61b9c02680971a6630f469e8c19080a4f720f0c1e10596) (ReplayFast.packedGroup 6 0x1dc03c8cdd218206640de81b5036e3a141208ddc837b01dc03c8cdd21823f84881818b1e1637740409133000e3e0c0e181c51d0a444405d86bc8357001c7c180e301be1a8c7f0400791863c2c01b814919ee46dc2958e85035606f4691958501720d548968ddd21e204f4898836506c21d445bc87f5000e1fa20d5d1b71d0a06ac0df91328357026c88888c31e160524ac2912d1bba288c7f080e1035644c4240833d29d244cc2a693ad0a52256a511c1872205281614d83250bd22bb2461c18b220522a6b7a8e8491470adc86083590bd9227e03a81ec91071fd4b15485780ea592a3bed12d1fc2140c28291251bba0204a02911b222a100e201843e8d47061478545bd8b7a1d421bac4f108463c2a19ec6cf01021204a728094825f44c46ee814300ea030c0f6882b06ea446c097961b1fc104be19e812f1f050dd62299680867b050c03a8ddd018607b4416935b06ea449419e850328090cf60a180751bba030c0f6882b26d620a4409935d0679148e8998ddd0a4644bc0a180752262030c0f6882b26d620a440981cb2df607447c18e85222201fcb4e8a23223618b62818505280a4492291d12f028601d489880c303da20ac9b5912d0ea23a141adc1cf22650d0e0e89132824b3c2c3ea80759bba0d0c0cc81e700ea1df4aa88f8322665bec8968125010e227c0238a9b0a26148c0a89131090247fc121862d226a547c454810f07220d6c39c8b75225d148e29191308c5b092c1a990c08a4701d47c18f0b01be37740f3955122661df4b7d912d2dee20343fb8bba868701d47c1913303ce55440cc877d27522a6c0c48f0b01be5bec8968125010e227c02398c918922de2092c4570896114406ed12f224a446c057c515280901d6899819910ae44bc03a85030a5244940578fe1025e3c2c01b87e7089a012c28985c9033201d429180dd19ee0d0c8788b7904ae3b5c89a9661024a18b21a1c0750a46066467b814b0fb60d641a887152182092c89a874f2d4d04be0f381890d4502be42b912f00ea14a4892844d0096148c28181990a2633dc0cf911106aa02bc0978f0b068613d488d803b0b921f9e0618ddc825f44bc2269656815f0d945bc40758332079cba18075225a02bcb7d818e815f215c897850103325d0c06e812f02963c2c2958e85017a0694888836516f202ba280c453089a446c4519124815f43c401b81990a2602a698e880d01524d8203ac1992e860374097814b10ae44bc2898457015e00a403a852b1d0a0694888836516f2140203ac075016102be0cc80dd025e01d40579111033e06947f097071d0902be42b912f08ae032c0cc80dd025e052cba18f0b006e01d4027851306ca43045bc80490fce1fa442087f5015e3a14280c0cb1e1600dc3f487f525e23772057c0af010e3774b158fe0815f02bc01882a70a0103760768fe1033a3a140728f0b01ba009442b912f033202c405b80d3225a115c44185031011220e479858090af06642898857110644cc88896892cbe14647f0802d004a0d940ce90c116f23a1402480b1087e37740699125225a112c07984812261227e05c80b09107215c1aa911090af067c7f096892265144e67b8143028204d409d912f21e23e0c785974306ba0d4427985130aa51a8e9d483551345023e13f83b9242e05ec0b797210afe485c1dc8787011e466a298c1250e6e1514298408f84fe0ee4b90817702f6197492286a30f9a16344d9802f011d155e53b8a85150e155c5474853940a38fa3c3c8530f0e0ee4aaa816f1a32466cbfb857e90a70ee43c3827f118607fcbfb9245277e1e0c3e787cd14b60bfc35687070e56126c1068d768fe7502c8ff478784fe0ee469d94d88e7b032cbe246eb8d161ee2370c4810fe51af60d68c2b2d09187677b89608be322e4489890b122e4a4c92587e118c1178e50e838307f510d621a85e32965171e1e283c70f721a2c52e450f8a1e00fa2dbc7290dc1151e92581630792428c90744e184e63ec436086c5186e33320aac017043a15cc2bb815509c262042a383cb09ae0154a238b1d248a2f6c96587a68a8f0f2cc8c891d0a8e0f2c0058b19148e16a69228bcc8a8f045492285468a9f002c58345478796646448e87dd31021f3c2a388b90a8e192c0cc8b9308ce0f2cc8c89250fc2247c42889211192002c2f78771164217541bc8c15060a28dc1fd832702ca0bc4b2545478dfa1c040058b2089c315dc2b9821d002e05545dc8bb50796646448e87dd248a2ef41c7c6fd1171055608a870502aa2ee41e59919123a0e3c5888a4724862ef21c7c00b177105560aa800b141634e20aac39302aa2e3c29b8b1d248a2f6c96592f882ab055492287cf079604543829919124224744648a47172617bc06d85d50f0d055608a8705248a2c840b38af901b70154055c42d2801005e92285770a9e2c8c2b9821d177e2e54510811517c61bfc00b937b0852135c02a870728022f3c29684152512194405588491f622b6a055c7cf25e6229a00bcbe3172a286c5108a1f022a005c3e78bdd057619c456d85ef0ee217541c6838f19f212a46ac8799015612b406d4017977e2e541c984e130362b6c00b81550caa2f3cac98b7289c32e545df846714420f9c42481e1314a4d2c5eb82390466026c05686770a8e13842968431251212ac2d4888d198a2f3a2a7c21d213a0452184d7b717ad)))) (q (q (ReplayFast.packedGroup 6 0x390c1908e291d32062c0c48e6b09225a84728407580ea025c18e804f1c86014c75785051d6e140c1bc802115d61ce439589d7012a3a9c278870f24c901d60278e4300a63abc2828eb70a0601ac03a4097809e390c0298eaf0a0a3adc281806b012e01d603a854a812f013c72180531d5e141475b850300d63ad42a580531d5e013c028837906da390c75f8e7b049204dc39c872b012e0dcc42c830b124e033204aceb5009e01441bc836d1c86014c7578ebf1cf6092409b803b012a025c42c80cd956e39ac05ec1c513d5025675a804f06f201441b98313133a0c2c1b683c500a63abc202803b08960c0c0288e7b0492013c721813700da14ac74c80951ce6016c1498591019a35cc3f2847f27f1025674c804f1c86014c75785070a12014473d8249026e310c2958321064638a430b818b185e3aec45f8e6a80eb013c1bc80510e560dcc36e876900d2131c0298eaf009e390c2828eb700d6140c2a5873900a239ec034847700ea3a4409b8249012a3a9c22484051842107443d884110b6025c18e80bd2b26132a05ec0511cf632ec739834112520bac2d992a3000d0256035854b0e72014473d804f1c8613c42168e290846203c42d8097063a0c8465d8e7280fb0c040034079a946046a03ac5030a0a3adc00ac7650a95001e03e801500ea40a404a800700f25564067814f03e502566ee8f0b00ea40a4003807900fa3f84aac80cf002a33dcb679131225e548c40680890fee5b6c896407da26601d481481ab1bba44c403a902925523a140c28f0b00ea40a40038f83026603f42de880d225a1fdc06b96dd05a501e603a9029000e3e0c03c912f027206ac04a8f0b226604bc898807d1fc24aa46ee8153017901f603a9029000e3e0c03c912f027206ac04a8f0b01fa201c40e812f0a0644cc00a857b0a9a05a462a807d115104be04a8f0b00ea40a403c912f000e2a4c7c1409580ea40a400a814f025e02520a9c0752052035c0038f830a061414892940524d65942097c075205206147f08079225e001c7c184ad0efa4de203cc0792261049699c8444817b44b42de8e8480f301d48148157002a01e404ad585225901e688184ad00ea40a40038f83002a061c7f08ddd01021b3c240809514ee1fd424d880b06e901d603c912f017a3f8403a91332d123e0c16a80bd1fc201e489781e719ee06244d193a909e613ac31a40f382a64fdc1b08438817b1f9c03c912f002a144c03a80bd01e63a14041913109e2446c0f6882b080e3772079c0f3225a0054289807522621b846ee40f3802a33dc04440bd9e16038442b407980f204bc78540798fce02f403c89a2817b01d405e835501e502f69d38079825e3c2c03c81151bba030c03a80bd01e75acc7c140bd9bba030c01a9133002a144c03a89392c964a1c0708fe10a0226b42e1850307024d8c87840799bba030c03c81e7025e063a03cc53900ea005467b81891e165acc7c1952b14521c1c30e4015837a40a400a80790a463f8203cc0bd1d0a03cc89680d3037a40a46ee807926d65b7449540f380f24dac00a912f01e63e0c0de9029033204947f08a550c5a4de2092c015036901e640a81bd205203cc7c180bd1d0a06641038240802b03cc7c180bd1d0a01e40cc8125225a00540a981591e1658cc87881bd2052204c41487e701e63e0c05e8e85037a40a41f985a1222207347f0412581e63e0c0928f0b01be06f481480cb0332592a092c1bd2052032c0798f83026a02f47429133039e13c444f882b26d62952079c0f3017b02f47f08343017a3f840928f83039644ca092c0bd1fc206f48148125134506d60de8523205102f60de902903b60c447c1815b0136077405e819907d606d410340bd837a0c447c190290a0602f4b504311867a076e188815b013606f488888a303b50c460de9029191606644008817040e3e0c3fe8829101602f41ad83c50bda0c440de9029033233dc37689a5225d0d6e0cc81bd2052322c4008817040e3e0c888833d83ae44ca103c135299906f60cc80071f0606f440088172c66230c78541bd833244cc0e181c5222206f48608e85056e320c6ee41bd80a201e46ac41b5902a207c2bc854d18a9037622185c519e501e60de8f8301ba3f840cc8079030a0b5203cc07906f203747f09029275204960c4812481bb01e41bc80dd1f06001c0da40dd80f2081c23b80dd20520cf49b5892b1bb90cf603c80e303320cf206ec0e30332037419ec815195903769b58ddd05a60372188d68b1e15081e6ee8079040e40a40a08077033244c426386e12259081e10380dd81ba3a12103c079000e3e0c09b81ab048601dc0cc8ddd195a2f1440a881926d626c426382d3095e44b20dec00700f20de40dacd85226503ce1888e8481bb070c8994079a1e206d4814807700f23374860804904d644d46ee81bd040e44cc0eb81d11f063f84079845b08aa113c06e40f3848601dc43980f32dba44b2103d029026a0d547c141bd836a40a46ee8263211e01dc03c8cdd218207dc1218199222206f474282071f060c460ea9132840f0664121807700f233741358263211e43040fb81b52052377488881bd1d0a030c89a8135040e44bcb2d8819299a09061ad8fe0840f04d40888ddd018609ac89a807700f23374860826304860c448478039009213c4103911a837b030c860807f2d0a200441f9562836b) (q (ReplayFast.packedGroup 6 0xcc43d587b30efe0e06995806b00da0e4451f88ec86f70144026868505cd0dd63d98d0686d70c14164435b80d601a4026804f033207cc0e64343a48a28621a0c65f31e615e219ec32314710cee2768634866f362439b86f118210cc64e78331066e2f2c029804d13ea281c5fe89df086e49840478ead01422dec4ae4337a48a0cc45e580531432281c5ef89df086e0cdc8eb89bb26be12c419d8114866f2f2c503804d00a6013c4298467086e3ab419b95bf116a234448185d5067a493c501433d9796281c4818591322e369419dc7c514150cde0ad81a7011e0facae14331a48a273c1988a19066e28843c493bd137624743ee87cf0f9a564c46b8a02866f277c9228a150f990cc64fa96a902e2197a194c38b08c90c8e02980510d0252f2116c04d009e017c55f822d0f8a42fa03ec68d00d201b415382ed00f90c862b8941f09be1e042a187070d8e254c1af90df10dd0c461bf86f70e3a291c43689010bc60fe41fd98f72422032422d97d285d717649f3837918b50b5637d86f900162c9a152c6690b120a046a2429d91e25fb213bc5d7154d0916050990711de0906338845f0962129a105d3210ad60f82100c8631242533a0eec46703b9078e0ad983c83bb058c2a383c91216241c45c88650d861f020edc52f1abe135cc509400839b414c6b7869a83971c042cb41bd87924f6a0dac25304ae1a520d5d05d06763faa097c3c925d903fe26c85f681d7150c01f40cd81fe1e2a04bc571007d023e922893b025e2a1c0478d3914d1023e0478a6f01d62a4404b8a5d07aa2a3c18280cd10cd025e0758a91012e2a3c0478a6f035629dc32a81b5150e1bf43538d0d0f162a24488884924e2230408a85d50e3263dcb8c887114d20c0c1bc810f18b506d654781ab14ee195404b80eb152206d408a81bd10922a220dec71f0b0a023c537994b185e0a7453441b594ee19540478a6f0dee1c64bec8331151106ae0758a91012e24ec0978a870e22047c927842d319609942ea8a7f1512394c54194010a8a130c24d412f81d62a3c0478a6f32562a42075c097151e03ac0d5812f01d62a1c37e8651011e29bc3418a5d078e06d453485f709b22a1445b8a7e836b160c0478a6f127659c44318a7f194a2a1454e852683572a3c04b80eb150e19440478a6f14ee06ac52e83c731161bf43bf85f70f5a13645419347150906ae547809701d604be1f486a5022a1f1c17c827b0b3e0ef4c2c40eb811e29bc398877f12761c446a481150dee04bc53481e3060a03aca7580cd078a0f1c2e38a5d0356484c53b41aba49e10b435686ab0e820daa075c91112162144460924b2b4a59c41028a5d01d65f642ea97a1151104be49d8d38819b1bfc0478a6f1276186c32a8651073229dc543886110a228ea04bca8f011e29bc545800b14d2193449d94ed1226242c44888c92416492cb388a5d019a04bc04b81ab324e2a420d5c77f0d1623cc5bd85fb0fa615ec237846b0e0e135c372409795162a3c326808f14de002c53494ed12262244464890b2416492c066812f150a59c404b8a77084a06d40d586a6836b29dca7689170fc2242c925891110a2244c444808f14de0c1404b864d127224d4c47839b0c4209dc13a8165036a06f41fc83fd06660dec1be991c837b0bc417781bd064e0ca41be87e526d6496c3eb93590832082a0ded64b275e0fea0dac97f090e12a20d5ca5d151e2a2ca768913112222249a381ab2b222dea0d5c4630ce212c425387ff287104be0478a6f24065aa453b8a7f324e1e44bc18a91086217542b888b3150610dc54440cd9516002c534808f14de2a3ca76890b249659c452e8913119234b418280970c9a056c366940304de18841e286a7265e1dfc39888f316f61a2c54487d300021c1c4a286690cc62a1c2ab8c632acd023e92283b9011e2a2c066922c811f04bc49d827f0772023cc2c415388c61e6a097c93b069103365478097078a03341ef8a90819b60845f58721022a136c54140978dfe002c534409592320e4203cc5250a6901d60278e431d3201e403a8e6b012a38a40c48e51157e081c56180e32f5d025603a80791d32013c04b8abf19620e944ce407580ea3a4403492590332025203cc079019a046e0cc89ea819b01e404ace99009e390c0c587d51c5101e674c80751d22014c75780511cf6013c721852b1cd604d404a8491012e38a419b81891ae639440668207006a01e440c8e73048a4c7204bc04f0faa390a04ac04f1c8639ac09a83931d3201ac034806d03322afc1008cb103d604040c4855d1c5200dc03a8e9100a63abc0288e7b009e390c035806d188e14ac1ab834d0c6a23b41c887390e9e1d747608eb7049614141524079806a32ec2c8804f1c8604d40298eaf00a239ec29580791d4e169c2788ec11d6e092c28298ba80f3014c75780cd006a14ac202842110861f9420f84831d7501d60278e4300ea025404b80791c510336224844d1d4e13c475b4097821e025403a8051009e39ec1248e43026e0de40298eaf00d601a4036897906da1cdc26b853319b213c47538ebb089235cc2c980c5166e445c0034095863a008404a8e7300ea01440278e7b0492390c09b80531d5e14ac6b98035012e38a408d88191d320a4c00380c5237230c42248ec10e1e3a9a04bc0971cd6062c74c40979d32025473983790526574a04ac075009e) (ReplayFast.packedGroup 6 0x2f42ea85b52f0e258a042c66f0eee239c4729215241602140fc9919264e08bc1e5883f04f102f6198802300a601349668a0b00fa01d402882e905ba02f40a287ff0653014c02693a31c190ace0b783b283a3273c19881d10566014c0268075028a4b3405e80cc85670cc401181d100a6013403a80cd0566023c03e83ed12b90c3e0298051009e478c86e850509dd0ace1f58940840f1cc41ef840683a30f140e88207147e17dc6834207878a1c9420341d183a225741e3899c83a30f143bf89fb199e1a2c13d858880470cc401181d1040e0acc4ec83cf12aa27ec66786b707962652159c731270d09b60878f24840f008c19891af03a2081c79280532352112c026807501821a341368897097d09b602796e11f49081e0118331235e014c8d4844b009a01d4060804f1f4a0744346826d040e468427891b10a0a04e429d426d818212f444a936b05a637da103c47d2365074601183310456013403a8053019a0adc60d895c819b46bc24f91a8813f15ac4de404380a2013c19440238662008c02194ef13a9010e0218023019a0cc404f98090566251a066c33129de295a011c0430662013403a806b00d201b40e88023040e2762011c1d100460cc40268075078a1a0c39286b3139e08ac13682b3127a194437e830f273e0de447983c500a2013c497837306060332187c051009a0ba41578a7b125d0ace035806903e60512136cc1b009a01d446592a683a30cc4c048023008627641f383310456013402992cd038a4ff467a81d100ea013c4b982b304da3eccb2c8ff284db014c4e08a410cee013403a8051093e128418787e3141247ba115c04d00ea014c02890d7093e436a103c94b0142306c4b9402380862884198802300da2f2c6cd89cf00d6014c02692cd0aea4b0c103402380da0cc45e58d9b00d6008c47192c3139e081e0478145809a014c9fe8075009e0e9c0d0849f1f65008e1988023262e2f2c03689dd0935008e5e586830efe1dd400e802308ea05144f389c716ca276c4f186f708be195423489132f2209bc32e8588828b26ec00e802308ea27d43418bcb0efe4d7c9a3932113a628e436086fd116a19dc62c88f91459010e19894ef0085027e19894ee80870d04198804d00ea0f1403689cf25f2248448e88d1013e0514103804314620c8c306826d1479010e1e2806d008608ac191860c84571f7402980510b9e235c512404391a20cc4026807500a60144021804f00da16cc30684ef026e09b4496822b061e476c0608df50fea0cc4026807500a6476c06092b91c0d0c3e24f85b521b508ae11594b284db1764475822b893e47ba103c341013e0f1497c891d0fba293446b8a2c828b0f1497c89250fc2247c460867b028a293419e8a2d0dfa19440268075078a014c028804f00da16cc38f860d0d7613bc174991107fe269c0d083dd128505161e28719028a1bdc43a85d50d760ba4605414580a60144518887127ce17542e78a3c813f0f1497c891f11820d04198809f149a081c0a286fb131e014c0268075061e2934ad18a3d078a0d5cbb9804f04da394c29c87a913d1081e1bc837f27ae263a04fc3312b460d0404f8a390dee05141bc837f27ae261a0a2c67b009a01d4035805310ea0c3c2ea86bb130a4c7a04fc3c525f224943f083410662013403a8053028a027c1878c1b12d602844a1806b00da0e441e283dd134e219c1fc865505d25e4c4e1409f86820cc404f8c1b12d5027e198804d00a64b3403a80a1128607149fe81d1013e1c7c33d83c5040e5c3443386ff134e5ccc58f4207928619544e1942d13ee0f7411589a6828b0f1497c891f118224841a08331009a01d4035805300da306c0a285d5130a0e44187820706fe2532187d165093e4572103c04d00ea027c0508053009e01442ea84ef0bca0f1421a92cd008604dc1bf8931124e07141ee931d27fa267440c8207307905161988c1b086a1bdc38f858511a219ec02680750e7e394ca598cd3061e0de49ea8145093e14e41a18051009e0cdc4ac43438662013403a8043056631643f98e0c86830cc4029804d06824b344e7434186620d04a778a1886831e7c1bd433186620d0c3c2835b0f9e1f341a0837b87aa0dec1d2d8f30cbd0dee02989c1142a197c0e896d908ba0f143ba8a21140e26ec4ef89cf0b0a19d49938655086e331c490891d242a224425582b307ce25721a0c3430f0a0d6c3e687cf06620e941f0834106f628821a0c3ad142a0d021bdc06b00d207cc02989c10eea15ccc798a071376277c4e785850cea4c9c32a845f086e248448e92150b76224413784ab06f60acc4ae43e186620d0c1ad87850f9a0f841ea440786264dc21f0c34306b61e143e787cd074a01ac03481f300a627041f0840713a21c7c33a896f256e2652203c053009a25241e583cf00a24adcc52895087c30cc4035806906860d6c1d281f30ae615343c287cf0f9a06e402989c100a201340278a4113da276421b894921aa3ebc75591d51fe20adc06088230ca50f5650a8578874b28841d2808f30fe056c0b7983d13390e960cc865e86b70cc43d983a50aea0e0450589cf011e0d6c258942d13750e063d587b30efe1f141c043a586620e941ea8a150af50f561d2833106861ecc3e2857726561d5c3d589f51796281c4ef858500d2013c39184d114161934abb8ae10c162604617899c874b))) (q (ReplayFast.packedGroup 6 0x51491544efa8024a2496244e789be56bc29985730fb50b9e344823f23fa106c173843d015a09e226ec7292f7d13569c691fd08364c62265c51f0e56152a264c0cb08b237d49dc448984821ffc24444c3b1ee4fac909417db14a0d2c25f416f82de05f225fc2f904f6618a142c2f904f60f9cc31834b314905ce3ca8c85050a524c34283db08de05ccc2e80308027004cb17431b89ba0c6c2a9423189422dec1188b430f0a23cc3bf84770ae22cf45a383a309ae12fc08a80550f8a2d3c26186ff095d130e9c1891311122e9c20a8aac897f2d0c32a86f7270656dc48886c9118212fc90887ad15e112fe37b93831226222432a95b709aa1b445a198d910121eb4578837f0b3912f69af8b468463082c1188b46895f002c57844a98dee0452118c231094349145a9423189b217dc59e823130822d0a118c45f046219543ba868b022a2bc438e83e92426244c48888c131ee17549388b4d092319dcbc8826f11f908c632a868b06421c945a18b3d04622bc437f878b1226224447987c5169e21345e98790846313643bf8992840708c4101448f87de06cc82e44878daa48c223fc2790419074613e9724805300a401281d088fb19cc13988da88eb0f241fd4465829e4b0a07ac0e901ea0632227c193032a053cac24443a4e21d8447f443587a21f42216c14925850966002829b04b20db2214c30b0e2a5d0cb76896088470fbc6da44218e6e23b215cc1492b0909c6a289461014212d4138965d0571107e75a94a5118e4f6478f42fb840a0d2c17d973c883b058c18294552b7d106e096979a88331bfc32a970c882304d4452811c880f115c22d91d887ff10ac01843e380d617ea152c1851a21007600e82a487c3007421443dd803a33421eac01d0f0d0f0e00e8a9c8783007441041d3803a074a1dfc01d12f90eee00e8d98876700744d94235803a08d21d6c01d136d060600e8180874f0074c4143a5803a27121cec01d0a390e0600e893e85a30074168437b803a1e621bac01d09910d6e00e848e8207007408140e7803a039a1abc01d0b710d2600e83488687007451d4041803a01021a0c01d29410cf600e890e866f00746b34225803a0892198c01d1ab10ca600e86e48633007418c4323803a3532187c01d1a910aae00e890884f3007469a426d803a34e211bc01d09cd08be00e8d18845b007411b422b803a28aa103c01d1a2d07e600e8d0083a3007420d4145803a33fa08dc01d19f9040600e841080fb007467c407b803a338203ac01d11c101b600e8cee80d700746744069803a338a029c01d24ed00c600e803080a3007403d404f8faa3cba011d5b1209d00863418588803f192cc60401da48a286400f801d242e267200fc0230042013c503807d003e260418286ff0e3e6522027c06900a60402010c01f1a0e0f14010898100fa291c48e804da91e0452010c01f1a0e008c00e807d0f3e1f34010804d07ba2672026d2171265010e38c9718803f2864011801d00fa1e7c02187cd0042007c38c8114804301ac026804f0332561455f401f80da008403e804d0f3e010c3e680750616007c028804f02360dcc1bc899d022a023c1f394d112ba0fe41fd839d078602fcb2c411b80da0c2c1ab91de80db008403e804d0f3e010c3e6831d003a013c1468fa52f4a09b2010c07d003e0f2c4ce401fae66007600e801f00d601a41de810f032e07cc0b7899c803f007c00e807d0f3e008c035806900da132c2639335072226740bd816f0776603cac2857f0d6228ba00fc01d0236007c4ce8023004209fc1dc93bf29b24a34927401f875a05ec4ce401d82b601f4011806907960074922801f27b64a9449292e7140e0c8c265401f82b601f4c1e898e803b00740f1807c803b0ef41df839302b601f40298051003e00740e8810f03f2060c0cb8145036e4abc4f441f9804601a4a0f84c683a3081ca8e414583a20f2cc1e89f9028a27520e8c997134226520a2c8b13139046e0a281d1023601f43cf857f02b601f40bd8933079660f44a381f9254a2494a47991913fd081e03580692d8507460358069033207cc0cc815b00fa1e7c029804d009e07440bd84b9078a0fbc8fe807d133a281cc1e92e71432247491293db077e26020e8c11b0332521c03e411b809a013c0e88347023607420fcc66727b60f0449841d1811e05160b7899d02e2056c03e9245028a60f44fc41458556286203ec07d144104064e084ca80fb081c03e81011136008a080c7c30f8a04041c0984e820301a43e281010f86008c0a284c706ea507a0a2c06b00d207cc00f801d030608b4047410182020144027873107d630b2080c0230d6201ac0348051009e07cc398830b06e60ef4619819680871cac02140bdb1e627c203eca21009a01d4011806b00d2013c03680bd17fa1cbc26589cf270e238c04780a112ba0f8c0f9807c817b2f2c503804d00ea008c256806913be132c4e780bd0a722f8428589f50aea023c0508100817b014c4ef8bcb140e273c21b805121ae01a401184c7009a01d405e928d000e0abc080c8f312b902f65e58a07061e2f2c9278da5010b1c949f2407d82022afa011c1d11442273c04283310046074450580bd009a014c23b807d00ea4b34194857f0332023205ec1d1074a02164dd89cf0662008c505864f00fa013403a805300a208ac22f84b11a86476c0428bf32f06) (q (ReplayFast.packedGroup 6 0x3c7cd854d020a0cfc6f8410580ae031c74c80e5093e15ec2bc9185038a0492063c149001e3e6c0948fe501c612b40728057232e466c0e184f11be2460c24d8e030102031c228967716ca1fc49b5881d020a05a42a6921f0849041602b8df1006a053c0078f9b008e044c08287e48293464c22b800f1f3604e40948fe500ae053c02391971be200d424080c72d921fd43f4810584860142025cd4b05ae012c00340e580ae06140078f9b1fca038c0a481052306140c02b814f037e066407241bfa326114c00796171f350526082918300ae465c8cd8515230a06147f28df10102120c28f84052d390416278919b232604142818057001e3e6c04781b91fca309c9bc845b089a463c1989341233a46142ff92888253061402b410580ae0414086c1851fc904160cc8057029e003c7cd80e5834e5b5474c4057a09a37c4061919b232e03948c98193020a023c0e78056820b41348cd800f1f3604d468a81a304d245f4b7d8c29231e001c22b83f7227e04148c184f50675041624080c318d65a0444a82ef098103966f8919709e2460c24184eb09e64134061919b001e3e6c09a819301ca07b4047882b039e4dac1698e9881cb003c7cd904d1a2a068c134917d1852001c1fb8635227d0386a02918280af003c7cd904d026a3a64134807f2c25003e007919a8097091c866400f9a2a012c0df8149001e015cb2f85190a96132c2f589d680af012c0df80571be2031c15c918e80af37c40258149037e015c8c280598a7e00b4a794057801e016402b80e11fc9016602b8fe50102003c89f804b0292094c12b824f2206467402c8207231d03868c98035227e32a44414057801e44fc02581bf19125a240c285030a522c048c28df1092a3a6405d82b9232e464c8c784810a3a04a2007c359219a0d548be80571d32003c7f291ab1be102a6a6a9102801f015c74c852b009606fc68a87db0e2a05246449689030a14a41ac91931e4237c48c290cd027e1134007824304960e443ad919c801f02ec4b287eb1076003cab14057809606fc02b95b9004a5bd202cd0c52305015e0258495037e34543ed8715029206541bd97d515f5012e072904d1a2a012c8c2805711f60d547f2917d0152016474c80e102761bb479040e1820a0adc28940a9a09a039402b88fb1fca0a541aa917d0a46464c0a181ed10521ff40548e9901065a1428940a983aa299a02bc04b230a03948268523227e050407091930a1604340ea940504265d0c8c1918f1be202a402b8c6a821b012c8c280e12326142c82680e50a4614ac0548d9f17dd0386826913f0282012c8c280e5029a5a247f280591d3204141538445087e00b4aad89af25de2ba4c0d917c80b3075402c965e8097413402596891fca149489f80e1033206740cf965f1d3245f4012810d028f0fdc00340e180965a247f281471e42038482685232c95149602596891fca051c79080e1209a148c292414781ca34546cf917d0dda292a025c0e5209a464c0a1804b028e5d0c6cf966d03aa45f47f28e99020a0adc86683591495012e8c9844d209a012c07285231e4202a447d8fe501c21496b258295833e0d548be40a99e4202a48c9424fa27e093c14a40a9a09a00dc89f8143015244fc12490cd06ca2fba14ac295213110163fa8877296903960cb8519232614a48c28503209a148c68a852501ca37c409687db09ea460c8cb8405090621e2292c0351be1148e0618df081cb44fc28c91930a524614226804b209a050c28185230b92051c0728d150492095c12790cd233a4264b3088688a47075c5f7450b8a1653ca284c3f1000d04de09881370266014489f8f2104c6142214ad13f1a2a09241298257219a440c14a919c8a3f345406380bb231e3a64044c1c30111142684c825d219a09ac8ce8075000e00e412181851fca37c406293590fea20d4a8b918309ea14247cd84f11b4e464a284cd150a11147624f99311d31144e1ac90cc852b62cc63b82948a17113422991850812460a284c4ed0de5096e346950c819309540648c6c80f7096c03d45078e9a3b7a1bdc7070fb61dc2199c4d7180501161c58044859f19bc3388b9a8137491417c809b06662db42838b1d059e0dec13686fd17910b3e19982f90a0e2c741de9245098a1f3c167450785f20ccc5b69299171e026c54692450dfe53ac485920b06f62f7429b92f886f75f943de8ba5268e2ee2199c2e905f2026c546833316c619c4283891311920dec34b4507a9da12de0058af886f72a345b1979d0baa4fa4259867125322cd44da89b9033209ec96d8b6b0ee617744c28663022a60dc39587052dfe53ac1028911122e21443f08ca30a260de45bf876d2fca00fa199c2e905f24a6404d8a8d248a066419989c9139a0dec489890b122e232445787e10a0e4fa425b850b0a2614245bf451387f20ff40a081b50b85142e337887f0a135f943de8b8326422e1a283c6990d2e1754336927117190deea76854e86670bd4174867109622fcc19988e70ad61f74a76800b162205c41bd83310216063a04dd24505f213141748b7117b661245c98bf311ca222c04d8bdb16e21f3cbf28ba90f2210c421b91fd17a9026e174924505f22f6c5f988e511160664153850701360902167d2990332463c17c82a716fe45f41678e990ffe37c2283ce0d0ffe3ad2280c73507bf0c5c2a9414587be) (ReplayFast.packedGroup 6 0x147639885f72f521dfc34183bd0cba1c5408784d90db2063228cc38b28bd0a06083873107d65d0c0c5829b015214542f4877f05021444b3d4515862a5eaa140c21726fa0a041e0871100d210aca9284f681bb0c5406e4211918e4f641084513860a1dd448f891d11ee1f74c62450ba94a3a1a284c67b32365d320b9c72b1e560cdc265416f82de05ca282c239117513d60bb922e89df360c0dd412782d6041c09342698d1609a2273d0fb07ea41121f9c26100b50bee44082fb07e60fdc87944d5870e2cd2265c07d13ad04fe09d813f20a906ce0b884ba81c7038c0d944c19452045225dc6e7062e0c541ba449f99624f645f3449584f21b9a1ebc30507ae0e6a23dc12d01fa13ba23cd72b1699115e26c8d1103120c8a228c3c92521103eb068da10c190d4e1a98191081e174a226c14d0a32105a225c3cb303910a64b4976b229d080e101902a884b07a41be83fa883705b4056c0ad12cd105ea449743031d097e35d85c504be5bf46c8802f0b7d101e1de800e880b056c94144038772003a1d0c3d702c60e821dfc71d09a2188cc9e40198d16518c00c43a9a27a1ecc89b438784622aca1a6c26d15290cd60b18b911216413c30d8334867f343c6bc42a1831e506c24d846f08d60a8219dc3c917221344c01890b31a10cd630c8e9e80471934011431b8c761d64b23829e861b19cc3388aa485f7220489b83f521c50b9e39385d0802b056400a42e58012541216cc7612d4d06864188fb9075206846148eb085af1bbc21442d392424afa165d73507a90b1e1e89918828b1f4c99c41338166506a084c70712e21cac3a3876c81f704cc07d40e18212051416380e107390426b9a80d72b0a496408441458e620c3438a8783028a154a163c7830f59074e3e68cb082130424a1d40e1861a043c93981d301c10b161c3838900a103ee023803701f50ae619b86ba83570b2c0d542878316003a07ec0fd083647f41418287062e349a150c2790c790a6626b85e0852b1a3457e4269850e246c16c82e284a7507c6c741b38366299453a424f8756365a124c27b054218bc50240e184fe0384c2c97f70f9e003a113c4550b25084e383855309d61db2101d7e1208907ce8c3873b231900863bf8020839f197415141c9839a12040dfcd6b1b1a06846d640cd819a3a8a0d4c7c9001d069e39084d1282a242c3c786130c324fca0cdc7251985064621f85d282fb118420b84be82d301dc06b80d50d51055e38a86350bb505266be91c70892477204fc65508c6027a09bca131bae25ea094c78109cd045e2c882fa82271dec906410db00e05f206dc71101b50416123822681fb0f9c17340f386161352014c3bd00510076374801c81cb072407940e387a20b1a070c7831a35037e226840681bb09f410140cf8f060c6a065c4d70a61031e3918cbe81831dec65c40bb8976017a057c6e3192102a60a88afa81131524028408389ae03c2032c6d50531015e2a1877f17b21f14352834d0669012e4b89618801f003c02585232099012e007804b01763a62025d93100ae0652007c04b001e3e6c02b84791e41012e0419193001e3e6c02b8f2101be04cc02385030a0a461407e880d00965914070404b801e3e6c02b8f2101be04cc07e8811115a020c8c98505230a466c2818d1500ca150439c804b209a1f54044913f3072094c1249103219a49ac06e860f058a1a7a044c1990112467412a80a88113003c7cd80571e42037c09983bf231e4d9c063404b801e3e6c02b8f2101be592c0f3800f1f360664134819b03463f948be804b27b1020e8cd8089231e003c7cd80571e42037c0998083015e030463980c79d3237c42de9196818302bc041800f019606649ec8268815f003c7cd80571e423f9406080af209903067f280830196003c7cd81a703523a649e7917c8107015c790800f1f36030482680831fca02be0cd87d4810702bc04180c1209a003c7cd81cf018e032a041c0c10105032e02b8f21001e1f547cd40c181825b9474c80571e42003c7cd94b11be1031e0d1804b22f902be0608089231e003c7cd80571e42037c09980470fd6112c2289185015e460a060c089231e032c8268089231e02e406096cf03863a62044c08900ae0644ac38157001e3e6c02b8f21033250bc063917d038a466a063c19901ae055c028807d001e3e6c02b8f21227e5e9423d82610a1102268cd808901ae20e2044d6fb0107003c7cd80571e4209a43ea405780ae043402b8083231e035c0a78089033207ca044c0570112003c7cd80e30106463c06b8137022d022602b881526d602248c984f12306465c6f88081019e5a72044c0c701123a62067c51f23350226041918f00ae3454044919a818f031c05dc0bb1be1031e0078f9b1032015c041918f01ae053c0639103040e4674b2d909904c20142063c00f1f3604e440180570106463c06b814f2b3e433497a919d08b609544d88df08107039402b81291fca020c05c80cf1d3237c40639193020a127c8c294052306044c40a936b2cf1044e0948fe50106015c0678e99018e464c0078f9b0272069ca664105801e3e6c09c82e4818f04a47f280570106033c5618df11d3212b4072800f1f3613c48c18e032aca127c88a84032309020e8cd9197018e3a6406081291fca020c0a4800f1f3613c48c181051be25a74a718c54820b031c74c81291fca))))) (q (q (q (ReplayFast.packedGroup 6 0x39743ce8095049e541c82c409580220c7419c80fb1dbd020e17d8757014a1d8c3b0838b05f60a6c002901f20b609546d6803500223284127835920260d7c02480831dbe063409f87f901c601fc72e408382960d648098dad09da020c0c980950332071c0fa81051cb911360cb81c981520bea05dc199089a072405d45ff8caa3304ca344578e0e115a2f8c68d0e5a47b22f5c8f3047e5c542214177860a0dfc9ed83fb2d160c9a078d49307b64f7c0c4817701e208e41dd432bb1ee48441bf85d508b60fec1fc96cb03d6095410287eb0655179648b8925245117861e585ce8bb3056c25d45c1878e60a227acaf90ad62c4217fc2ff30b10ece18985c109ea085c1d945c9aafe0c2c63d86ef0dce152a16bc78118f60b5a271c1d10bed0076271806b003907460e8810f0b9201a22e8c7070be90dde36a86dd06ed173e523891d299e4cc491445c184fe198c151401980320c92278d07d321246ca275d10b034a3a0a24ac7570fb511e631986310c5e49c434f975888571c64488891f282e413a214c3bd03810fc6b9188f315650db606a952e866f1db4052876685731a3431c8b3d05726034190c32132a90ae65a1846d25da11c422e82b915660e1c0708b3b119e11e215cc47308e212543a9846d25da023c23982a7016e0284caa8eb4850f5034215822a84b30ee40e0423d8e0a180cc7a412b82ee0eca06bc729025a1c24185838b258a3624959823c805b1464c784025805a00940958be480f701ec14391f104b213c406b849b0ebe03540c58a7d0e5a00fc5b6425980f60a1c8f8876309e2035406b895708520fc412c80d705721f140f8858085731cb43d9818b248d096603d84f101ae170203dc14f00f6152a048caf906fe045203dc18b012213c40838089050e1d8c15c803f0f8a4d0403d85cf2242096203dc14f0122062c03d836d224e00643a142b9850e1d8c044818b01220ae4890825900f60db215cc2870e5a062ca39809103160a1c15c876322f213ac0c28563020e0e0419b8b7c85730ae439643378b720f3c1964091831602442e882b9829e0b420e0d8f1001d0246b6783eb2d9e053c2e881b7038213c427583370c6e18ec31c85210d02024426384450572104cc7887490ec61a742f04337829e13c42e885d92a4a5944b4c83370c8211bc23598cd0e921d8c2f0c2790425176615c98f1066e5bc22e8d6cf038a003c39687b13001173e24d85c116d9132e39584ca85730ae42a545c98d420652220c6711a5a23242cc86932f3a081425682e902650ede0968fc484ef2b0413b42ab876e0aaa015c02700561102052c0a50ec655fa0a2d245028906a692281a8859f491416744dda48a137216ad24505a9171e92298a6891b491424645bfa48a1ef215ed245057916f6922936c8b774914c2443a3a48a0e8a196d245065916e69228990867b491419e45b7a48a613a2d7d245325d16ae922972c8b4f4914c1645a1a48a29ca2cfd24517f516769228a628b1b49145d84573a48a4a522aed2450f91155e9228ace8a9f49145584549a48a2b2a2a2d245168114fe9228b848a7749145844535a48a2e62299d24516bd14c69228bda8a5f49145de4529a48a285a292d2451425148e9228b448a3f491457b451da48a26aa262d245178511969228b48884749145cf440fa48a2f021cfd24516410e369228bd4871349145f14353a48a2b9216dd24516e10b169228b92854b491456c4281a48a2e5a117d24516c1087e9228b9a843749145c44215a48a2cca0e9d245161d05a69228b1682af49145954137a48a2c0a097d245164d04a69228b588203491455e8b3d172617c45c740e3818a4dda052c0a50eae1d8c68881890975037e18a8236814b1d8c43780a50eae1d8c0a88d10814b1d5c3b18d110e96163c26c8129020208bc07187810eae1d8c3b080e924c20d7c190940502ae056c0bc818502d2563c2b087b30f5e029418a80e6814b49141a780a506060de439c84c5011e0e34715812f016e0a9cbaa826f09aa0e7c430924b10a221ac1e4813707f245d439980de825f13140e6812f32a105a608087610b5e12520abd2032db25a5c31885aa8253491407187ce81bf037c9b0814302723d42080c761097605e4094968f0202364a094c74b0b1d0406215827881c712ec3b1875702f20a943a587570f8a1d8c1ce85b702524d0c13c40e188e211cc24a40d387de1a1413d95a88053491410f85190cba00a41de80d30bb61f34a1f816924b1034e069863b077a50fc0a792c330b1034e92283bd0052085428c865d0616034c3c1827f285203841d8858d0f9a04043db943f08ca055a069d245077a00a410a821f0a32197418587cd01a6038c2ed974308461d1417c84611836103c36f82db06cd038e92280d3005214643e683bd042a197418e833928e60fbc071821b1e4a34841ae8fa505025d24a6a864703a65e92140cfa51e4a4eac82e97a519622bccb7d91b484370c2c38a83ef01c65d7c6378d2101e21bca069c029077a086c1c4833905a2491410d83890e6a14643e6865d0e2a0c7435c93ab058a034c2c094731ab60fbc07189611f4a32c4bd28f2484371cd418585db2e8664e493e4029877a17dc10d87310efe1c5463d896124fa0ce40cb82150cba4b0c014806884371a0c2fb8731043e086c28c83bd18f61474ac292c314fa0a042ed83530c19) (q (ReplayFast.packedGroup 6 0x5dc23a83f9049a20340f5884b05e5004e5dc8ba5002602149308531036606a41de8b1d17ba28d45a740138152611c0588b5d0a6213643c0801317da321c46b8911118202fc597830b189e264c0878bf505d6045205fc53111ae242c9258a9f0792612c9ed8ae302b612ec9a4811505822fd2009ca9f0792292452285310eea02745c0865504da2cbc37f8305309653ac523940315c62444485886d1202056c0ae816110a2492c25d9349073204545fc827506fe178c2698013064d02c62988435016229c451a8a6b189e2a64686834c816314c4ba8891d0fba235c05f80b1240602740ad983d16ad02fe29884d90f021954909878b022a1bfc4c984bb03c62bd2058c5310fba235c59c8b77146a09b457f809d164902a60478569169e0f2405184d90bee2c7418285310dfe612ca018ad502b623cc25d9954814714c43288a8d1792027604e811f042e0d5c529409d820e047c10b806b180d021e221817f0246083c028402d805a101a042c3b90301020ea528210810339a472a8e1b1aca3964730813d006a2794b2e87f51a2500463f482e4801b004476f900514da0034a044075848e02fc15793e0802b005404087250dd61a9499c8083000e5254a788445010a0db403a808717062b1cbf480cd078e2d0a043c08f093e52240d540858d4a0054040803f1749020e00a86a501022e9400a80810e4a1bac1768ac680eb0344a97404f8626163a00ad339002a1a945e88081007e1c9419780150106020499c86a517a200fc1c6947700362c6a00ac08301021c943dc866b0d4a4ce400a8531058a00fc21b804f235202142ea8903119a234c95692dd112623a404380070d2a1a6430c864b096a12ac2d480a1056e1c1404790d70ed601d440d835920de14bc7d996592b7d021e31582ad0562435c18d8eae810b478c0cd806f8bae16a2027c081024900560409339088a01bc04186a5002a2e3c005809c802b0204392801500de021404387bb03321c1c3b3872301061dfc39c8437120646a48ee88d31142028c26786f10a1a04e402791dd0c7a05242a0935b105a06641358341066202e40f6906e814709ac3a78937069e054486b82ad056e001c7248eae810f1c9438387670f7218e4375945b0efe15d448296d9011e0c7c0c2849e810b1c94af8401580de020439287b90c72516c3528539007e2e3c21b939323c6134400a8bb91e5615d4aa58d7080df020c04087250f721a9499c85d5010e10dc22291a9010a275c01f877f0e4a1114315875d02b201bc86b834f0eb208342d890a70b2a46fa037c2ad056e001c0378eae810b1754042409d80362c1a043c5d5171e00fc2eb819b1715020e0408083007e1c9437587b90c5618e4152933915a62af40438903119a226421b88d311261e4455c866b0c9a4ab44748693095a02746038ad0813b1bf4bb39566810f17542eb819b15a1020e39286eb0d4a2b52040d45b0aee023c040945b0aee1c94375849f294a0a340c28a288103516c2bb877f06f501fe25083cb071101e611188d480b3235ca768b2880a707c403e40498b7a2acc1e7822e807b655400340058092014c2268005007a0bec6d5901d1ea23b74062800f0ec21d8c82584e704aa52e2029c44d000a012401e82fb0e5632746d5901d1ea200d4062800f0ec21d8c05287572096139c07482551b4e01643fa904900a64d6472d95071f9901661d5812b0759014e0d694d6800b01e40c6803d00924074007805932aa0bec0298dab029603b4a6b8e5b000a17a419281c7010e0e4450782d7030501e60e4805985f600f4024901d00a636ac02c94d71cb6071c0c94059809200f480e800f05f61d848258c9d0eae02943a58053133e0d641a8901100f2046c0c982ad20825e1c3fc85b505ba297a029c00f193a066402984952091014e0cc9049193a052c3ed8715000a0e42024c03d05f60fd4007943f009206640cf81a501023f6473f8757010e58640584049807a0fd4a1f800f05f6014c0a582d922020d6485c824b00923734061803500b21d8c273814308b6170a02cc2fb00a60d741a8803d07ea50fc007814b05b244041ac90b904963734061803519ce0e44131900303ee01fc041843909ce050cb2e90ff21ee075402c4083807a0fd46e6943f05f6014c1ac800f02960b6488090b904960e44131900303ee01fcb0c9707031901fe1fa90b9018639fc19f807f2ac620140514053a87e00f41fa8dcd0186003c17d8f77026a07b4414881301524404041875706ee586412e8053013902a616c8151013b58cc77e4083826a00f41fa8dcd018650fc0f6882f105a00d4673809d001e0bec2ea808309ce369cb2d824b211642e41a581fb0bd20c94124937d2bb65d7c1e08409012b1cd42e54083826a07b44148813105a011c3b1929d32aa090c24e85c329ee047422a90f70a06487487a408187ea339c0cc81a321fe1f6c7bb403d81060beca1f90f31a1637b40078035012a00141278d1f22ea050c01e874b0ec202943ab917b01ea095422d80e3010201fc7f18e932a0e45e201ec0051a3e45d414d8ded32aa5864054865d30b200f478d81fd1f2255842c880c922f61aac6b091732d8a45c2064c45b01910256024804721920d647c84083a03e417417d844d0ec2416c12a876320aa02946d680c5006a004465080050536020c7a980470272038c040807f1f9e) (ReplayFast.packedGroup 6 0x6dc2908499124657342e9870b03fe146ca0041b7840a1c1c20a8a4f0a9e0bb40038001036e06e42ea976305ce18dc5ec94048373192c2cd958d2ec906de02d968f0c0104f63838cb7327630ec2d684270c860f040348500825f03d40648707025e32dcc9d8c3b0b5a109c32183c100d20f7a097c0f500320f54064832f013a19a4102820905220c8409785210932126cb9c892308ba11bc23584ad04f22f6409e8193036e0fa416f41b7836e16acae78277155d06de32585832fda239c47287dd02260e3c28f40018002064a09ec7070ece001c6c582bf0af252fc75f90e1055e2aaa097c427082a0064148809d0412081407a83d501920cbc32587070cd2293c0ab812f0cda166c43e88e90d265d9425685ab285a54a4c4c849705be0b8413c820d0c7a0f9cb7a818f181e0eea07ac72b01910066064801901ab064c00740198e0e027439280eb0032089414d82a904c61db200cc0f501d608a4392877f07aa1c1c33480d5003204f40ca8d110db206dc0dc98ea827b035400c877f013a19a4083818507820a8c1a5826107e604f431e849b2996113a07ac0eb04521c943bf8707013a19a40cb80f507020f0415183f30c7a0ce607b849a865f027458c40c9813a2c64064832baa8a003a064c64b163e179c04e80c907aa19a4aa2832b27de166420a82050932126cb9c8cb708ba12b42b982e92e261a6447388e50fba482c3c5851f0a7611f42d588f30b3e616c10a432b8c96179c462887d241623a4488878b0a3e5d942d588f3141a0852107c27b23fa49c42e2820f272e5572021d87100860a92097c1570bae04ba192d951139656ec7a8432184ca34aa18fc7b3001d0c6e83b8eb51f7a3fe44118c8a836b19bcb8b83fd07f2278434b8141036a1cf2112c6691ac24e62035c4d92afe5aa4b6c878d0a2e0892013c19b130900961c38ab30d1e2cd200ec5fb004e15ec237846b00d6007413c8971004907461de81d0861f09448db848680870c1437f83cb0085078e1e181e285f30ef42e4423f847e0be48fe9271184610f40c086dd12360ca2070c78101c2077a180c5d904cd013e395804e85ff0eec034810707fe13da17ec68d322900f6346803c80270cac00940198d1a006211ec23d00250beeb65801285f311e400942f385fe004a069c0d3002500a6014801282031a34080417382e6004a0b7c16f0025097e12f80128043008400941cf839e004a0a2c68d028905f60be801280af015c00942eb8d1a1372172d86300250436086801285bb12fc0094285850a004a0aac68d02a90b665d9801285af327c00942d58d1a16fa168cd7f00250b36c2c8012857b1a3415e42b79066004a158c4cd00250ab654b801285572ad4009428d8d1a1d4a141c7b7002509ae34685ba84d3624400941e183c2004a12ece6f00250956168801284a75d24009424fa10a004a125d205002509263468988848f1f1c0094243867a004a117d9370025085e230801284230c3c00941fdb14a004a0fdc6af002507debec801283e3602400941edb00e004a0f1c5270025077e31f801283ab5a6c00941c9ade2004a0e3d593002506b6346949483571a3444741a98d1a4a120d2d3870025068e9a58012833f4c4c009419b8bf2004a0c9c68d0e5906362fe801283071f1400941818d5a004a0b0c6ab00250576342801282a31a0c009414b8d02004a0a4c65d0025050e32d8012827f195c009413d8d1a0c0209ac2f9002504ae3588012824b1a3430841238d1a182208dc2fd0025041635a80128107020c1ec40fb8dee1bfc58f40f187060df458f40ed83be365206bc54301ad03a637f8512813f0f2404f40e389ca094a013c283004d02ae38880aa81a30fa42f540cf89ea0e7a066c77f04d1032637b82d4804b1cdc01240c582f60aaa053c5551935028e6c08ea4809b011c4af4027804e6172009c013009a028c5ae872d0805028e0098569169d004e00980c51639004e05183050a621bfc00980a702c6509a062c10f077a003c9e89954809b029c009853107a2013496087a50d920312026c0a7009a004c29893c1166a02745ab8509167d0136026891d0fba14c400992c111ae0ee41a483d5001e2ddc1d99954809b0c4c05381990a6251f499383d128325d44026871709b61c1c2fa80cf15922ebc63880f0818b15aca4287df25c902fe38f8418814f02fc04780a7018715dc51985b6814f030c05381150a62028c5ee8b1d29d61c64485920b30b62e3a061c0bf09ae0c74053855d011e140c09683850841029e05f80a70a861c1ca0040a7817e029c3968770814f02fc04785430e0e1ca426b85030e5a17bc1358331025a4b1420490df09f60b3405c80a7065232cc2088c80814f05b40538a50817f023c2988013017e2db42b58ba509a24b943ef89150a62004c2b580a30f1d02fe0098ba509a2028c298809d1792160c37e80bf0efe2e3c2338569169e1cc406189131222242c65288af15aa156c345839717a208fc38585fa8187028c3c58530817f2e941658531013a2f2437e8bdd014614c429b8836816305ec3c6401380262ee4c1980b1064260ea058c0bf308e1bbc05840bf8dde14c453580bf153e030c26d8b2d022a2a543288a8119c9030e2988a71086a173a05fc5310dde29ac2b88b7b0ad2507c5308a710b8229e2058c53117ba2c744138b4e815359c41e4837f2b4a))) (q (ReplayFast.packedGroup 6 0xcc020808f008a0f2439280eb0e0e0cdc2ea858f060613642fb8315062e12ec437815b02f210541cd82ff074a218c2d08d2d073e072c2d440458ad21282019c0410ad201345bd80330462012c59a4033809a23cc5bd857b01a201141f4868b0ad21c943bf808f079214bc0b1801d0066168c135885f1fcd013604782c50a5e013417682a4809b15a4250840b054901162bd877f0bee01142878d2928ed012e3bf868b11e60fa400e40418006075402b857a806f006409b4033873e14bc16285a1006e00cc431959c806f01bc1c6403391921b2c1cf85a905b61c04220401189a20cd2006c0690bed0016c78954500071cc4001877f09b21c442a9800524c2084438884d906460c5c18a817905fe582408140058efe136400187110aa615c406f400382a2078c0a880ff002215d40028037031e05ec020877f0abe012c0ef814902ea05e42c5804d04fa10042b8940509b2153400685d5000500360a481510392041445994f9098e1ecca4480770e1a253a001c415011e0034001859d114e2b441e98b4a801b0524047815103920414a7c87b3291203b2001d405011e054438780510f660584001800d26c6169428381cd037e12e43c980f4801b000c3d9808f006659b4098800d04a2019c02d84eb07ee450a033cddf07ee373a019c32506e2141c0df84b900664c0405d800880a3023c129800729f25224b538add014501360a88011000a00dc0c7855f0aea05240ba81790b1610043bf804b0ae2023c0c189050e0e187413487653286051c0514041802205440028037031e157c3bf804100970a5c0cb40418022001427c857109b213fc38391f1098e00dc0c796891826157c02084130a9605641b883730f66097a020c22b029209f40104037802215d400284d9006e060c48287070876561c27f804b030e010201bc0110aea15c400280ff2a4a4c0427c80371352012c64483708097563cb6c4037800a00442b8952509b200dc90196d908e2511201bc187063e004600284d9283e4984b54931109ca00440c39445087617a2008c15101fe1efc0ea96a902ea139411b9261283e001426c8037288a10bcaad95c916f64f641b283552ab635d4bad8503029a07d40258c2501ba183412a80b9216e0044040926d009a019c3f488850fea4ae44558daf051236c2026c56501e245448189039201e01cc6d484830b6a2aea008c0110276050478a4011984a35d4008804d23e613a402890d51d5601d488f4051acba0fdc85e404da2ae459cb2e90c2802342dc61280111e2a013402885931e5101361fb8d7a802342dc6ba804d00220fdc6ec401180a200449d7405187ee1c4a026d151009a089c2c9844922b501366f18de92cba371a025c14d01ba014201bc15101fe1efc0ea819f262219143189261011e139411b84d930be5aa4002877f04f201ec01b804b03f2038a01bc36f006e0d1c98886450c62139401992810a2a5cec14f8333088e04ac0c087fb1ada1f6412b8093016e068422c8481009a358c36b40b7806e507c30284c9215620f2049cd6d0ff641cc6db8307187d01ee1f493d8800b01ec930810b011e024c0c480b7046e15c4b368004816f054403d80930312498408584d90efe02dc281980d2b6a15c4a8483c50c8a041c1aa80e506ca0d845bd97eb2ede0b34179863d27b2093c5b7812b1ad237ec1018d6d075207cc3e581411a624642083c4d90efe30242798a10816f136403d809303124984ba180b70ac2023c002c107064a305c002410789b201ec049818924c25d0c05b831f0ac102de930808f02a2157c3df81d517fe4f2461489bf189201dc155870b0c19024e930810700f605443bf96d92d520dd431884730ae25d0c04987b30241024e047805f016e024c62e4121ae86023c3bf8abf0c62024c089407b81fe053c0c2920324c25b64b5484710ae210bcba1807b10de4dcc961958513520a0c3d98370823763c48da4113a70a0a0a07ac48100132d442b680092dbe22f2044c3b904fe0b3408d80d904fe0bcc044811301b21d5c07a818305320e72089c78301b20604abc97bd021103d613f82f301b20524288818525f64964b67842d039e08f409040d984fe0ee4b908258819364b4047405b89022b5c5dd404185a20bccb67401980b6006420a83388033006402d82e907aa0cbc32580410baa229c28f8215079628dc4f088e90d7e21f42cb40418192016c02082f505ee022406c404180b603d406487070cd206b4089812f00020104a0d849b3132125c235847e8227006402d82e907aa0cbc2ea8235283611745628112825f032406cc01901ea1c1c0c987668033006402d828f05d203d41ea80c9065e1c1c334877f01d604bc0d680d9082a04f426b8a293202062407b82a0827b0c34325813d0d2a23a447388e5255a1f7442288d70a3e153c29d81d30372018cc8b8c9481b3126c9b984f901b2081c1d38212827b17542eb876d06c6055c5a68aaf06f20f1c9cf41138c96160c45386950a3e153c08988e4825f006402d80c901d61dfc14987070d1617ec237812f020e5d041f1412fae820eea02dc12f01ea0064197864b01920274334813d04f605fc344829f0442016c1028209005e08ec2e685d5036e1054527859b10fa23a40ff877f092e2a8410a41ff97b210fa0dbc92317b2064209ec12f01ea0064064832f0e0e0274334813d0412) (q (ReplayFast.packedGroup 6 0x1244426838c80b70fac8fd8b7b0cd60b14aa0845f0c9e128478782a5071a1dec1398585086e18a4bc692151126239446684a517e60abc0d7404581860012019c45f08c6086a007c2db0066003c5b9403380b601140018775000a2d9c08a80c30dee2d94268871d0066413c1d7861514b203641368b3509ea024418280c10da6175442a866105f500ce02d8045022a00140618b650e3a000c5b384d10dee2d8c3ba89131222242c46888c1115e494402f8a5916d2160cca087ed16d60c0cba2832d09c200ca02fc04500062d9c0028b6308ce030c5b28151121622bcadf815b2496244c39883eb0e220d6c59a805f157207dc13d8ceb16d5017e1e3885d04da2be202dc04500af060c0f88004808b00145b19261008a016c45c890b249615a459a800b00ae59c455c405b8ad22cd437f800b00af2a8c27a897712ea0aea022c0450dfe12da022d7e5007e2d941f6868b05aa19343ba88b912262d9c233849116d605148fe972b0e0e4d0a007c04500b6015c1dc92170112003a02dd2bb0089015e022879f009b064c2014045966a0f2c022404b8e0a137c3c08a110a860a1c25d4045966a0b6c3cf85cf008a10a457c404585b62cd42e7851915f101062d1826b235d00e626d80d88067036459a402f83860714171402b8efe1a2c2fd4029805e00aa012c46d0cd201b2011c0fb0f1500760e9843702ad006e0ae8135068a068a00ac3c9280d004e1858012800b00143bf87ad0616002c009c10f077a00a4c6e4005800a023c00983c90ef6005408a801b0a5e0e7c16285290a4a058cace830506fe1bec233836910c2219492588c10fbe21ac1df855b0d9211441fc922131ee178c0f5824d3175006e0098015022a001404783c901f60074523837f10da22341fc82e90036008c0b1940706d218643288655040a00e420e8025157206c45b140258266047c2568ad128922e2a011cb87159a23d42ff83b50ca2161c5b3401b811e005408a80130792001407d801d148e21b41bf83fb03d207ac1fc8901003605443bf802302c627bc4f988f307d22dec2bd850309ae08fc5db871b2479008e00a8115011e004c1e4800501f6007400d8369040a0b7200ec3c916222c1c4bd81630676029c2a38b0d0362033c4858aab11ae2dec1f08b18803700140098015011e551408a839300361becbf788f302020a940ee8acc8037006c1cf4005802600543bf8003000a03fc00e81e7004611b4a0f942d078619a42c4825b052a03dc3da83910bd9008e00a8005002603fc047801d022a000c0078d8b0792168c01291e5235e00cc8b2837f0e760fa41cf830d004500ce0f3808f06aa3b1c03d8f1e804b000c02597ef11e6350200ec003000a003c6c5808f07920454c1d801d0b46009483b804b04d60dfc523886d08e9009626c818703166404b6c84f90e22563a00ec46d240650b43348249030e062414a84170145004e00a80130006002c0018569057200143bf800f004a362c15382ed007a03dc91a82fd035a0a5c149942d1ada14ac98f8687056a06ac8b290af20ee47947758d8723de00e4a7e40138082005400e811502a21dfc04780d9167a2d1c01983e91566028400987ad0af62d0c1058b350286022c1de8e968027023c59e8ab30cfe0f145a3899b0dee2bc41bf8045169602741d18b35075e19546288911122e56dc0af885111821f843648013143a0fea022caf106fe0f1459e8b4708ce0112019c0d90e6204540a8877f034a169c2bd84d70f5a2bc401982a7047e13545a683e105822d2a019c11501b21dfc39885a70af61eb4578837f09ae069459e808f168e119c0a88ab3079a19fc050803303ce05240458e87009a2d2c388885f0de6017a026c37f008b235c160939f0fc6244c5a682e904de34b408b82e48083005406c84a08067023c05083cd054e0c741bf8033008226a4b0c80b51cb90106285902c8067023c05082a71a5200cc74694a5206d00ce4d49619254100762b484a1022a55142b484af0c9a413c48888c10dee15a41bf97a3169a4ce41e283f080372c440ee8b06802b00540228033008219342b4808f009a53b448989172526224446487e1003a0f3417688f500365fb4c7781e9167a26641388b46803b15a43bf805715660e1c34588f307d22dec00e8b3480af0134a76890b24961dfc047959d00ae2b3434588f307d22dec00e988d16cd015e02694ed1216492c04783c924a6189c310959d1226224437f860700a30ba45668b8709fa290a026c5690efe023c0268aab0d1623cc1f48b7b003a2c4426a809f15f101363268af1053a006464c4015808a00cc0208569002a2bc4025864d011e0f2414e8aab07d22decc20868f012e168c22b9172809712b4a168c98802b010401994ed1216492c48988c90dfe15a4326808f002a012c256942d009a0ad2025c5692fda1a5c01286210095005602885d50dfe15a4326808f05d20bb434880250792501c0ad8057002a0a34b6c4015811e15a417680250792193437f940702b60ba4a7689170fc2005402d803f012e101202dc08f07921c9419b86db00b615c43d9876f083e0de40ce83fa80b7056c2b14015802a24348b980a5007e63d4abc870500ca159c10480b280af23cc1f48b7b0d1e290c05280970b460c3cc7a405180361bfc2b4864d011e0094026c3c90bb2501a025c3c924a5011600580408067) (ReplayFast.packedGroup 6 0x3dc02c8189053e2444260820510a256945aa403b8c9a1e3c485807116a900ce019864d0ad20f541dc80d904fe611c0078bbf0ad6118c3c7890b115e0c4c1d8815b0ab2133c2e84033800e023c1ea800f0ad20ee49ef8659048a087a018c66f2e2e607c1fd86930dea0de42ea82ea805712cc0324007800e0b14024800b000e066401f85250a520e7c1c4838d0e3e014418283cb2b4e03543cb886b11ca0a940da802b1e1e00c49aa402b80c200f401540318c3e189c18283cb13060e62015d545000e00ec22e925d0066003c20d802b0cd2027424c83e7084e09e4020816b0062037411c812525d649c415e804c8083001c01d845d24ba00cc007941b00160064020961929210106003845d24ba00cc007841b2a8a19a424c842704f20274959972b057a048c0208ffd23ee0dfc2a884c48083551400382bd22de0274091403baa8a4a641f3803f000e00ecc79807f008100ee01f8007008e09ac2d1803b0af217c2023d545009200fc00382bd013a048c023804d8af247e2023c049000e0af4aa2809d024611dc0cc82a71c2e02347608669007e135c296840d049100f6383872908f500ee01f81930092001c16784d7001e09ac327803b0bde1754349812d11ca289c905888b0862128c1409327043d00ee01f80490326001c13585a323ca135cc198503033204b42968fbd2512026c0238139023a471401e88190076114c17882ef26390126029804d007e012402d8193000e11dcc79857900c617c402f91f5033204c40f790810ade4142031c29500bf0f9c107405b8b46001c135819304f6026c02f85f1008201b42bc405381fa01360038049054900fe01f8049000e23cc152403f8092030c01f80070ad2016caa28229054a106c0334049809a030c026800b000e0a2c02882a7009219cc1c480530f4d01360058007009a018c0288389078e16342e38053923a4894b3880530a75018e02680070ad200fc25080070ad2016c005873107d6018c08a97ef0031018e0058019078e09cc11482ed0ce6002cb3895992eea0de4378831526e65ef413c93d30e1e06a42d6404d809a0144005800700c614ec29f83e5043d018e0268051078e002c003838925f2014e1e38273124224744649225320e494c0434051800e4aec250404d8e6a002c003856900b600fc34383eb028a08a40c88223094209cc1e38063108e4894929839e800f002c03d88b91226232402886710c9a001c026809100ea317a026c8b91216482c95d93272496482cc938b4c800f01ec45c8911122623240288671009a001c3268bbf0102014c3038bf30d2a12b400782cb0cd2027424d84973132109c049975704f202545ad8bf117d21384383872b17b22b7c2a98bad07ce02ba04ac5d717ad024e026807b11720144338864d1226232434a860717e6003c1658669095a126c21395293132125c2ea8091012a09e4a028bd9022a2b6cbf78b5480a7014403d8007009a2efc45c89130c9a0bb4029856b001e027456d8bcf0882175c184409184f64b6a029c2ed00a6003c1658007009a2efc028807b1172242c4579251032603545d58b5500c205540ed8111076d014e003804d177e014403d88b908ce244c44888890ce219340cc84b100a502060268b2280f7014403d804d00161bfc04080878032003a040c789164501ee37f8051009a001c0cc8bbf001612a403d82b315dd01ee37e86ff00162c4c36286bf0dea19c4326886707961e8cad392bf0c4e221c47280190cc6248400788910962122203bc6ff00162c1203ad2bb089501be1e5839a80a30144026806e80e74aec559406f81aa0ee459e405180162c1ca7683051216492c0dd8abd009a09ec1f394ed1226232437f864d172a19bc1e5932f25d22e32026c0070eea15a4005804d170e2c1c59e86ff29da0c14488890b249606ec55e83ed2fca2e0c2689777171a23cc0438144809b002c2b480070c9a19c4026806f1226242c02888c92496003c5888b47060a06ec566868b07da5f94015827b173a11749978ceb176d01bea768b1080a312c422f8671122622444648bf3320e0142026c00b009a53b4629838f0ad60cbc007404d922601bc026800e80df2324448888908ce19c432681990962641c2b5805389161ffc253404d818615a43268053168613840268ac680a7002c48980190dfe242c45788d108ce1934adf815b013a01bc02983eb022a05144b6989f08822f1a029c09d007e19a446488d10ce219340298ad10fc6645c220826f15a617541b140538e0e1cc43bf864d2fda58c425685d50542014c3b6406f805602b42358066809b00ac235846f00cd001e0058007005f15a40264007b1e64984003800f096260cc15a853d193228d45c14007a4c2064cc79800705da0ba40c981712d525b642d186450c7201b48d783f5303600bc83b406d82e215340ec81d7038a0c6a003c64d000e01b430386970dfe239c4728af116464894c94406db1e6026c5624067afca00fc345877f131a602c13c806902125512032c4670865017e1e2975880b700143988045001e0fac135805b0aea15cc16284a11e1e017c152827311ba0e34343884d10c6002cb38839e80bf14bc78784d1001e00cc2d1826b0e6200fc345805f116a156c005839f060a019437a87070e2204542d4871d0b061fba032c6651e1e0e3422288dd086e0e548d1405f8c9e)))) (q (q (ReplayFast.packedGroup 6 0x1ce4002800d0726606c00f802110ce146432a8651001e173c0e38b1880432b1c56681a7261a0cb448e81c70fba235c568401f9e1e0a94390879700410036001800716aa0e245d58bbf0a322c8c37f8305172a4d1c00781c7179e0a142c1865109de2b6a002c115000a001c047800d003e14bc78784a10742008628c839e803f0034047801f173a2d1cba88a35123a2c443ee88d704da2ed200fcae716865d4400cc1a7123a0e8c3ee81c718090036001808f07122efc5d58b550792027c5c8800f1216071c60640058006023c08a870709ae015426d8519000a2d541c48bbf16460c14ace86ff10c621849528d2d10a2245c234800f015613eca008bcf01f21054328859709260c9a002c08f09b6002c00280330a5d002e58893c115e1001604784db001600140e388270745001604784db000a4f045a585091679002e04784db000a4f0408c8b3c800b17845a340038002000c02b81148007001401a800100061dfc00686f70e62002c00f85f70616133c00c8021005e2e1c8278031018e2b340798bb68043007c01a800d0dee4d1c0104019803e514c00080350a0600340018019004300ac007401f806a003437b801f00424d1c007809d0002003437b8739006a007c0109347001e1c7428180d915e22d2c15682c111ae2d344888cd5116500860008003000e2d1a00fc00d0002066401a8003005227bc4f98b1106220f1c566801f176a0b041238bb6803f00040018b8702a200d4281800b0e62003409f8711003e09ec0118bb70042003c22e921319d6244a014c035001a1bdc9a3800f013a00a4000800d0dee066401a9347001e002c58c89fd14020c441e3810d15a100a601a84d10016003437b87750e3a160c32888d7185e244c4888b0711a2227447b84e132820c0c5558c7f163500361628037021e0ef4014800d02da065201bc001000614bc01a84670e72036425084d103321c741cf86fb06fe0c143128165001600dc152884f2b32237cbf84037806a0004001852f09a21de438e824703fa01e41c64035808a00dc00080031e1e2e7458685f7099e00ac007856b006900de0228037000e2d0a01bc045006e1bec1bf800500162e0c01c8ac7008a00dc00080030efe052409a81df048e03345d180230e360b0400792d91742130c2ea82d6807300040018b9d076a0f1c45b85ff040a1944007811f174100de0228f0e805700040a181510efe00aa01ad48b252e4b92018c00102a21dfc2ff800f02860742017c00102a21dfc324802b877a138a011c98d088a106c0738069024d007e0cd824b280a0ada00cc4bd1685002e1f58004800f09fc00083b905e603640a492bb062648bc04481730486132a000c02f001600640008007011e008c1e88c5f0bca1b1437f80fb254a2bc42ec806e8033002c0008007011e008c1e8801f18be1bfc00c401f80460004003808f07a2317c0118007011e0004007816707a219bc36186bf0d8a1bf437f80fb257a2c4c577891d05862aa4b028b1500ee0004011866f000e023c1e892bd123a4894037864d0f46189c49287e11242232444881670f3e12c45f9824126aa06740188b0a8003002c0118007003e0e7c01580350002001c0478921123a224491281bd02b600dc0ce852f2ade003c12082c4806f001c047802b124a1f8400080230f3e064c1e883fb1a120de43b88114805700ac25040358056008c003808f00674f04250402b807200060058007011e008c1e8803300020ee418993df308a0f54917800f02b600ac122821b0cde1e9c48e92dd0e56118c2ad84cf0e0e182a015c54902a6155a000c0230cde001c04783d10f4e24943f0891d244a2484448803300161e7c00085d500760bc41778193007e00f42be84250082385401a809926d600dc28e852308ca151401587e4808319bc1e887a71242232436582c4807f0e7c25085d907ad00f628f93c102d100ee2ea866f011e0f443d3891d244a24844648a370c3600761cf9253094100060198007011e008c1e8801d05da007c49287e107f20de4383872b00021da200fc2c7011d00760038023001600cc00e808f07a219bc01d858d003e0b4a01dd2710b5e2acc39093c104ce17642ab401f800e008c0058033003a023c337801f0b1a2d349e082670bb2103a00fc007011e008c0058033003a1634337801f0a464f0413385d90845007e2508007011e008c0058033003a163400f8037a78214ba000c00131e9007e464866f006e50b4256801f06025f0409440379122003c01b8c930a8900de3378300803b023c1e8866f0a3e074c10c8201123a24949498891244a1f84630854f24e214ec00e8791006d00ce0058007011e008c1e8879f04b20cac01985d50076262c2ee8921123a249494992250fc200f428f815718c249c42d5403d87a2262c49287e1123a489448f88510be6179c25086fb2b4a494c0bb82752a1e203201dc3d1163e14cc18293c101de0b24262820109b2056c1a98891246e49c40078535091a1e42019c3d1022a262c490891f119223049698019001e1b2c29d40238016001c002838900660354003808f00462efc01d809d00320164485924b2b3a2d5201dc5b90075008e326808f0f02136401e800f002a12ecb6c878d004611cc238832912261c444648115172a329c5e7401582b62c8c5aa86ff002900f6334809d003250b490183c3017a) (q (ReplayFast.packedGroup 5 0x1d54117402390ce1954012800e8043000c5eb8085169a219c32a8651001e2f1cc199233174628d458d401d8032002400b800d003a0084c238b4c8043000c5eb88670caa194400797c1178d00760018019011e0f3400b800d003a611c5aa801f000600b40018bcf0ca2612c591401f800600040a58027045a2c8cc14800e803b023c1e680010cfa00740a59847003e2d2c013822d15e2003c20c87190e4204540258b42803f235c485920b25f22cf200ec14b10ce19540f1800e8033000c00b801930362acc00e802d1555007600185cf15b50066c23800c801300340048019308e2aca00cc0030012005c56d801d011e0f446868ad10e3e19d400085df00310076001800915b61c7c00b8001257601ccc0d994b1a1a4b9c56880e900332aac1de825d03810026006801930660034c238003001a005c00c808f079a19e43c083ef001255bc00796d900d618c431c801f0116028400e401f80062e5405f8b06803b12ec00198f11d45002600183ef002e023c1e6815b27b2007405080091d2500760018b95307a2cf2004c0030312061c0068017011e0fbc1e693d902b6153451498f1022a13c47928ea31b02123c6fb813b01420024242991316790066001800d0032023c2c083cd003a007c06283ef077a45e200fc003011e160400b800d003e0fbc0418b3d170628d4583401f800602c200ec0030032023c1e685810b6600345d58b95086e007405883ee803b11148d340198006005c0068199010a606c17c8019143e286c5aa8bab16460c440d98114803302140b886790b0a1c7c95e892124065b64007845d0caa1064c568af0802f005c25080d9001a005c02784a0802f000c00682a50712005c08a8825003d005e001827307260e241e78719293e247491282f9003900360018001001a63c408a80073036005c1c484a1054a1c6433e985704e6248448f891d252623049128149003a0ef4136810f0bb616a41bc94af10e20e342ea873505b1005e00180073036003408a86f70382005c56d8b55077a2c8c182967111ea313443086510b7221441a18bce802f000c00681c1022a001cc0d87190dee0ef400b970d0cfa2acc0218aaa802f1954328800f013a2d2c0218b18801b000c00c8393303600340008739000a005c15280010e720014001838901ae007e1b5839e802f007c00b88d8803f007c39c84d700aa173ca238aaa803f219c32a800f0ca21ce426b805501b6511c2e78b18803300340008739000a01cc00c8b47000612845aa8739324a4b0448e800f0fba036c6024019801a000439c828b000900360008739000a003403a801f000e2d0c5a384a100324c3200fc0030002) (ReplayFast.packedGroup 4 0x74c7881e50035002e001811500124a64250807f043a0f9c08d4007822a00240039299002e003c32a921319ca242c33d920b24960062003c003022a10ac46081c1003a63c40048001011e001c10b83bd0baa4b4c005401d801a045400480013066023cc96891d0fba007490981fb001d007608a800d3066023cc9689250fc22474912891f10a21e0400498250037045400084a10f5a0e7c37d80a8801b000c08a8001001a006c04783d1325a247496e9225003a136405887030942056c0de8013073d00760018f0f0a5e15f408d801d08ce0b1200ec08f001264f41ed84a08037000c006811500124a6403f83e7291e046c490857900120f9c787800102ba05c492e9349058a11743228ceb0719003608a800d001e484c485924b2416002406492990f420066c938b3c801b000c05e800d002f045438c842b1182045437b8009000207b41ee8284801b000c06c81150dee1c64c78800100120574047857d07a210ac6ad811b118204d413d821703be07b41ee811301a664ec132801b06ce14141104009801a007404280030002003400b800900320074010814b02e2606c0118b55003e00945e7800f0dfa17fc5ca40238cfa052c0b8814900460094007865500521064b868af10dfa009c5a54029829605c438c8721022a2d0c0c698430632))) (q (ReplayFast.packedGroup 3 0x41f3809d0219002e001800707120454004800100162eac00680b1177e4d7c0b7800e801b000c003800b1756023c1c4811500022d541e48011177e1364381800d001e19540098014801b000c05e400b8006002c2bf808f001260940018115000e0e24000800902ba00340079213122e1f84485924b1222214437b8b550dde02a4591400d8002078a005c003011e001cc788001001205746ad800b001e050ca0f8bbf01b22d540b187371ff61b64607817c8017000c047800731e211dc00585b923e9002e00180070712195491c96a90dde0052003c0d90006045400680070016023cc9689250fc22474912891f10a2) (q (ReplayFast.packedGroup 2 0x7840fe807d046615e4198805c80171cac383854308f5001e0018009000263c408a800700164a645aa800d043a032c158400d8006002c0048115000e00041f383890eea05745d5800d001e19549098913002205c492e9349172a11742488bd68023000c08a800717560034007838926be2efa006c00b0012) (ReplayFast.packedGroup 1 0x70e720004001800501c20022001c009000e002c0d9800300120f9c0038001026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38995 : (runProg 6 (evenMask 217) (s38995,get4 s38995 0) p38995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h48 h64 h70 h78 h86 h91 h96 h100 h103 h106 h110 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38995 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z7400,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R (R Z4651 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5958 u70 70),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2701,(R Z6861 u70 70),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z180 1),Z3645,(R (R Z7487 u47 47) u64 64),(R u1 Z180 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5008 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1939,(R Z6232 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2833 117),Z6976,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3859,(R Z7650 u30 30),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1233 u96 96),Z5360,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6514,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2955 57),Z7110,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z641,(R (R Z4288 u48 48) u112 112),(R Z7746 u30 30),Z641⟩,⟨Z1409,Z5704,Z1409,Z1409⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6746 u70 70),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7236,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,Z7426,(R u65 Z26 65)⟩,⟨Z914,(R (R Z4672 u48 48) u112 112),Z914,Z914⟩,⟨(R Z1736 u42 42),(R (R Z6028 u64 64) u70 70),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2729 53),Z6895,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z301,Z3722,Z7544,Z301⟩,⟨(R u86 (R Z1126 u70 70) 86),Z5055,(R u86 (R Z1126 u70 70) 86),(R u86 (R Z1126 u70 70) 86)⟩,⟨Z1990,Z6316,Z1990,Z1990⟩,⟨Z2893,Z7007,Z2893,Z2893⟩⟩,⟨⟨Z523,Z3884,(R Z7670 u47 47),Z523⟩,⟨Z1302,(R (R Z5401 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2226,(R Z6600 u64 64),Z2226,Z2226⟩,⟨(R u57 Z3011 57),(R (R Z7136 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,Z4402,(R Z7775 u64 64),Z710⟩,⟨Z1473,(R (R Z5796 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2599,(R (R Z6775 u70 70) u110 110),Z2599,Z2599⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7262 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,(R Z7446 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨(R (R Z1814 u100 100) u103 103),Z6094,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u117 Z2749 117),Z6915,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3756,(R Z7577 u64 64),(R u4 Z341 4)⟩,⟨Z1154,(R Z5263 u103 103),Z1154,Z1154⟩,⟨(R Z2056 u48 48),Z6377,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2916 57),(R Z7036 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4108,Z7699,(R u4 Z563 4)⟩,⟨Z1335,(R Z5540 u103 103),Z1335,Z1335⟩,⟨(R (R Z2268 u42 42) u48 48),Z6668,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3075 u64 64),Z7179,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z739,Z4498,(R Z7805 u47 47),Z739⟩,⟨(R u78 Z1545 78),Z5830,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2647,(R Z6800 u70 70),Z2647,Z2647⟩,⟨Z3291,(R (R Z7287 u47 47) u110 110),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,Z7462,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z4933,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),(R Z6158 u47 47),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2785 117),Z6939,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3808,(R (R Z7631 u47 47) u64 64),(R u1 Z392 1)⟩,⟨Z1178,Z5305,Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z6448 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z7076,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z613,Z4234,(R Z7720 u47 47),Z613⟩,⟨(R u91 Z1379 91),Z5586,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2342 u110 110),(R Z6713 u70 70),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3096,Z7200,Z3096,Z3096⟩⟩,⟨⟨Z755,Z4602,(R (R Z7831 u47 47) u64 64),Z755⟩,⟨Z1593,(R (R Z5851 u48 48) u112 112),Z1593,Z1593⟩,⟨Z2673,(R Z6831 u70 70),Z2673,Z2673⟩,⟨Z3339,(R Z7342 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z7405,(R u1 Z12 1)⟩,⟨(R Z885 u22 22),(R (R Z4658 u48 48) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1689 65),(R Z5974 u70 70),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2713 u100 100),(R (R Z6871 u47 47) u70 70),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u65 Z213 65),Z3675,Z7501,(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R Z5037 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,Z6262,Z1947,Z1947⟩,⟨(R u117 Z2845 117),Z6984,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3868,Z7654,(R u78 Z478 78)⟩,⟨(R u57 Z1253 57),(R Z5371 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2209,(R Z6532 u64 64),Z2209,Z2209⟩,⟨(R u121 Z2976 121),Z7116,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4298,(R (R Z7755 u30 30) u110 110),(R u78 Z684 78)⟩,⟨(R u91 Z1423 91),(R Z5730 u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6752 u70 70),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3179 u64 64),(R Z7244 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,(R Z7433 u64 64),(R u65 Z30 65)⟩,⟨Z940,Z4682,Z940,Z940⟩,⟨Z1744,Z6042,Z1744,Z1744⟩,⟨(R u53 Z2736 53),(R Z6900 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z310,Z3729,(R Z7553 u110 110),Z310⟩,⟨Z1130,Z5200,Z1130,Z1130⟩,⟨(R Z2002 u47 47),Z6330,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2899,Z7016,Z2899,Z2899⟩⟩,⟨⟨Z532,Z3939,(R Z7675 u47 47),Z532⟩,⟨(R Z1313 u30 30),Z5407,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨(R u121 Z3028 121),(R Z7149 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z717,Z4414,(R Z7781 u64 64),Z717⟩,⟨Z1485,(R (R Z5800 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2607,(R Z6782 u70 70),Z2607,Z2607⟩,⟨(R Z3237 u47 47),(R Z7268 u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,(R (R Z7450 u30 30) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z4719,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6102,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z6923,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3778,(R Z7588 u30 30),(R u4 Z351 4)⟩,⟨Z1160,Z5281,Z1160,Z1160⟩,⟨(R (R Z2079 u100 100) u103 103),Z6394,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z2921 57),Z7044,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4118,(R Z7704 u64 64),(R u68 Z577 68)⟩,⟨Z1339,Z5564,Z1339,Z1339⟩,⟨(R u106 Z2284 106),(R Z6674 u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3084,(R Z7187 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z743,(R (R (R Z4525 u48 48) u103 103) u112 112),(R (R Z7812 u47 47) u110 110),Z743⟩,⟨(R u32 Z1556 32),(R (R Z5839 u48 48) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2659,(R Z6812 u70 70),Z2659,Z2659⟩,⟨(R Z3311 u112 112),(R (R Z7291 u47 47) u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,Z7468,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R Z4945 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),Z6170,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6944,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3828,Z7637,(R u65 Z421 65)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u106 Z2164 106),Z6466,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),Z7080,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4243,(R (R Z7729 u64 64) u110 110),(R Z621 u14 14)⟩,⟨(R u91 Z1386 91),(R (R Z5687 u48 48) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2347,(R Z6719 u70 70),Z2347,Z2347⟩,⟨Z3100,(R Z7211 u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u32 Z764 32),Z4616,(R Z7838 u110 110),(R u32 Z764 32)⟩,⟨(R u91 Z1597 91),Z5856,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2678,(R Z6837 u70 70),Z2678,Z2678⟩,⟨Z3353,(R Z7367 u47 47),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R Z7413 u30 30),(R u1 Z16 1)⟩,⟨(R Z890 u22 22),(R (R Z4664 u48 48) u112 112),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u65 Z1703 65),(R Z5998 u70 70),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2718 u100 100),(R (R (R Z6878 u47 47) u70 70) u110 110),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R Z225 u70 70),Z3684,Z7514,(R Z225 u70 70)⟩,⟨(R u86 Z1107 86),(R (R Z5041 u48 48) u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1962,Z6286,Z1962,Z1962⟩,⟨Z2878,(R Z6991 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z493,Z3876,(R Z7659 u64 64),Z493⟩,⟨(R u121 Z1271 121),(R (R Z5390 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z6562 u30 30),Z2217,Z2217⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7122,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4310,(R (R Z7760 u30 30) u47 47),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1446 u96 96),(R (R (R Z5735 u48 48) u103 103) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2560,(R Z6757 u70 70),Z2560,Z2560⟩,⟨(R Z3183 u30 30),(R Z7248 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7437,(R u65 Z34 65)⟩,⟨(R u91 Z945 91),Z4688,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1765,(R Z6062 u30 30),Z1765,Z1765⟩,⟨(R u117 Z2740 117),Z6906,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z329 u103 103),Z3735,(R Z7562 u110 110),(R Z329 u103 103)⟩,⟨Z1137,Z5206,Z1137,Z1137⟩,⟨Z2033,(R Z6346 u64 64),Z2033,Z2033⟩,⟨Z2905,(R Z7024 u47 47),Z2905,Z2905⟩⟩,⟨⟨Z546,Z4060,(R (R Z7684 u64 64) u110 110),Z546⟩,⟨Z1319,Z5416,Z1319,Z1319⟩,⟨Z2238,Z6634,Z2238,Z2238⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7158,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4420,(R Z7790 u64 64),(R Z731 u47 47)⟩,⟨Z1498,Z5809,Z1498,Z1498⟩,⟨Z2611,(R Z6786 u70 70),Z2611,Z2611⟩,⟨Z3246,(R Z7275 u47 47),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,Z7454,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),Z4727,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R Z6931 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,Z7599,(R u68 Z366 68)⟩,⟨Z1165,(R (R Z5292 u48 48) u112 112),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z6406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),(R Z7050 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4200,(R Z7709 u47 47),(R u68 Z586 68)⟩,⟨(R u91 Z1370 91),(R (R Z5569 u48 48) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2304,(R Z6694 u110 110),Z2304,Z2304⟩,⟨Z3088,(R Z7192 u30 30),Z3088,Z3088⟩⟩,⟨⟨Z747,(R Z4536 u103 103),(R Z7817 u64 64),Z747⟩,⟨(R u32 Z1563 32),(R (R Z5843 u48 48) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2663,(R Z6821 u70 70),Z2663,Z2663⟩,⟨(R (R Z3315 u96 96) u112 112),Z7299,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3619,(R Z7475 u110 110),(R u68 Z165 68)⟩,⟨(R u53 Z1036 53),Z4975,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1914 117),Z6198,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),Z6957,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3832,(R Z7642 u64 64),(R u65 Z428 65)⟩,⟨(R u32 Z1202 32),(R (R Z5333 u48 48) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2177 106),Z6486,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2944 121),Z7089,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4250,(R Z7733 u30 30),(R u78 Z629 78)⟩,⟨(R u91 Z1390 91),(R (R Z5691 u48 48) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R (R Z6728 u47 47) u70 70),Z2439,Z2439⟩,⟨Z3104,Z7221,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4622 u48 48) u112 112),(R Z7848 u64 64),(R u78 Z786 78)⟩,⟨(R u32 Z1611 32),Z5861,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2683,(R (R (R Z6847 u30 30) u64 64) u70 70),Z2683,Z2683⟩,⟨Z3372,(R Z7379 u110 110),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7421,(R u65 Z22 65)⟩,⟨Z899,(R (R Z4668 u48 48) u112 112),Z899,Z899⟩,⟨Z1718,(R (R Z6014 u70 70) u110 110),Z1718,Z1718⟩,⟨(R u53 Z2724 53),Z6884,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3692,(R (R Z7530 u30 30) u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1120 86),Z5047,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R (R Z1975 u70 70) u110 110),Z6306,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R Z2884 u64 64),(R (R Z7000 u30 30) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z515,Z3880,Z7665,Z515⟩,⟨(R u121 Z1279 121),(R (R Z5397 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6577,Z2222,Z2222⟩,⟨(R u57 Z3000 57),(R Z7127 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z705,(R (R Z4393 u48 48) u112 112),(R (R Z7766 u30 30) u47 47),Z705⟩,⟨(R Z1469 u30 30),(R Z5750 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2582,(R (R Z6763 u64 64) u70 70),Z2582,Z2582⟩,⟨(R Z3207 u110 110),(R (R Z7254 u30 30) u47 47),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z7442,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z954 91),Z4700,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1787,Z6078,Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z6910,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3741,(R Z7568 u30 30),Z334⟩,⟨Z1150,(R (R Z5251 u48 48) u112 112),Z1150,Z1150⟩,⟨Z2046,Z6358,Z2046,Z2046⟩,⟨Z2909,(R (R Z7031 u47 47) u110 110),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4095 u48 48) u112 112),(R Z7691 u30 30),(R u4 Z555 4)⟩,⟨Z1328,Z5528,Z1328,Z1328⟩,⟨Z2242,(R Z6650 u64 64),Z2242,Z2242⟩,⟨Z3052,(R Z7162 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z735,(R (R Z4487 u48 48) u112 112),Z7797,Z735⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5819 u48 48) u112 112),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2635,(R Z6791 u70 70),Z2635,Z2635⟩,⟨Z3259,(R Z7280 u47 47),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3585,(R Z7458 u47 47),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),Z4923,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6142,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2781 117),Z6935,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3799,(R Z7620 u47 47),(R u68 Z379 68)⟩,⟨Z1174,(R (R Z5296 u48 48) u112 112),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6430,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2932 121),Z7070,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4220,(R Z7715 u47 47),(R u68 Z592 68)⟩,⟨(R u91 Z1375 91),Z5575,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2320,(R (R Z6706 u47 47) u64 64),Z2320,Z2320⟩,⟨Z3092,Z7196,Z3092,Z3092⟩⟩,⟨⟨Z751,(R Z4552 u103 103),Z7821,Z751⟩,⟨Z1573,(R (R Z5847 u48 48) u112 112),Z1573,Z1573⟩,⟨Z2668,(R (R Z6826 u47 47) u70 70),Z2668,Z2668⟩,⟨Z3321,(R Z7333 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3637,(R (R Z7483 u47 47) u110 110),(R u68 Z171 68)⟩,⟨(R Z1044 u22 22),Z4998,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1925,(R Z6218 u110 110),Z1925,Z1925⟩,⟨(R u53 Z2819 53),Z6965,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,Z3839,(R Z7646 u30 30),Z440⟩,⟨(R u86 Z1212 86),(R (R Z5356 u48 48) u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6494 u30 30),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2948 57),Z7101,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4280,(R (R Z7738 u30 30) u47 47),(R u78 Z634 78)⟩,⟨Z1394,Z5695,Z1394,Z1394⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6734 u70 70),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7230,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4644,(R (R Z7852 u47 47) u64 64),(R u1 Z823 1)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5867,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2693,(R Z6857 u70 70),Z2693,Z2693⟩,⟨Z3378,(R Z7387 u64 64),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z7401 u30 30),(R u1 Z9 1)⟩,⟨Z859,(R (R Z4652 u48 48) u112 112),Z859,Z859⟩,⟨Z1659,(R Z5962 u70 70),Z1659,Z1659⟩,⟨Z2703,(R (R Z6862 u64 64) u70 70),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z186 1),Z3647,(R Z7488 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),(R (R Z5022 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z6234,Z1942,Z1942⟩,⟨(R u117 Z2834 117),(R Z6978 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3860,(R (R Z7651 u30 30) u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1235,Z5361,Z1235,Z1235⟩,⟨Z2189,(R Z6518 u110 110),Z2189,Z2189⟩,⟨(R u121 Z2973 121),Z7112,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z651,Z4290,(R (R Z7747 u30 30) u64 64),Z651⟩,⟨(R u32 Z1413 32),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6747 u64 64) u70 70),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3446,Z7428,(R u65 Z27 65)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨(R Z1737 u42 42),Z6030,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u53 Z2731 53),(R Z6897 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z302,Z3725,(R Z7545 u64 64),Z302⟩,⟨(R u86 (R Z1127 u70 70) 86),Z5196,(R u86 (R Z1127 u70 70) 86),(R u86 (R Z1127 u70 70) 86)⟩,⟨(R Z1998 u47 47),Z6318,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2894,(R Z7008 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z525 91),Z3885,Z7671,(R u91 Z525 91)⟩,⟨Z1303,(R (R Z5402 u48 48) u112 112),Z1303,Z1303⟩,⟨Z2228,Z6602,Z2228,Z2228⟩,⟨(R u57 Z3013 57),Z7139,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z711,Z4404,Z7776,Z711⟩,⟨Z1474,(R (R Z5797 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2600,(R Z6779 u70 70),Z2600,Z2600⟩,⟨(R Z3233 u64 64),Z7263,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3521,(R Z7447 u30 30),Z88⟩,⟨Z970,Z4714,Z970,Z970⟩,⟨(R Z1815 u100 100),(R Z6097 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2750 117),(R Z6916 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3763,(R Z7584 u110 110),(R u4 Z345 4)⟩,⟨Z1155,(R Z5266 u103 103),Z1155,Z1155⟩,⟨Z2072,Z6378,Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z7038,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4112,(R Z7701 u110 110),(R u4 Z564 4)⟩,⟨Z1336,(R (R Z5552 u48 48) u112 112),Z1336,Z1336⟩,⟨(R u106 Z2271 106),(R Z6669 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3077 u64 64),Z7180,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z740,Z4504,Z7806,Z740⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5835,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2648,(R Z6804 u70 70),Z2648,Z2648⟩,⟨Z3292,(R Z7288 u110 110),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,(R Z7464 u110 110),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z4935,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6162,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6940,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3823,(R Z7633 u30 30),(R u1 Z398 1)⟩,⟨Z1179,Z5309,Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z6450,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z7077,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z615,Z4236,Z7721,Z615⟩,⟨(R u91 Z1381 91),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2344 u110 110),(R Z6714 u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3097,(R Z7201 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z756,Z4604,(R Z7832 u64 64),Z756⟩,⟨Z1594,(R (R Z5852 u48 48) u112 112),Z1594,Z1594⟩,⟨Z2674,(R Z6832 u70 70),Z2674,Z2674⟩,⟨Z3341,(R Z7353 u30 30),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,Z7409,(R u1 Z13 1)⟩,⟨(R Z887 u22 22),(R (R Z4660 u48 48) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1692 65),(R Z5982 u70 70),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2715 u100 100),(R Z6872 u70 70),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u65 Z214 65),Z3680,(R Z7502 u30 30),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R Z5038 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,Z6266,Z1948,Z1948⟩,⟨(R u117 Z2847 117),Z6986,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3873,(R Z7656 u110 110),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5382,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2210 u47 47),(R Z6536 u30 30),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7117 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4303,(R (R Z7756 u30 30) u47 47),(R u78 Z690 78)⟩,⟨(R u91 Z1424 91),(R (R (R Z5732 u48 48) u103 103) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6753 u70 70),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7245 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,(R Z7434 u30 30),(R u65 Z31 65)⟩,⟨(R Z941 u27 27),Z4683,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1746 106),Z6046,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2737 117),Z6901,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z315,Z3730,(R Z7554 u47 47),Z315⟩,⟨Z1132,(R (R Z5201 u48 48) u112 112),Z1132,Z1132⟩,⟨(R Z2003 u47 47),(R Z6334 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2902,(R Z7018 u110 110),Z2902,Z2902⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z3947 u48 48) u112 112),Z7676,(R u91 Z535 91)⟩,⟨(R Z1314 u30 30),Z5410,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2235,(R Z6626 u64 64),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7151 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z719,Z4415,(R Z7783 u110 110),Z719⟩,⟨Z1495,(R (R Z5801 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2608,(R (R Z6783 u30 30) u70 70),Z2608,Z2608⟩,⟨Z3243,Z7270,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3548,(R Z7451 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),Z4722,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z6110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),Z6924,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3780,(R Z7595 u30 30),(R u4 Z352 4)⟩,⟨Z1161,Z5283,Z1161,Z1161⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),(R Z6398 u64 64),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R u57 Z2922 57),Z7047,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4120,Z7705,(R u68 Z580 68)⟩,⟨Z1340,(R (R Z5566 u48 48) u112 112),Z1340,Z1340⟩,⟨(R (R Z2293 u100 100) u112 112),Z6682,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3085,Z7188,Z3085,Z3085⟩⟩,⟨⟨Z744,(R (R (R Z4526 u48 48) u103 103) u112 112),(R Z7813 u110 110),Z744⟩,⟨(R u32 Z1557 32),(R (R Z5840 u48 48) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2660,(R Z6818 u70 70),Z2660,Z2660⟩,⟨(R Z3312 u96 96),(R Z7292 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3614,(R Z7471 u47 47),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z4948,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z6174,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z6945 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),Z3829,(R Z7639 u110 110),(R u65 Z422 65)⟩,⟨(R u32 Z1190 32),(R Z5329 u103 103),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2166 106),Z6470,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2941 121),(R Z7081 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4244,(R Z7730 u47 47),(R u78 Z626 78)⟩,⟨(R u91 Z1387 91),(R (R Z5688 u48 48) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,(R Z6722 u70 70),Z2356,Z2356⟩,⟨Z3101,Z7213,Z3101,Z3101⟩⟩,⟨⟨(R u32 Z766 32),Z4618,(R (R Z7839 u64 64) u110 110),(R u32 Z766 32)⟩,⟨(R u91 Z1598 91),Z5858,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2679,(R (R Z6838 u64 64) u70 70),Z2679,Z2679⟩,⟨Z3355,(R Z7369 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z7414,(R u1 Z18 1)⟩,⟨(R u86 Z891 86),(R (R Z4665 u48 48) u112 112),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1706,(R Z6002 u70 70),Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R (R (R Z6880 u64 64) u70 70) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3686,Z7516,(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1113 86),Z5042,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1971 u110 110),Z6294,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2880 u64 64),(R Z6992 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z500,Z3877,Z7660,Z500⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5391,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,(R (R Z6566 u30 30) u64 64),Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R Z7124 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 (R Z702 u70 70) 78) u110 110),Z4312,(R (R Z7762 u30 30) u64 64),(R (R u78 (R Z702 u70 70) 78) u110 110)⟩,⟨Z1447,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1447,Z1447⟩,⟨Z2575,(R Z6758 u70 70),Z2575,Z2575⟩,⟨Z3197,(R Z7249 u30 30),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7438,Z35⟩,⟨(R u91 Z948 91),Z4690,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1770,Z6070,Z1770,Z1770⟩,⟨(R u117 Z2741 117),(R Z6907 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3737,(R (R Z7565 u47 47) u64 64),(R Z330 u103 103)⟩,⟨Z1141,(R (R Z5228 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2036,(R Z6348 u64 64),Z2036,Z2036⟩,⟨Z2906,Z7025,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z548 4),Z4068,(R (R Z7686 u47 47) u64 64),(R u4 Z548 4)⟩,⟨Z1322,Z5417,Z1322,Z1322⟩,⟨Z2239,(R Z6638 u110 110),Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z7159 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z732,(R Z4472 u103 103),(R (R Z7793 u64 64) u110 110),Z732⟩,⟨Z1499,Z5814,Z1499,Z1499⟩,⟨Z2613,(R Z6787 u70 70),Z2613,Z2613⟩,⟨Z3247,(R Z7277 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,Z7455,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z4728,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z6932,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3791,Z7606,(R u68 Z367 68)⟩,⟨Z1167,(R (R Z5293 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u57 Z2097 57),Z6418,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2929 57),Z7051,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4210 u103 103),Z7710,(R u68 Z587 68)⟩,⟨(R u91 Z1372 91),(R (R Z5570 u48 48) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2316 u47 47),(R (R Z6698 u64 64) u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3089,Z7193,Z3089,Z3089⟩⟩,⟨⟨Z748,(R Z4544 u103 103),Z7818,Z748⟩,⟨Z1567,(R (R Z5844 u48 48) u112 112),Z1567,Z1567⟩,⟨Z2665,(R Z6822 u70 70),Z2665,Z2665⟩,⟨(R (R Z3316 u96 96) u112 112),Z7301,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3620,(R Z7476 u47 47),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),Z4977,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z6202,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),(R Z6958 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3833,(R Z7643 u30 30),(R u65 Z430 65)⟩,⟨(R Z1205 u22 22),Z5334,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2178 106),Z6488,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2945 121),(R Z7091 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4252,(R Z7735 u30 30),(R u78 Z631 78)⟩,⟨(R u91 Z1391 91),(R (R Z5692 u48 48) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2440,(R (R Z6730 u64 64) u70 70),Z2440,Z2440⟩,⟨Z3105,(R Z7226 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4623 u48 48) u112 112),(R (R Z7849 u47 47) u110 110),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1612 32),Z5864,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2684,(R Z6850 u70 70),Z2684,Z2684⟩,⟨Z3373,(R Z7382 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,Z7423,(R u65 Z23 65)⟩,⟨(R u86 Z901 86),(R (R Z4669 u48 48) u112 112),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1724,(R (R Z6018 u47 47) u70 70),Z1724,Z1724⟩,⟨(R u53 Z2725 53),Z6886,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3696,Z7531,Z281⟩,⟨(R u86 (R Z1123 u70 70) 86),Z5048,(R u86 (R Z1123 u70 70) 86),(R u86 (R Z1123 u70 70) 86)⟩,⟨(R (R Z1976 u70 70) u110 110),(R Z6310 u30 30),(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨(R Z2885 u64 64),Z7003,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z3881,(R Z7666 u64 64),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),(R (R Z5398 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z6590 u47 47),Z2223,Z2223⟩,⟨(R u57 Z3001 57),(R Z7128 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z706,(R (R Z4395 u48 48) u112 112),(R (R (R Z7767 u30 30) u47 47) u64 64),Z706⟩,⟨(R Z1470 u30 30),(R Z5752 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2583,(R Z6767 u70 70),Z2583,Z2583⟩,⟨(R Z3208 u110 110),(R (R Z7256 u30 30) u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,(R Z7443 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,Z4702,Z956,Z956⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u117 Z2745 117),Z6911,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3743,Z7572,(R u4 Z335 4)⟩,⟨Z1151,Z5253,Z1151,Z1151⟩,⟨(R Z2052 u48 48),Z6366,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2910,(R (R Z7033 u64 64) u110 110),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4096 u48 48) u112 112),(R (R Z7693 u30 30) u110 110),(R u4 Z557 4)⟩,⟨Z1329,Z5529,Z1329,Z1329⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6652 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3072,(R (R Z7171 u47 47) u64 64),Z3072,Z3072⟩⟩,⟨⟨Z736,(R (R Z4488 u48 48) u112 112),(R Z7799 u110 110),Z736⟩,⟨(R u78 Z1536 78),(R (R Z5820 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2639,(R (R Z6792 u64 64) u70 70),Z2639,Z2639⟩,⟨Z3260,Z7281,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3586,Z7459,(R u4 Z151 4)⟩,⟨(R u68 Z1002 68),Z4925,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6145,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2782 117),(R Z6936 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z384 u70 70),Z3801,(R Z7622 u64 64),(R Z384 u70 70)⟩,⟨Z1175,(R (R Z5297 u48 48) u112 112),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6434 u110 110),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2933 121),Z7071,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,(R (R Z4226 u48 48) u112 112),Z7716,Z599⟩,⟨(R u91 Z1376 91),Z5576,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2321 u47 47),(R (R Z6708 u47 47) u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3093,Z7197,Z3093,Z3093⟩⟩,⟨⟨Z752,Z4592,(R Z7822 u64 64),Z752⟩,⟨(R u91 Z1590 91),(R (R Z5848 u48 48) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2669,(R Z6827 u70 70),Z2669,Z2669⟩,⟨Z3323,Z7335,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3639,(R Z7484 u110 110),(R (R u68 Z174 68) u100 100)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4999,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1929,(R Z6222 u47 47),Z1929,Z1929⟩,⟨(R u53 Z2820 53),(R Z6970 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3841,(R Z7647 u30 30),(R Z461 u14 14)⟩,⟨Z1218,Z5357,Z1218,Z1218⟩,⟨(R (R u106 Z2185 106) u110 110),Z6502,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2950 57),Z7107,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4285 u48 48) u112 112),(R Z7739 u30 30),(R u78 Z635 78)⟩,⟨(R u32 Z1405 32),Z5696,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6736 u70 70),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7232,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5868,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2694,(R Z6858 u70 70),Z2694,Z2694⟩,⟨Z3380,(R (R Z7396 u47 47) u64 64),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3388,Z7402,(R u1 Z10 1)⟩,⟨Z864,(R (R Z4654 u48 48) u112 112),Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5966 u70 70),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,(R Z6863 u70 70),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z187 1),Z3651,Z7495,(R u1 Z187 1)⟩,⟨(R u117 Z1064 117),(R (R Z5029 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1944,Z6246,Z1944,Z1944⟩,⟨(R u117 Z2836 117),(R Z6981 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3861,Z7652,(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),(R Z5365 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6526,Z2198,Z2198⟩,⟨(R u121 Z2974 121),(R Z7114 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4291,(R (R Z7753 u30 30) u64 64),(R u78 Z679 78)⟩,⟨(R Z1418 u27 27),(R Z5723 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6749 u70 70),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3158,Z7240,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R Z7431 u47 47),(R u65 Z28 65)⟩,⟨Z930,Z4676,Z930,Z930⟩,⟨(R Z1738 u42 42),Z6034,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2732 53),(R Z6898 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z303,Z3726,Z7546,Z303⟩,⟨(R u86 (R Z1128 u70 70) 86),(R Z5197 u103 103),(R u86 (R Z1128 u70 70) 86),(R u86 (R Z1128 u70 70) 86)⟩,⟨Z2000,Z6322,Z2000,Z2000⟩,⟨Z2895,Z7010,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z529 91),Z3886,(R Z7672 u64 64),(R u91 Z529 91)⟩,⟨(R Z1310 u30 30),Z5404,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2230,Z6606,Z2230,Z2230⟩,⟨(R u121 Z3026 121),(R Z7144 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z713,Z4410,(R Z7778 u110 110),Z713⟩,⟨Z1476,(R (R Z5798 u48 48) u112 112),Z1476,Z1476⟩,⟨Z2601,(R Z6780 u70 70),Z2601,Z2601⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7264 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3536,(R Z7448 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z4717,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6098 u64 64),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u117 Z2751 117),Z6917,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3775,Z7586,(R u4 Z346 4)⟩,⟨Z1156,(R Z5267 u103 103),Z1156,Z1156⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z6379,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨(R u57 Z2918 57),Z7041,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4114,(R Z7702 u47 47),(R u4 Z566 4)⟩,⟨Z1337,Z5557,Z1337,Z1337⟩,⟨(R u106 Z2272 106),(R Z6670 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3078 u64 64),Z7182,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z741,Z4510,(R Z7807 u64 64),Z741⟩,⟨Z1553,Z5837,Z1553,Z1553⟩,⟨Z2649,(R (R Z6805 u64 64) u70 70),Z2649,Z2649⟩,⟨Z3295,(R (R Z7289 u64 64) u110 110),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,Z7466,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z4936,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),(R Z6166 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2787 117),(R Z6942 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3826,Z7634,(R u65 Z415 65)⟩,⟨Z1180,Z5310,Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R Z6454 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),(R Z7078 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,Z4238,(R Z7722 u64 64),Z618⟩,⟨(R u91 Z1384 91),(R (R Z5673 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2345 u110 110),(R Z6716 u70 70),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3098,Z7204,Z3098,Z3098⟩⟩,⟨⟨Z757,Z4606,(R Z7836 u64 64),Z757⟩,⟨Z1595,Z5854,Z1595,Z1595⟩,⟨Z2675,(R Z6833 u70 70),Z2675,Z2675⟩,⟨Z3351,(R (R Z7361 u30 30) u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R Z7410 u64 64),(R u1 Z14 1)⟩,⟨Z888,(R (R Z4661 u48 48) u112 112),Z888,Z888⟩,⟨(R u65 Z1698 65),(R Z5986 u70 70),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2716 u100 100),(R (R Z6873 u64 64) u70 70),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u65 Z218 65),Z3682,Z7510,(R u65 Z218 65)⟩,⟨(R u86 Z1103 86),(R (R Z5039 u48 48) u112 112),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1949,(R Z6278 u110 110),Z1949,Z1949⟩,⟨Z2859,(R Z6989 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z482 106),Z3874,(R Z7657 u47 47),(R u106 Z482 106)⟩,⟨(R u121 Z1268 121),(R (R Z5383 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2215 u47 47),(R Z6538 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7119,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4306,(R Z7757 u30 30),(R u78 (R Z699 u70 70) 78)⟩,⟨(R u91 Z1429 91),(R (R (R Z5733 u48 48) u103 103) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6755 u70 70),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7246,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,Z7435,(R u65 Z32 65)⟩,⟨(R Z942 u27 27),Z4684,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1755 106),Z6050,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2738 117),Z6902,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z321,Z3732,Z7555,Z321⟩,⟨Z1134,Z5202,Z1134,Z1134⟩,⟨Z2030,(R Z6338 u47 47),Z2030,Z2030⟩,⟨Z2903,(R Z7019 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u91 Z538 91),Z3950,(R Z7677 u64 64),(R u91 Z538 91)⟩,⟨Z1315,Z5411,Z1315,Z1315⟩,⟨Z2236,(R Z6628 u64 64),Z2236,Z2236⟩,⟨(R u121 Z3036 121),Z7152,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z722,Z4416,(R Z7784 u47 47),Z722⟩,⟨Z1496,Z5806,Z1496,Z1496⟩,⟨Z2609,(R Z6784 u70 70),Z2609,Z2609⟩,⟨Z3244,Z7272,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R (R Z7452 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),Z4724,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),Z6926,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3786,(R (R Z7596 u30 30) u64 64),(R u4 Z353 4)⟩,⟨Z1162,(R (R Z5285 u48 48) u112 112),Z1162,Z1162⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z6400 u64 64),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u57 Z2926 57),Z7048,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4192,Z7706,(R u68 Z581 68)⟩,⟨(R u91 Z1368 91),(R (R Z5567 u48 48) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2295,(R Z6688 u64 64),Z2295,Z2295⟩,⟨Z3086,Z7190,Z3086,Z3086⟩⟩,⟨⟨Z745,(R (R (R Z4527 u48 48) u103 103) u112 112),(R (R Z7814 u64 64) u110 110),Z745⟩,⟨(R u32 Z1561 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2661,(R (R Z6819 u30 30) u70 70),Z2661,Z2661⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7297 u30 30),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3615,Z7472,(R u68 Z162 68)⟩,⟨Z1018,Z4967,Z1018,Z1018⟩,⟨(R u117 Z1905 117),Z6182,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),Z6948,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3830,(R Z7640 u47 47),(R u65 Z424 65)⟩,⟨(R u32 Z1191 32),Z5331,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2171 106),(R Z6478 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2942 121),Z7084,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4246,(R (R Z7731 u47 47) u64 64),(R u78 Z627 78)⟩,⟨(R u91 Z1388 91),(R (R Z5689 u48 48) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6725 u70 70),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3102,Z7219,Z3102,Z3102⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4620,(R (R Z7841 u47 47) u64 64),(R (R Z780 u14 14) u48 48)⟩,⟨Z1599,Z5859,Z1599,Z1599⟩,⟨Z2680,(R (R Z6839 u30 30) u70 70),Z2680,Z2680⟩,⟨Z3357,(R Z7373 u110 110),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,Z7416,(R u65 Z20 65)⟩,⟨(R u86 Z895 86),(R (R Z4666 u48 48) u112 112),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1712,(R Z6006 u70 70),Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R (R (R Z6882 u47 47) u64 64) u70 70),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3690,(R Z7518 u110 110),(R Z250 u14 14)⟩,⟨(R u86 Z1115 86),Z5043,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1973 u70 70),Z6298,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R Z2881 u64 64),(R (R Z6997 u30 30) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z506,Z3878,Z7661,Z506⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5392,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,(R (R Z6568 u30 30) u64 64),Z2220,Z2220⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7125 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u70 70) 78) u110 110),(R Z4380 u103 103),(R (R (R Z7763 u30 30) u47 47) u110 110),(R (R u78 (R Z703 u70 70) 78) u110 110)⟩,⟨Z1461,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1461,Z1461⟩,⟨Z2576,(R (R Z6760 u70 70) u110 110),Z2576,Z2576⟩,⟨(R Z3205 u110 110),(R Z7251 u30 30),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,(R Z7440 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,Z4692,Z950,Z950⟩,⟨Z1771,Z6074,Z1771,Z1771⟩,⟨(R u117 Z2742 117),Z6908,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z332 u103 103),Z3738,(R Z7566 u64 64),(R Z332 u103 103)⟩,⟨Z1143,Z5233,Z1143,Z1143⟩,⟨Z2040,Z6350,Z2040,Z2040⟩,⟨Z2907,(R Z7026 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4093 u48 48) u112 112),(R Z7687 u64 64),(R u4 Z551 4)⟩,⟨Z1325,(R (R Z5525 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2240,(R Z6642 u47 47),Z2240,Z2240⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7160 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z733,(R (R Z4485 u48 48) u112 112),(R (R Z7795 u47 47) u64 64),Z733⟩,⟨(R u86 Z1531 86),(R (R Z5817 u48 48) u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2623,(R (R Z6789 u70 70) u110 110),Z2623,Z2623⟩,⟨Z3257,Z7278,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3570,Z7456,(R u4 Z145 4)⟩,⟨(R u4 Z989 4),Z4730,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6134,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z6933,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3794,(R Z7614 u110 110),(R u68 Z377 68)⟩,⟨Z1169,(R (R Z5294 u48 48) u112 112),Z1169,Z1169⟩,⟨(R u57 Z2102 57),Z6422,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),(R Z7052 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4212 u103 103),Z7712,(R u68 Z589 68)⟩,⟨(R u91 Z1373 91),(R (R Z5571 u48 48) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2318 u47 47),(R (R Z6700 u64 64) u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3090,Z7194,Z3090,Z3090⟩⟩,⟨⟨Z749,(R Z4548 u103 103),(R Z7819 u110 110),Z749⟩,⟨Z1568,(R (R Z5845 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2666,(R Z6823 u70 70),Z2666,Z2666⟩,⟨Z3317,(R Z7304 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3633,Z7477,(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),Z4978,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u103 103),Z6206,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2817 53),(R Z6961 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3835,(R Z7644 u30 30),(R u65 Z431 65)⟩,⟨(R u86 Z1209 86),Z5336,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2182 106),(R Z6490 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,Z7093,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z632 78),Z4265,(R Z7736 u30 30),(R u78 Z632 78)⟩,⟨(R u91 Z1392 91),Z5693,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,(R Z6731 u70 70),Z2443,Z2443⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7227,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z811,(R (R Z4624 u48 48) u112 112),(R (R (R Z7850 u47 47) u64 64) u110 110),Z811⟩,⟨(R u32 Z1614 32),Z5865,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2691,(R (R Z6852 u70 70) u110 110),Z2691,Z2691⟩,⟨Z3375,(R Z7385 u47 47),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R Z7424 u30 30),(R u65 Z24 65)⟩,⟨(R u86 Z903 86),(R (R Z4670 u48 48) u112 112),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1734 u42 42),(R Z6022 u70 70),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2726 53),Z6887,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z290,Z3719,Z7533,Z290⟩,⟨(R u86 Z1124 86),Z5050,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1981,(R Z6312 u30 30),Z1981,Z1981⟩,⟨Z2890,(R Z7005 u110 110),Z2890,Z2890⟩⟩,⟨⟨(R Z518 u27 27),Z3882,Z7667,(R Z518 u27 27)⟩,⟨Z1288,(R (R Z5399 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2224,Z6594,Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R Z7132 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z707,(R (R Z4396 u48 48) u112 112),(R (R Z7768 u30 30) u64 64),Z707⟩,⟨(R Z1471 u30 30),(R (R Z5789 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2585,(R Z6771 u70 70),Z2585,Z2585⟩,⟨(R Z3209 u110 110),Z7259,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,(R Z7444 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),Z4704,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,(R Z6086 u110 110),Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R Z6913 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3745,(R Z7574 u110 110),(R u4 Z339 4)⟩,⟨Z1152,(R (R (R Z5261 u48 48) u103 103) u112 112),Z1152,Z1152⟩,⟨Z2053,Z6370,Z2053,Z2053⟩,⟨Z2911,(R Z7034 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z560 4),Z4100,(R (R Z7694 u30 30) u47 47),(R u4 Z560 4)⟩,⟨Z1331,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1331,Z1331⟩,⟨(R Z2266 u42 42),(R Z6658 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3073 u64 64),(R Z7172 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z737,Z4492,Z7801,Z737⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5821 u48 48) u112 112),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2645,(R Z6795 u70 70),Z2645,Z2645⟩,⟨Z3261,(R Z7282 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3589,(R Z7460 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4930 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6937,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z387,Z3803,(R Z7626 u64 64),Z387⟩,⟨Z1176,Z5301,Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6442,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2934 121),(R Z7072 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z611,(R (R Z4228 u48 48) u112 112),(R Z7717 u64 64),Z611⟩,⟨(R u91 Z1377 91),Z5583,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2334,(R Z6710 u64 64),Z2334,Z2334⟩,⟨Z3094,(R Z7198 u110 110),Z3094,Z3094⟩⟩,⟨⟨Z753,(R (R Z4594 u48 48) u112 112),(R Z7826 u64 64),Z753⟩,⟨(R u91 Z1591 91),(R (R Z5849 u48 48) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2671,(R (R Z6828 u64 64) u70 70),Z2671,Z2671⟩,⟨Z3331,Z7337,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z175,Z3641,(R (R Z7485 u64 64) u110 110),Z175⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5000,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1935,Z6226,Z1935,Z1935⟩,⟨(R u53 Z2821 53),Z6971,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3854,(R (R Z7648 u30 30) u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨(R u86 Z1221 86),Z5358,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2186 106),Z6506,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),(R Z7108 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z637,(R (R Z4286 u48 48) u112 112),(R (R Z7740 u30 30) u64 64),Z637⟩,⟨(R u32 Z1406 32),Z5697,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2450 u112 112),(R Z6740 u70 70),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7234 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4649 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5869,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2697,(R (R Z6859 u70 70) u110 110),Z2697,Z2697⟩,⟨Z3382,(R Z7397 u64 64),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3412,Z7403,(R u1 Z11 1)⟩,⟨Z879,(R (R Z4656 u48 48) u112 112),Z879,Z879⟩,⟨(R u1 Z1666 1),(R Z5970 u70 70),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2710,(R (R Z6868 u64 64) u70 70),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z212 65),Z3671,Z7499,(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z5036 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,Z6250,Z1945,Z1945⟩,⟨(R u117 Z2843 117),Z6983,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3866,Z7653,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1245 57),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,(R Z6530 u64 64),Z2204,Z2204⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7115 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4296,(R Z7754 u30 30),(R u78 Z681 78)⟩,⟨(R u91 Z1422 91),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6750 u70 70),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3175,Z7242,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7432,(R u65 Z29 65)⟩,⟨(R Z938 u27 27),Z4678,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1743 106),Z6038,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2735 53),Z6899,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z309,Z3727,(R Z7551 u64 64),Z309⟩,⟨Z1129,Z5199,Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z6326,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2898,(R Z7015 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u91 Z531 91),Z3910,(R Z7674 u110 110),(R u91 Z531 91)⟩,⟨(R Z1311 u30 30),Z5406,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2232,(R Z6618 u47 47),Z2232,Z2232⟩,⟨(R u121 Z3027 121),Z7146,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z716,Z4412,(R Z7779 u47 47),Z716⟩,⟨Z1479,(R (R Z5799 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2602,(R Z6781 u70 70),Z2602,Z2602⟩,⟨(R (R Z3235 u47 47) u64 64),Z7266,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3538,(R (R Z7449 u30 30) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z4718,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u103 103),(R Z6100 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2752 117),Z6920,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3776,(R Z7587 u64 64),(R u4 Z347 4)⟩,⟨Z1158,(R (R Z5278 u48 48) u112 112),Z1158,Z1158⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z6382,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R u57 Z2920 57),Z7042,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4116,Z7703,(R u68 Z574 68)⟩,⟨Z1338,(R (R Z5559 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2278,(R Z6672 u64 64),Z2278,Z2278⟩,⟨Z3083,(R Z7185 u47 47),Z3083,Z3083⟩⟩,⟨⟨Z742,(R Z4520 u103 103),(R Z7811 u64 64),Z742⟩,⟨(R u32 Z1555 32),(R (R Z5838 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2658,(R Z6807 u70 70),Z2658,Z2658⟩,⟨Z3301,(R Z7290 u47 47),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,(R Z7467 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z4940,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z6168 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6943 u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3827,Z7635,(R u65 Z418 65)⟩,⟨Z1181,Z5311,Z1181,Z1181⟩,⟨(R u121 Z2128 121),(R Z6456 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R Z7079 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4242,(R Z7728 u110 110),(R Z620 u14 14)⟩,⟨(R u91 Z1385 91),(R (R Z5680 u48 48) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2346 u110 110),(R Z6717 u70 70),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3099,Z7209,Z3099,Z3099⟩⟩,⟨⟨Z758,Z4612,(R (R Z7837 u47 47) u110 110),Z758⟩,⟨(R u91 Z1596 91),Z5855,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2677,(R (R Z6835 u70 70) u110 110),Z2677,Z2677⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,Z7412,(R u1 Z15 1)⟩,⟨(R Z889 u22 22),(R (R Z4662 u48 48) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u65 Z1700 65),(R Z5994 u70 70),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2717 u100 100),(R Z6876 u70 70),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u65 Z219 65),Z3683,(R Z7511 u64 64),(R u65 Z219 65)⟩,⟨(R u86 Z1104 86),(R (R Z5040 u48 48) u112 112),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1951,(R Z6282 u47 47),Z1951,Z1951⟩,⟨Z2875,Z6990,Z2875,Z2875⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3875,Z7658,(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z6550 u30 30),Z2216,Z2216⟩,⟨(R u121 Z2979 121),Z7120,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u70 70) 78) u110 110),Z4308,(R (R Z7758 u30 30) u64 64),(R (R u78 (R Z700 u70 70) 78) u110 110)⟩,⟨(R u91 Z1430 91),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6756 u70 70),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7247 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,Z7436,(R u65 Z33 65)⟩,⟨(R Z943 u27 27),Z4686,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1761 u100 100),Z6058,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2739 117),Z6903,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z328,Z3733,(R Z7556 u64 64),Z328⟩,⟨Z1135,Z5203,Z1135,Z1135⟩,⟨Z2031,Z6342,Z2031,Z2031⟩,⟨Z2904,(R Z7021 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z541,Z4056,(R Z7681 u64 64),Z541⟩,⟨Z1316,Z5414,Z1316,Z1316⟩,⟨Z2237,Z6630,Z2237,Z2237⟩,⟨(R u121 Z3037 121),(R Z7157 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4418,(R Z7786 u64 64),(R Z729 u47 47)⟩,⟨Z1497,Z5807,Z1497,Z1497⟩,⟨Z2610,(R Z6785 u70 70),Z2610,Z2610⟩,⟨Z3245,(R Z7274 u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,Z7453,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),Z4726,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R Z6929 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3787,Z7598,(R u68 Z365 68)⟩,⟨Z1163,Z5290,Z1163,Z1163⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u57 Z2927 57),(R Z7049 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4198,(R Z7708 u110 110),(R u68 Z583 68)⟩,⟨(R u91 Z1369 91),(R (R Z5568 u48 48) u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2302,(R (R Z6690 u47 47) u110 110),Z2302,Z2302⟩,⟨Z3087,Z7191,Z3087,Z3087⟩⟩,⟨⟨Z746,(R (R (R Z4528 u48 48) u103 103) u112 112),(R (R Z7816 u47 47) u64 64),Z746⟩,⟨(R u32 Z1562 32),(R (R Z5842 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2662,(R Z6820 u70 70),Z2662,Z2662⟩,⟨(R (R Z3314 u96 96) u112 112),Z7298,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3617,(R Z7473 u64 64),(R u68 Z164 68)⟩,⟨Z1023,(R (R Z4972 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6190,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z6953,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3831,Z7641,(R u65 Z427 65)⟩,⟨(R u32 Z1200 32),Z5332,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2176 106),(R Z6482 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2943 121),Z7087,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4248,(R Z7732 u64 64),(R u78 Z628 78)⟩,⟨(R u91 Z1389 91),(R (R Z5690 u48 48) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R Z6727 u70 70) u110 110),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3103,Z7220,Z3103,Z3103⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4621 u48 48) u112 112),(R Z7842 u64 64),(R u78 Z785 78)⟩,⟨(R Z1603 u96 96),Z5860,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2681,(R (R Z6842 u30 30) u70 70),Z2681,Z2681⟩,⟨Z3359,Z7375,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,Z7417,(R u65 Z21 65)⟩,⟨(R u86 Z897 86),(R (R Z4667 u48 48) u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1715,(R Z6010 u70 70),Z1715,Z1715⟩,⟨(R u53 Z2723 53),(R (R Z6883 u64 64) u70 70),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3691,Z7520,(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1117 86),Z5044,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R Z1974 u70 70) u110 110),Z6302,(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨(R Z2883 u64 64),(R (R Z6998 u30 30) u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z3879,(R Z7663 u110 110),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5395,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2221,Z6570,Z2221,Z2221⟩,⟨Z2999,Z7126,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z704 u70 70) 78) u110 110),Z4392,(R (R (R Z7765 u30 30) u64 64) u110 110),(R (R u78 (R Z704 u70 70) 78) u110 110)⟩,⟨Z1464,(R Z5745 u103 103),Z1464,Z1464⟩,⟨Z2581,(R Z6762 u70 70),Z2581,Z2581⟩,⟨Z3206,(R (R Z7253 u30 30) u110 110),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,(R Z7441 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z952 91),Z4694,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1782,Z6077,Z1782,Z1782⟩,⟨(R u117 Z2743 117),Z6909,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z333 u103 103),Z3739,Z7567,(R Z333 u103 103)⟩,⟨Z1146,Z5234,Z1146,Z1146⟩,⟨Z2042,Z6354,Z2042,Z2042⟩,⟨Z2908,(R Z7030 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4094 u48 48) u112 112),(R Z7688 u30 30),(R u4 Z554 4)⟩,⟨Z1326,Z5526,Z1326,Z1326⟩,⟨Z2241,Z6646,Z2241,Z2241⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7161,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z734,(R (R Z4486 u48 48) u112 112),(R Z7796 u64 64),Z734⟩,⟨(R u78 Z1532 78),(R (R Z5818 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2634,(R (R Z6790 u47 47) u70 70),Z2634,Z2634⟩,⟨Z3258,(R Z7279 u110 110),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3583,(R Z7457 u110 110),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),Z4732,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6138,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2780 117),Z6934,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3795,(R Z7617 u64 64),(R u68 Z378 68)⟩,⟨Z1172,(R (R Z5295 u48 48) u112 112),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6425,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7067 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4218,(R Z7714 u110 110),(R u68 Z590 68)⟩,⟨(R u91 Z1374 91),Z5573,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2319 u47 47),(R Z6702 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3091,Z7195,Z3091,Z3091⟩⟩,⟨⟨Z750,(R Z4550 u103 103),(R Z7820 u47 47),Z750⟩,⟨Z1569,(R (R Z5846 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2667,(R (R Z6825 u70 70) u110 110),Z2667,Z2667⟩,⟨Z3319,(R Z7306 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3635,(R Z7478 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R (R Z4995 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,Z6214,Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z6964,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,Z3837,(R Z7645 u30 30),Z436⟩,⟨(R u86 Z1211 86),Z5338,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6492 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2947 57),(R Z7094 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4267,(R (R Z7737 u30 30) u110 110),(R u78 Z633 78)⟩,⟨(R u91 Z1393 91),Z5694,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2446,(R Z6733 u70 70),Z2446,Z2446⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7228 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4640,(R (R Z7851 u64 64) u110 110),(R u1 Z814 1)⟩,⟨(R u32 Z1623 32),Z5866,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2692,(R (R Z6855 u64 64) u70 70),Z2692,Z2692⟩,⟨Z3376,Z7386,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,Z7425,(R u65 Z25 65)⟩,⟨(R u86 Z908 86),(R (R Z4671 u48 48) u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1735,(R (R Z6026 u64 64) u70 70),Z1735,Z1735⟩,⟨(R u53 Z2728 53),Z6892,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z291,Z3721,Z7540,Z291⟩,⟨(R u86 (R Z1125 u70 70) 86),Z5053,(R u86 (R Z1125 u70 70) 86),(R u86 (R Z1125 u70 70) 86)⟩,⟨Z1984,Z6314,Z1984,Z1984⟩,⟨Z2892,(R Z7006 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R Z519 u27 27),Z3883,(R Z7669 u110 110),(R Z519 u27 27)⟩,⟨Z1290,(R (R Z5400 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2225,(R Z6598 u64 64),Z2225,Z2225⟩,⟨(R u57 Z3010 57),(R Z7135 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z708,Z4398,(R Z7772 u110 110),Z708⟩,⟨(R Z1472 u30 30),Z5794,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2598,(R Z6773 u70 70),Z2598,Z2598⟩,⟨Z3211,(R Z7261 u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,(R Z7445 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),Z4706,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6090 u47 47),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u117 Z2748 117),(R Z6914 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3746,Z7576,(R u4 Z340 4)⟩,⟨Z1153,(R Z5262 u103 103),Z1153,Z1153⟩,⟨(R Z2055 u48 48),Z6374,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2914 57),(R (R Z7035 u47 47) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4104,(R (R Z7696 u30 30) u64 64),(R u4 Z561 4)⟩,⟨Z1334,(R Z5538 u103 103),Z1334,Z1334⟩,⟨(R Z2267 u48 48),Z6666,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3074 u64 64),Z7173,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z738,Z4496,(R Z7802 u64 64),Z738⟩,⟨(R u86 Z1544 86),(R (R Z5822 u48 48) u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2646,(R Z6798 u70 70),Z2646,Z2646⟩,⟨Z3263,Z7285,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,Z7461,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z4932,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z6154 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),Z6938,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R Z7628 u110 110),(R u1 Z389 1)⟩,⟨Z1177,Z5302,Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z6446 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),Z7073,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z612,Z4230,(R Z7719 u110 110),Z612⟩,⟨(R u91 Z1378 91),Z5584,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2336,(R Z6712 u64 64),Z2336,Z2336⟩,⟨Z3095,(R Z7199 u47 47),Z3095,Z3095⟩⟩,⟨⟨Z754,(R (R Z4596 u48 48) u112 112),(R (R Z7827 u47 47) u110 110),Z754⟩,⟨(R u91 Z1592 91),(R (R Z5850 u48 48) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2672,(R Z6830 u70 70),Z2672,Z2672⟩,⟨Z3337,(R Z7340 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3642,(R Z7486 u47 47),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5005 u48 48) u103 103) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1937,(R Z6230 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R Z6972 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3858,(R (R Z7649 u30 30) u47 47),(R Z464 u42 42)⟩,⟨(R u86 Z1224 86),Z5359,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6509,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2953 57),Z7109,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,(R (R Z4287 u48 48) u112 112),(R Z7742 u30 30),Z639⟩,⟨(R u32 Z1407 32),Z5699,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6742 u70 70),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7235 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4650 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5954 u70 70),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2699,(R (R Z6860 u47 47) u70 70),Z2699,Z2699⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38995 ok38995)
